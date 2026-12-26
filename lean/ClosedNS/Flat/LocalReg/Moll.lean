-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.LocalReg.Norm

/-!
# Mollification

Convolution with smooth kernels of compact support, Young's inequality in `L²`, the scaled
mollifiers and their convergence in `L²`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution

noncomputable section

namespace ClosedNS.Flat

variable {F F₁ F₂ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- Smooth kernels with compact support. -/
structure localReg_Ker (φ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ

theorem localReg_Ker.d {φ : E → ℝ} (h : localReg_Ker φ) (i : Fin 3) :
    localReg_Ker (localReg_d i φ) := ⟨localReg_d_smooth h.smooth i, localReg_d_compact h.compact i⟩

/-- The convolution of a kernel and a field. -/
def localReg_conv (φ : E → ℝ) (f : E → F) (x : E) : F := ∫ y, φ (x - y) • f y

theorem localReg_conv_eq (φ : E → ℝ) (f : E → F) :
    localReg_conv φ f = (f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] φ : E → F) := rfl

omit [NormedSpace ℝ F] in
theorem localReg_locInt {f : E → F} (hf : MemLp f 2 volume) : LocallyIntegrable f volume :=
  hf.locallyIntegrable one_le_two

theorem localReg_conv_integrable {φ : E → ℝ} (h : localReg_Ker φ) {f : E → F}
    (hf : LocallyIntegrable f volume) (x : E) : Integrable (fun y => φ (x - y) • f y) volume :=
  h.compact.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hf h.smooth.continuous x

theorem localReg_conv_smooth {φ : E → ℝ} (h : localReg_Ker φ) {f : E → F}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (localReg_conv φ f) := by
  rw [localReg_conv_eq]
  exact h.compact.contDiff_convolution_right _ hf h.smooth

theorem localReg_conv_d {φ : E → ℝ} (h : localReg_Ker φ) {f : E → F}
    (hf : LocallyIntegrable f volume) (i : Fin 3) :
    localReg_d i (localReg_conv φ f) = localReg_conv (localReg_d i φ) f := by
  ext1 x
  have h1 := h.compact.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hf
    (h.smooth.of_le (by simp)) x
  rw [localReg_d, localReg_conv_eq, h1.fderiv]
  exact convolution_precompR_apply _ hf (h.compact.fderiv ℝ)
    (h.smooth.continuous_fderiv (by simp)) x (ee i)

theorem localReg_conv_sub {φ : E → ℝ} (h : localReg_Ker φ) {f g : E → F}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    localReg_conv φ (fun x => f x - g x) = fun x => localReg_conv φ f x - localReg_conv φ g x := by
  ext1 x
  simp only [localReg_conv, smul_sub]
  exact integral_sub (localReg_conv_integrable h hf x) (localReg_conv_integrable h hg x)

theorem localReg_conv_add {φ : E → ℝ} (h : localReg_Ker φ) {f g : E → F}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    localReg_conv φ (fun x => f x + g x) = fun x => localReg_conv φ f x + localReg_conv φ g x := by
  ext1 x
  simp only [localReg_conv, smul_add]
  exact integral_add (localReg_conv_integrable h hf x) (localReg_conv_integrable h hg x)

theorem localReg_conv_clm [CompleteSpace F₁] [CompleteSpace F₂] {φ : E → ℝ} (h : localReg_Ker φ)
    (L : F₁ →L[ℝ] F₂) {f : E → F₁} (hf : LocallyIntegrable f volume) :
    localReg_conv φ (fun x => L (f x)) = fun x => L (localReg_conv φ f x) := by
  ext1 x
  simp only [localReg_conv]
  rw [← L.integral_comp_comm (localReg_conv_integrable h hf x)]
  simp only [map_smul]

/-! ## Weak derivatives -/

/-- `g` is the weak partial derivative of `f` on the whole space. -/
def localReg_WD (i : Fin 3) (f g : E → F) : Prop := ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ →
  HasCompactSupport ψ → ∫ y, localReg_d i ψ y • f y = - ∫ y, ψ y • g y

theorem localReg_Ker.shift {φ : E → ℝ} (h : localReg_Ker φ) (x : E) :
    localReg_Ker (fun y => φ (x - y)) :=
  ⟨h.smooth.comp (contDiff_const.sub contDiff_id),
    h.compact.comp_homeomorph (Homeomorph.subLeft x)⟩

theorem localReg_d_shift {φ : E → ℝ} (h : localReg_Ker φ) (x y : E) (i : Fin 3) :
    localReg_d i (fun y => φ (x - y)) y = -localReg_d i φ (x - y) := by
  have h1 : HasFDerivAt (fun y => x - y) (-ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_sub x
  have h2 := (bridge_smooth_diff h.smooth (x - y)).hasFDerivAt.comp y h1
  rw [localReg_d]
  erw [h2.fderiv]
  simp [localReg_d]

/-- A derivative of the kernel moves to the field. -/
theorem localReg_conv_weak {φ : E → ℝ} (h : localReg_Ker φ) {i : Fin 3} {f g : E → F}
    (hw : localReg_WD i f g) : localReg_conv (localReg_d i φ) f = localReg_conv φ g := by
  ext1 x
  have h1 := hw _ (h.shift x).smooth (h.shift x).compact
  simp only [localReg_d_shift h, neg_smul, integral_neg, neg_inj] at h1
  exact h1

theorem localReg_WD_smooth {f : E → F} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    localReg_WD i f (localReg_d i f) := fun ψ hψ hc => by
  have h1 : ∀ {a : E → ℝ} {b : E → F}, Continuous a → HasCompactSupport a → Continuous b →
      Integrable (fun x => a x • b x) volume := fun ha hc hb =>
    (ha.smul hb).integrable_of_hasCompactSupport hc.smul_right
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (f := ψ) (g := f)
    (v := ee i)
    (h1 (localReg_d_smooth hψ i).continuous (localReg_d_compact hc i) hf.continuous)
    (h1 hψ.continuous hc (localReg_d_smooth hf i).continuous) (h1 hψ.continuous hc hf.continuous)
    (fun x _ => bridge_smooth_diff hψ x) (fun x _ => bridge_smooth_diff hf x)
  simp only [localReg_d]
  rw [h, neg_neg]

/-! ## Young's inequality -/

theorem localReg_young_point {k u : E → ℝ≥0∞} (hk : AEMeasurable k volume)
    (hu : AEMeasurable u volume) :
    (∫⁻ y, k y * u y) ^ 2 ≤ (∫⁻ y, k y) * ∫⁻ y, k y * u y ^ 2 := by
  have h2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  have h3 : ∀ a : ℝ≥0∞, a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := fun a => by
    rw [← sq, ← ENNReal.rpow_natCast]; exact h2 a
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E) Real.HolderConjugate.two_two
    (f := fun y => k y ^ (1 / 2 : ℝ)) (g := fun y => k y ^ (1 / 2 : ℝ) * u y)
    (hk.pow_const _) ((hk.pow_const _).mul hu)
  have e1 : ∀ y, ((fun y => k y ^ (1 / 2 : ℝ)) * fun y => k y ^ (1 / 2 : ℝ) * u y) y
      = k y * u y := fun y => by
    rw [Pi.mul_apply, ← mul_assoc, h3]
  have e2 : ∀ y, (k y ^ (1 / 2 : ℝ) * u y) ^ (2 : ℝ) = k y * u y ^ 2 := fun y => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h2]
    congr 1
    exact_mod_cast ENNReal.rpow_natCast (u y) 2
  simp only [e1, e2, h2] at h
  calc (∫⁻ y, k y * u y) ^ 2 ≤ ((∫⁻ y, k y) ^ (1 / 2 : ℝ) *
        (∫⁻ y, k y * u y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast]
      exact congrArg₂ _ (h2 _) (h2 _)

theorem localReg_young_sq {k u : E → ℝ≥0∞} (hk : Measurable k) (hu : AEMeasurable u volume) :
    ∫⁻ x, (∫⁻ y, k (x - y) * u y) ^ 2 ≤ (∫⁻ z, k z) ^ 2 * ∫⁻ y, u y ^ 2 := by
  have h1 : ∀ x, ∫⁻ y, k (x - y) = ∫⁻ z, k z := fun x => lintegral_sub_left_eq_self k x
  have h1' : ∀ y, ∫⁻ x, k (x - y) = ∫⁻ z, k z := fun y => lintegral_sub_right_eq_self k y
  have hm : ∀ x : E, Measurable fun y => k (x - y) := fun x =>
    hk.comp (measurable_const.sub measurable_id)
  calc ∫⁻ x, (∫⁻ y, k (x - y) * u y) ^ 2
      ≤ ∫⁻ x, (∫⁻ z, k z) * ∫⁻ y, k (x - y) * u y ^ 2 := lintegral_mono fun x => by
        have h := localReg_young_point (hm x).aemeasurable hu
        rwa [h1 x] at h
    _ = (∫⁻ z, k z) * ∫⁻ x, ∫⁻ y, k (x - y) * u y ^ 2 := by
        refine lintegral_const_mul'' _ ?_
        refine AEMeasurable.lintegral_prod_right' (f := fun p : E × E => k (p.1 - p.2) * u p.2 ^ 2) ?_
        exact (hk.comp measurable_sub).aemeasurable.mul
          ((hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).pow_const _)
    _ = (∫⁻ z, k z) * ∫⁻ y, ∫⁻ x, k (x - y) * u y ^ 2 := by
        rw [lintegral_lintegral_swap]
        exact (hk.comp measurable_sub).aemeasurable.mul
          ((hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).pow_const _)
    _ = (∫⁻ z, k z) * ∫⁻ y, (∫⁻ z, k z) * u y ^ 2 := by
        congr 1
        refine lintegral_congr fun y => ?_
        have h4 : Measurable fun x : E => k (x - y) := hk.comp (measurable_id.sub measurable_const)
        rw [lintegral_mul_const _ h4, h1' y]
    _ = _ := by
        rw [lintegral_const_mul'' _ (hu.pow_const _), sq, mul_assoc]

omit [NormedSpace ℝ F] in
theorem localReg_eLpNorm_sq {f : E → F} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 (volume : Measure E) ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

omit [NormedSpace ℝ F] [NormedSpace ℝ F₁] in
/-- Young's inequality for a function that is dominated by a convolution. -/
theorem localReg_young {k : E → ℝ} (hk : Continuous k) {f : E → F} {g : E → F₁}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (h : ∀ x, ‖g x‖ₑ ≤ ∫⁻ y, ‖k (x - y)‖ₑ * ‖f y‖ₑ) :
    eLpNorm g 2 (volume : Measure E) ≤ (∫⁻ z, ‖k z‖ₑ) * eLpNorm f 2 volume := by
  have h1 : eLpNorm g 2 (volume : Measure E) ^ 2 ≤ ((∫⁻ z, ‖k z‖ₑ) * eLpNorm f 2 volume) ^ 2 := by
    rw [mul_pow, localReg_eLpNorm_sq hf, localReg_eLpNorm_sq hg]
    refine (lintegral_mono fun x => ?_).trans (localReg_young_sq
      (k := fun z => ‖k z‖ₑ) (u := fun y => ‖f y‖ₑ) hk.measurable.eNorm hf.eNorm)
    gcongr
    exact h x
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1

theorem localReg_conv_le {φ : E → ℝ} (h : localReg_Ker φ) {f : E → F}
    (hf : MemLp f 2 volume) :
    eLpNorm (localReg_conv φ f) 2 (volume : Measure E) ≤ (∫⁻ z, ‖φ z‖ₑ) * eLpNorm f 2 volume :=
  localReg_young h.smooth.continuous hf.aestronglyMeasurable
    (localReg_conv_smooth h (localReg_locInt hf)).continuous.aestronglyMeasurable fun x => by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
      rw [eNorm_smul]

theorem localReg_Ker.lintegral_lt_top {φ : E → ℝ} (h : localReg_Ker φ) :
    ∫⁻ z, ‖φ z‖ₑ < ⊤ :=
  (h.smooth.continuous.integrable_of_hasCompactSupport h.compact).2

/-- A smooth kernel maps `L²` to the smooth functions, with a bound in every order. -/
theorem localReg_conv_N (m : ℕ) {φ : E → ℝ} (h : localReg_Ker φ) : ∃ C : ℝ≥0,
    ∀ f : E → F, MemLp f 2 volume → localReg_N m (localReg_conv φ f) ≤ C * eLpNorm f 2 volume := by
  induction m generalizing φ with
  | zero =>
    refine ⟨(∫⁻ z, ‖φ z‖ₑ).toNNReal, fun f hf => ?_⟩
    rw [ENNReal.coe_toNNReal h.lintegral_lt_top.ne]
    exact localReg_conv_le h hf
  | succ m ih =>
    choose C hC using fun i => ih (h.d i)
    refine ⟨(∫⁻ z, ‖φ z‖ₑ).toNNReal + ∑ i, C i, fun f hf => ?_⟩
    rw [localReg_N, ENNReal.coe_add, add_mul, ENNReal.ofNNReal_finsetSum, Finset.sum_mul,
      ENNReal.coe_toNNReal h.lintegral_lt_top.ne]
    refine add_le_add (localReg_conv_le h hf) (Finset.sum_le_sum fun i _ => ?_)
    rw [localReg_conv_d h (localReg_locInt hf)]
    exact hC i f hf

end ClosedNS.Flat
