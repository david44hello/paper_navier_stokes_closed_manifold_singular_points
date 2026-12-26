-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.SobNorm
public import ClosedNS.Flat.HeatPotential.Curl

/-!
# Sobolev norms on the unit ball

The sum of the `L²` norms over the unit ball of the derivatives up to order `m`, and its
behaviour under multiplication by smooth functions and under differentiation.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS

open Flat (E sobE)

variable {F F₁ F₂ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- The Lebesgue measure on the unit ball. -/
abbrev levelSource_mu : Measure E := volume.restrict (ball (0 : E) 1)

/-- The sum of the `L²` norms over the unit ball of the derivatives up to order `m`. -/
def levelSource_loc (m : ℕ) (f : E → F) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (m + 1), eLpNorm (iteratedFDeriv ℝ k f) 2 levelSource_mu

theorem levelSource_loc_congr {m : ℕ} {f g : E → F} (h : ∀ y ∈ ball (0 : E) 1, f y = g y) :
    levelSource_loc m f = levelSource_loc m g := by
  refine Finset.sum_congr rfl fun k _ => eLpNorm_congr_ae ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy => ?_)
  have h1 : f =ᶠ[𝓝 y] g := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz using h z hz
  exact (h1.iteratedFDeriv ℝ k).self_of_nhds

theorem levelSource_loc_mono {m n : ℕ} (h : m ≤ n) (f : E → F) :
    levelSource_loc m f ≤ levelSource_loc n f :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (by lia))

theorem levelSource_loc_le_sobE (m : ℕ) (f : E → F) : levelSource_loc m f ≤ sobE m f :=
  Finset.sum_le_sum fun _ _ => eLpNorm_mono_measure _ Measure.restrict_le_self

/-- The derivatives of a function that is smooth on an open set are continuous there. -/
theorem levelSource_continuousOn {W : Set E} (hW : IsOpen W) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f W) (k : ℕ) : ContinuousOn (iteratedFDeriv ℝ k f) W := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
    hW.uniqueDiffOn
  exact h.congr fun y hy => (iteratedFDerivWithin_of_isOpen k hW hy).symm

theorem levelSource_aesm {W : Set E} (hW : IsOpen W) (hK : closedBall (0 : E) 1 ⊆ W) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f W) (k : ℕ) :
    AEStronglyMeasurable (iteratedFDeriv ℝ k f) levelSource_mu :=
  ((levelSource_continuousOn hW hf k).mono (ball_subset_closedBall.trans hK)).aestronglyMeasurable
    measurableSet_ball

omit [NormedSpace ℝ F] in
/-- A pointwise bound by finitely many functions gives a bound of the norms in `L²`. -/
theorem levelSource_norm_le {μ : Measure E} {ι : Type*} {s : Finset ι} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] {f : E → F} {g : ∀ i, E → X i} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) μ)
    (h : ∀ᵐ y ∂μ, ‖f y‖ ≤ C * ∑ i ∈ s, ‖g i y‖) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal C * ∑ i ∈ s, eLpNorm (g i) 2 μ := by
  have hs : AEStronglyMeasurable (fun y => ∑ i ∈ s, ‖g i y‖) μ :=
    Finset.aestronglyMeasurable_fun_sum s fun i hi => (hg i hi).norm
  have h1 : eLpNorm f 2 μ ≤ ENNReal.ofReal C * eLpNorm (fun y => ∑ i ∈ s, ‖g i y‖) 2 μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf ?_ 2
    filter_upwards [h] with y hy
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
  refine h1.trans ?_
  gcongr
  have h2 := eLpNorm_sum_le (μ := μ) (p := 2) (f := fun i y => ‖g i y‖) (s := s) (by norm_num)
  have h3 : (∑ i ∈ s, fun y => ‖g i y‖) = fun y => ∑ i ∈ s, ‖g i y‖ := by
    funext y; simp
  rw [h3] at h2
  refine h2.trans (Finset.sum_le_sum fun i hi => ?_)
  rw [eLpNorm_norm _ (hg i hi)]

/-- Pointwise bound of the derivatives of a product with a fixed smooth function. -/
theorem levelSource_mul_pointwise (L : F₁ →L[ℝ] F₂ →L[ℝ] F) (m : ℕ) {a : E → F₁} {W : Set E}
    (hW : IsOpen W) (hK : closedBall (0 : E) 1 ⊆ W) (ha : ContDiffOn ℝ ∞ a W) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : E → F₂, ContDiffOn ℝ ∞ g W → ∀ k ≤ m, ∀ y ∈ closedBall (0 : E) 1,
      ‖iteratedFDeriv ℝ k (fun y => L (a y) (g y)) y‖
        ≤ C * ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j g y‖ := by
  have h1 : ∀ i : ℕ, ∃ A : ℝ, ∀ y ∈ closedBall (0 : E) 1, ‖iteratedFDeriv ℝ i a y‖ ≤ A :=
    fun i => (isCompact_closedBall 0 1).exists_bound_of_continuousOn
      ((levelSource_continuousOn hW ha i).mono hK)
  choose A hA using h1
  have hA0 : ∀ i, 0 ≤ A i := fun i =>
    (norm_nonneg _).trans (hA i 0 (mem_closedBall_self zero_le_one))
  set B : ℝ := ∑ i ∈ Finset.range (m + 1), A i with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => hA0 i
  have hC : 0 ≤ ‖L‖ * ((m + 1) * (2 ^ m * B)) := by positivity
  refine ⟨‖L‖ * ((m + 1) * (2 ^ m * B)) + 1, by linarith, fun g hg k hk y hy => ?_⟩
  set Sg : ℝ := ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j g y‖ with hSg
  have hS0 : 0 ≤ Sg := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hyW := hK hy
  have h2 := L.norm_iteratedFDerivWithin_le_of_bilinear ha hg hW.uniqueDiffOn hyW (n := k)
    (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hW hyW] at h2
  have h3 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i a y‖ *
      ‖iteratedFDeriv ℝ (k - i) g y‖ ≤ ∑ _i ∈ Finset.range (k + 1), 2 ^ m * B * Sg := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have e1 : (k.choose i : ℝ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow k i).trans (Nat.pow_le_pow_right two_pos hk)
      exact_mod_cast this
    have e2 : ‖iteratedFDeriv ℝ i a y‖ ≤ B :=
      (hA i y hy).trans (Finset.single_le_sum (f := A) (fun j _ => hA0 j)
        (Finset.mem_range.2 (by lia)))
    have e3 : ‖iteratedFDeriv ℝ (k - i) g y‖ ≤ Sg :=
      Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j g y‖) (fun j _ => norm_nonneg _)
        (Finset.mem_range.2 (by lia))
    gcongr
  have h4 : ∑ _i ∈ Finset.range (k + 1), 2 ^ m * B * Sg ≤ (m + 1) * (2 ^ m * B * Sg) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((k + 1 : ℕ) : ℝ) ≤ m + 1 := by exact_mod_cast Nat.succ_le_succ hk
    gcongr
  calc _ ≤ ‖L‖ * ((m + 1) * (2 ^ m * B * Sg)) := by
        refine h2.trans ?_
        gcongr
        exact h3.trans h4
    _ = ‖L‖ * ((m + 1) * (2 ^ m * B)) * Sg := by ring
    _ ≤ _ := by gcongr; linarith

/-- Multiplication by a function that is smooth near the closed unit ball. -/
theorem levelSource_loc_mul (L : F₁ →L[ℝ] F₂ →L[ℝ] F) (m : ℕ) {a : E → F₁} {W : Set E}
    (hW : IsOpen W) (hK : closedBall (0 : E) 1 ⊆ W) (ha : ContDiffOn ℝ ∞ a W) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : E → F₂, ContDiffOn ℝ ∞ g W →
      levelSource_loc m (fun y => L (a y) (g y)) ≤ ENNReal.ofReal C * levelSource_loc m g := by
  obtain ⟨C, hC, h⟩ := levelSource_mul_pointwise L m hW hK ha
  refine ⟨(m + 1) * C, by positivity, fun g hg => ?_⟩
  have hLg : ContDiffOn ℝ ∞ (fun y => L (a y) (g y)) W :=
    L.isBoundedBilinearMap.contDiff.comp_contDiffOn (ha.prodMk hg)
  have h1 : ∀ k ∈ Finset.range (m + 1),
      eLpNorm (iteratedFDeriv ℝ k (fun y => L (a y) (g y))) 2 levelSource_mu
        ≤ ENNReal.ofReal C * levelSource_loc m g := fun k hk =>
    levelSource_norm_le (levelSource_aesm hW hK hLg k)
      (fun j _ => levelSource_aesm hW hK hg j)
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy =>
        h g hg k (by simpa [Nat.lt_succ_iff] using hk) y (ball_subset_closedBall hy)))
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
    mul_assoc]
  congr 1
  rw [show (m + 1 : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]

/-- A fixed linear map after a smooth function. -/
theorem levelSource_loc_clm (L : F₁ →L[ℝ] F) (m : ℕ) {W : Set E} (hW : IsOpen W)
    (hK : closedBall (0 : E) 1 ⊆ W) : ∃ C : ℝ, 0 < C ∧ ∀ g : E → F₁, ContDiffOn ℝ ∞ g W →
      levelSource_loc m (fun y => L (g y)) ≤ ENNReal.ofReal C * levelSource_loc m g := by
  exact levelSource_loc_mul (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F)) m hW hK
    (contDiffOn_const (c := L))

theorem levelSource_loc_fderiv (m : ℕ) {W : Set E} (hW : IsOpen W)
    (hK : closedBall (0 : E) 1 ⊆ W) {f : E → F} (hf : ContDiffOn ℝ ∞ f W) :
    levelSource_loc m (fderiv ℝ f) ≤ levelSource_loc (m + 1) f := by
  have h' : ContDiffOn ℝ ∞ (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (by simp)
  have h : ∀ k, eLpNorm (iteratedFDeriv ℝ k (fderiv ℝ f)) 2 levelSource_mu
      = eLpNorm (iteratedFDeriv ℝ (k + 1) f) 2 levelSource_mu := fun k =>
    eLpNorm_congr_norm_ae (levelSource_aesm hW hK h' k) (levelSource_aesm hW hK hf (k + 1))
      (Eventually.of_forall fun y => norm_iteratedFDeriv_fderiv)
  rw [levelSource_loc, levelSource_loc, Finset.sum_range_succ' _ (m + 1)]
  simp only [h]
  exact le_self_add

theorem levelSource_loc_add {m : ℕ} {W : Set E} (hW : IsOpen W) (hK : closedBall (0 : E) 1 ⊆ W)
    {f g : E → F} (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W) :
    levelSource_loc m (fun y => f y + g y) ≤ levelSource_loc m f + levelSource_loc m g := by
  rw [levelSource_loc, levelSource_loc, levelSource_loc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_add_le (by norm_num))
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy => ?_)
  have hy' := hW.mem_nhds (hK (ball_subset_closedBall hy))
  exact iteratedFDeriv_add_apply ((hf.contDiffAt hy').of_le (by exact_mod_cast le_top))
    ((hg.contDiffAt hy').of_le (by exact_mod_cast le_top))

/-- The curl of a smooth matrix times a field. -/
theorem levelSource_loc_curl (m : ℕ) {a : E → E →L[ℝ] E} {W : Set E} (hW : IsOpen W)
    (hK : closedBall (0 : E) 1 ⊆ W) (ha : ContDiffOn ℝ ∞ a W) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : E → E, ContDiffOn ℝ ∞ g W →
      levelSource_loc m (Flat.curl fun y => a y (g y))
        ≤ ENNReal.ofReal C * levelSource_loc (m + 1) g := by
  obtain ⟨C₁, h1, H1⟩ := levelSource_loc_clm Flat.heatPot_curlL m hW hK
  obtain ⟨C₂, h2, H2⟩ := levelSource_loc_mul (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (m + 1)
    hW hK ha
  refine ⟨C₁ * C₂, by positivity, fun g hg => ?_⟩
  have hag : ContDiffOn ℝ ∞ (fun y => a y (g y)) W := ha.clm_apply hg
  refine (H1 _ (hag.fderiv_of_isOpen hW (by simp))).trans ?_
  rw [ENNReal.ofReal_mul h1.le, mul_assoc]
  gcongr
  exact (levelSource_loc_fderiv m hW hK hag).trans (H2 g hg)

/-! ### Norms on the whole space -/

theorem levelSource_sobE_clm (L : F₁ →L[ℝ] F) (m : ℕ) {g : E → F₁} (hg : ContDiff ℝ ∞ g) :
    sobE m (fun y => L (g y)) ≤ ENNReal.ofReal ‖L‖ * sobE m g := by
  rw [sobE, sobE, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hLg : ContDiff ℝ ∞ (fun y => L (g y)) := L.contDiff.comp hg
  have hm : AEStronglyMeasurable (iteratedFDeriv ℝ k fun y => L (g y)) volume :=
    Continuous.aestronglyMeasurable (hLg.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm
    (Eventually.of_forall fun y => L.norm_iteratedFDeriv_comp_left hg.contDiffAt
      (by exact_mod_cast le_top)) 2

theorem levelSource_eLpNorm_le_sobE {m : ℕ} {g : E → F} (hg : Continuous g) :
    eLpNorm g 2 volume ≤ sobE m g := by
  have h : eLpNorm (iteratedFDeriv ℝ 0 g) 2 volume = eLpNorm g 2 volume := by
    refine eLpNorm_congr_norm_ae ?_ hg.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    · rw [iteratedFDeriv_zero_eq_comp]
      exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp hg).aestronglyMeasurable
    · exact norm_iteratedFDeriv_zero
  rw [← h, sobE]
  exact Finset.single_le_sum (f := fun k => eLpNorm (iteratedFDeriv ℝ k g) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_range.2 (by lia))

theorem levelSource_eLpNorm_fderiv_le_sobE {m : ℕ} {g : E → F} (hg : ContDiff ℝ ∞ g) :
    eLpNorm (fderiv ℝ g) 2 volume ≤ sobE (m + 1) g := by
  have h : eLpNorm (iteratedFDeriv ℝ 1 g) 2 volume = eLpNorm (fderiv ℝ g) 2 volume :=
    eLpNorm_congr_norm_ae
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
      (hg.continuous_fderiv (by simp)).aestronglyMeasurable
      (Eventually.of_forall fun y => norm_iteratedFDeriv_one g)
  rw [← h, sobE]
  exact Finset.single_le_sum (f := fun k => eLpNorm (iteratedFDeriv ℝ k g) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_range.2 (by lia))

/-- The Sobolev inequality for the sixth power. -/
theorem levelSource_six [FiniteDimensional ℝ F] : ∃ C : ℝ, 0 < C ∧ ∀ g : E → F, ContDiff ℝ ∞ g →
    HasCompactSupport g → eLpNorm g 6 volume ≤ ENNReal.ofReal C * eLpNorm (fderiv ℝ g) 2 volume := by
  refine ⟨SNormLESNormFDerivOfEqConst F (volume : Measure E) 2 + 1, by positivity,
    fun g hg hc => ?_⟩
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (F := F) (volume : Measure E) (hg.of_le (by simp)) hc
    (p := 2) (p' := 6) (by norm_num) (by simp) (by simp; norm_num)
  refine h.trans ?_
  refine mul_le_mul' ?_ le_rfl
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_coe_nnreal]
  exact le_self_add

omit [NormedSpace ℝ F] in
/-- Interpolation of the third power between the second and the sixth. -/
theorem levelSource_three {g : E → F} (hg : Continuous g) :
    eLpNorm g 3 volume ≤ eLpNorm g 2 volume ^ (1 / 2 : ℝ) * eLpNorm g 6 volume ^ (1 / 2 : ℝ) := by
  have hm := hg.aestronglyMeasurable (μ := (volume : Measure E))
  have he : Measurable fun y => ‖g y‖ₑ := hg.eNorm.measurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := (volume : Measure E))
    (he.pow_const (2 : ℝ)).aemeasurable (he.pow_const (6 : ℝ)).aemeasurable
    (p := 3 / 4) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have h1 : ∀ a : ℝ≥0∞, (a ^ (2 : ℝ)) ^ (3 / 4 : ℝ) * (a ^ (6 : ℝ)) ^ (1 / 4 : ℝ) = a ^ (3 : ℝ) := by
    intro a
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp only [h1] at h
  have h2 := ENNReal.rpow_le_rpow h (z := 1 / 3) (by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num at h2 ⊢
  exact h2

/-- A product of a function and one factor in the third power. -/
theorem levelSource_product [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂]
    (L : F₁ →L[ℝ] F₂ →L[ℝ] F) : ∃ C : ℝ, 0 < C ∧ ∀ (f : E → F₁) (g : E → F₂), ContDiff ℝ ∞ f →
      HasCompactSupport f → ContDiff ℝ ∞ g → HasCompactSupport g →
      eLpNorm (fun y => L (f y) (g y)) 2 volume ≤ ENNReal.ofReal C *
        (sobE 0 f ^ (1 / 2 : ℝ) * sobE 1 f ^ (1 / 2 : ℝ)) * sobE 1 g := by
  obtain ⟨C₁, h1, H1⟩ := levelSource_six (F := F₁)
  obtain ⟨C₂, h2, H2⟩ := levelSource_six (F := F₂)
  refine ⟨(‖L‖ + 1) * (C₁ ^ (1 / 2 : ℝ) * C₂), by positivity, fun f g hf hfc hg hgc => ?_⟩
  have : ENNReal.HolderTriple 3 6 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  have h3 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 3) (q := 6) (r := 2) (μ := volume)
    (f := f) (g := g) (fun v w => L v w) (‖L‖₊ + 1) (by fun_prop) hf.continuous.aestronglyMeasurable
    hg.continuous.aestronglyMeasurable (Eventually.of_forall fun y => by
      refine (L.le_opNorm₂ (f y) (g y)).trans ?_
      push_cast
      gcongr
      linarith)
  refine h3.trans ?_
  have e1 := levelSource_three hf.continuous
  have e2 := (H1 f hf hfc).trans (mul_le_mul_right (levelSource_eLpNorm_fderiv_le_sobE (m := 0) hf) _)
  have e3 := (H2 g hg hgc).trans (mul_le_mul_right (levelSource_eLpNorm_fderiv_le_sobE (m := 0) hg) _)
  have e4 := levelSource_eLpNorm_le_sobE (m := 0) hf.continuous
  calc _ ≤ ((‖L‖₊ + 1 : ℝ≥0) : ℝ≥0∞) * (sobE 0 f ^ (1 / 2 : ℝ)
        * (ENNReal.ofReal C₁ * sobE 1 f) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal C₂ * sobE 1 g) := by
        gcongr
        refine e1.trans ?_
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_pos h1,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          show ENNReal.ofReal (‖L‖ + 1) = ((‖L‖₊ + 1 : ℝ≥0) : ℝ≥0∞) by
            rw [← ENNReal.ofReal_coe_nnreal]; rfl]
        ring

end ClosedNS
