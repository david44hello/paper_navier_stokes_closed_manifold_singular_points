-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.LocalReg.Moll

/-!
# The scaled mollifiers

`localReg_moll n f` is the convolution of `f` with a smooth kernel of integral one that is
supported in the ball of radius `2⁻ⁿ`. It converges to `f` in `L²`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution

noncomputable section

namespace ClosedNS.Flat

variable {F F₁ F₂ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- The mollifier at scale one. -/
def localReg_rho : E → ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : E)).normed volume

theorem localReg_rho_ker : localReg_Ker localReg_rho :=
  ⟨ContDiffBump.contDiff_normed _, ContDiffBump.hasCompactSupport_normed _⟩

theorem localReg_rho_nonneg (x : E) : 0 ≤ localReg_rho x := ContDiffBump.nonneg_normed _ x

theorem localReg_rho_integral : ∫ x, localReg_rho x = 1 := ContDiffBump.integral_normed _

theorem localReg_rho_support {x : E} (hx : 1 < ‖x‖) : localReg_rho x = 0 := by
  by_contra h
  have h1 : x ∈ Function.support localReg_rho := h
  rw [localReg_rho, ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h1
  exact absurd h1 (not_lt.2 hx.le)

/-- The radius `2⁻ⁿ` of the `n`-th mollifier. -/
def localReg_eps (n : ℕ) : ℝ := (1 / 2) ^ n

theorem localReg_eps_pos (n : ℕ) : 0 < localReg_eps n := by unfold localReg_eps; positivity

theorem localReg_eps_le (n : ℕ) : localReg_eps n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem localReg_eps_tendsto : Tendsto localReg_eps atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The `n`-th mollifier. -/
def localReg_ker (n : ℕ) (x : E) : ℝ :=
  (localReg_eps n ^ 3)⁻¹ * localReg_rho ((localReg_eps n)⁻¹ • x)

theorem localReg_ker_ker (n : ℕ) : localReg_Ker (localReg_ker n) where
  smooth := contDiff_const.mul (localReg_rho_ker.smooth.comp (contDiff_const_smul _))
  compact := (localReg_rho_ker.compact.comp_smul (inv_ne_zero (localReg_eps_pos n).ne')).mul_left

theorem localReg_ker_nonneg (n : ℕ) (x : E) : 0 ≤ localReg_ker n x :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg (localReg_eps_pos n).le _)) (localReg_rho_nonneg _)

/-- Integrals of scaled functions do not depend on the scale. -/
theorem localReg_scale (n : ℕ) (h : E → ℝ) :
    ∫ x, (localReg_eps n ^ 3)⁻¹ * h ((localReg_eps n)⁻¹ • x) = ∫ x, h x := by
  have h0 := (pow_pos (localReg_eps_pos n) 3).ne'
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume h
    (localReg_eps_pos n).le, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ h0, one_mul]

theorem localReg_ker_integral (n : ℕ) : ∫ x, localReg_ker n x = 1 :=
  (localReg_scale n _).trans localReg_rho_integral

theorem localReg_ker_lintegral (n : ℕ) : ∫⁻ x, ‖localReg_ker n x‖ₑ = 1 := by
  have h1 := (localReg_ker_ker n).smooth.continuous.integrable_of_hasCompactSupport (μ := volume)
    (localReg_ker_ker n).compact
  rw [← ofReal_integral_norm_eq_lintegral_eNorm h1]
  simp only [Real.norm_of_nonneg (localReg_ker_nonneg n _), localReg_ker_integral, ENNReal.ofReal_one]

theorem localReg_ker_support {n : ℕ} {x : E} (hx : localReg_eps n < ‖x‖) :
    localReg_ker n x = 0 := by
  have h0 := localReg_eps_pos n
  rw [localReg_ker, localReg_rho_support, mul_zero]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_div, one_lt_div h0]
  exact hx

/-- The weighted integral of the derivative of the mollifier is bounded. -/
theorem localReg_ker_d_bound (i : Fin 3) : ∃ C : ℝ≥0, ∀ n,
    ∫⁻ x, ‖‖x‖ * localReg_d i (localReg_ker n) x‖ₑ ≤ C := by
  refine ⟨(∫ x, ‖‖x‖ * localReg_d i localReg_rho x‖).toNNReal, fun n => ?_⟩
  have h0 := localReg_eps_pos n
  have hk := (localReg_ker_ker n).d i
  have h1 : Integrable (fun x => ‖x‖ * localReg_d i (localReg_ker n) x) volume :=
    (continuous_norm.mul hk.smooth.continuous).integrable_of_hasCompactSupport hk.compact.mul_left
  have h2 : ∀ x, localReg_d i (localReg_ker n) x = (localReg_eps n ^ 3)⁻¹ *
      ((localReg_eps n)⁻¹ * localReg_d i localReg_rho ((localReg_eps n)⁻¹ • x)) := fun x => by
    have h3 : HasFDerivAt (fun x : E => (localReg_eps n)⁻¹ • x)
        ((localReg_eps n)⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      ((localReg_eps n)⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt
    have h4 := ((bridge_smooth_diff localReg_rho_ker.smooth _).hasFDerivAt.comp x h3).const_mul
      (localReg_eps n ^ 3)⁻¹
    rw [localReg_d]
    erw [h4.fderiv]
    simp [localReg_d]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm h1]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  rw [← localReg_scale n fun x => ‖‖x‖ * localReg_d i localReg_rho x‖]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [h2, norm_mul, norm_smul, norm_inv, norm_pow, norm_norm, Real.norm_of_nonneg h0.le]
  ring

/-- Mollification at scale `2⁻ⁿ`. -/
def localReg_moll (n : ℕ) (f : E → F) : E → F := localReg_conv (localReg_ker n) f

theorem localReg_moll_smooth (n : ℕ) {f : E → F} (hf : MemLp f 2 volume) :
    ContDiff ℝ ∞ (localReg_moll n f) := localReg_conv_smooth (localReg_ker_ker n) (localReg_locInt hf)

theorem localReg_moll_le (n : ℕ) {f : E → F} (hf : MemLp f 2 volume) :
    eLpNorm (localReg_moll n f) 2 (volume : Measure E) ≤ eLpNorm f 2 volume := by
  have h := localReg_conv_le (localReg_ker_ker n) hf
  rwa [localReg_ker_lintegral, one_mul] at h

theorem localReg_moll_memLp (n : ℕ) {f : E → F} (hf : MemLp f 2 volume) :
    MemLp (localReg_moll n f) 2 volume :=
  (memLp_iff_eLpNorm_of_pos (by norm_num)).2 ((localReg_moll_le n hf).trans_lt hf.eLpNorm_lt_top)

/-- The mollified field at `x` is close to any vector to which the field is close near `x`. -/
theorem localReg_moll_near [CompleteSpace F] (n : ℕ) {f : E → F} (hf : LocallyIntegrable f volume)
    {x : E} {c : F} {δ : ℝ} (h : ∀ y, ‖x - y‖ ≤ localReg_eps n → ‖f y - c‖ ≤ δ) :
    ‖localReg_moll n f x - c‖ ≤ δ := by
  have hk := (localReg_ker_ker n).shift x
  have hki := hk.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) hk.compact
  have h1 : ∫ y, localReg_ker n (x - y) = 1 := by
    rw [integral_sub_left_eq_self (fun y => localReg_ker n y), localReg_ker_integral]
  have h2 : localReg_moll n f x - c = ∫ y, localReg_ker n (x - y) • (f y - c) := by
    simp only [smul_sub]
    rw [integral_sub (localReg_conv_integrable (localReg_ker_ker n) hf x) (hki.smul_const c),
      integral_smul_const, h1, one_smul]
    rfl
  rw [h2]
  calc ‖∫ y, localReg_ker n (x - y) • (f y - c)‖ ≤ ∫ y, localReg_ker n (x - y) * δ := by
        refine norm_integral_le_of_norm_le (hki.mul_const δ) (ae_of_all _ fun y => ?_)
        rw [norm_smul, Real.norm_of_nonneg (localReg_ker_nonneg n _)]
        by_cases hy : ‖x - y‖ ≤ localReg_eps n
        · exact mul_le_mul_of_nonneg_left (h y hy) (localReg_ker_nonneg n _)
        · rw [localReg_ker_support (not_le.1 hy), zero_mul, zero_mul]
    _ = δ := by rw [integral_mul_const, h1, one_mul]

theorem localReg_moll_support (n : ℕ) {f : E → F} {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0) {x : E}
    (hx : R + 1 < ‖x‖) : localReg_moll n f x = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  by_cases hy : ‖x - y‖ ≤ localReg_eps n
  · have h1 : R < ‖y‖ := by
      have := norm_sub_norm_le x y
      linarith [localReg_eps_le n]
    simp [hR y h1]
  · simp [localReg_ker_support (not_le.1 hy)]

/-- Mollification converges in `L²`. -/
theorem localReg_moll_tendsto [CompleteSpace F] {f : E → F} (hf : MemLp f 2 volume) :
    Tendsto (fun n => eLpNorm (fun x => localReg_moll n f x - f x) 2 (volume : Measure E))
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ3 : δ / 3 ≠ 0 := (ENNReal.div_pos hδ.ne' (by norm_num)).ne'
  obtain ⟨g, hgc, hfg, hgk, hgL⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδ3
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x, R < ‖x‖ → g x = 0 := by
    obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : E)
    refine ⟨R, fun x hx => by_contra fun h => ?_⟩
    have := hR (subset_tsupport g h)
    rw [mem_closedBall_zero_iff] at this
    exact absurd this (not_le.2 hx)
  set V := (volume (closedBall (0 : E) (R + 1))) ^ (1 / (2 : ℝ≥0∞).toReal)
  have hV : V ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne).ne
  obtain ⟨η, hη, hηV⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * V ≤ δ / 3 := by
    have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal η * V) (𝓝[>] 0) (𝓝 0) := by
      have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))) (Or.inr hV)
      simpa using h2
    have h3 := (ENNReal.tendsto_nhds_zero.1 h1) _ (pos_iff_ne_zero.2 hδ3)
    obtain ⟨η, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨η, h5, h4⟩
  obtain ⟨r, hr, hu⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hgk) η hη
  filter_upwards [localReg_eps_tendsto.eventually (gt_mem_nhds hr)] with n hn
  have h1 : eLpNorm (localReg_moll n g - g) 2 (volume : Measure E) ≤ δ / 3 := by
    refine (eLpNorm_sub_le_of_dist_bdd volume (by norm_num)
      (s := closedBall (0 : E) (R + 1)) measurableSet_closedBall.nullMeasurableSet hη.le
      ?_ (fun x => ?_) ?_ ?_).trans hηV
    · exact ((localReg_moll_smooth n hgL).continuous.sub hgk).aestronglyMeasurable
    · rw [dist_eq_norm]
      refine localReg_moll_near n (localReg_locInt hgL) fun y hy => ?_
      have := hu (a := y) (b := x) (by rw [dist_comm, dist_eq_norm]; exact hy.trans_lt hn)
      rw [dist_eq_norm] at this
      exact this.le
    · intro x hx
      rw [mem_closedBall_zero_iff]
      exact not_lt.1 fun h => hx (localReg_moll_support n hR h)
    · intro x hx
      rw [mem_closedBall_zero_iff]
      exact not_lt.1 fun h => hx (hR x (by linarith))
  have h2 : eLpNorm (localReg_moll n (fun x => f x - g x)) 2 (volume : Measure E) ≤ δ / 3 :=
    (localReg_moll_le n (hf.sub hgL)).trans hfg
  have h3 : (fun x => localReg_moll n f x - f x) = (localReg_moll n (fun x => f x - g x)
      + (localReg_moll n g - g)) - (f - g) := by
    ext1 x
    have h4 := congrFun (localReg_conv_sub (localReg_ker_ker n) (localReg_locInt hf)
      (localReg_locInt hgL)) x
    simp only [Pi.add_apply, Pi.sub_apply, localReg_moll]
    rw [h4]
    abel
  rw [h3]
  calc _ ≤ (δ / 3 + δ / 3) + δ / 3 := (eLpNorm_sub_le one_le_two).trans
        (add_le_add ((eLpNorm_add_le one_le_two).trans (add_le_add h2 h1)) hfg)
    _ = δ := ENNReal.add_thirds δ

end ClosedNS.Flat
