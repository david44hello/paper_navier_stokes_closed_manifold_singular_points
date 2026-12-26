-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.Cutoff

/-!
# The radial kernel and one integral over balls

A radial smooth function `φ` with integral one, supported in the unit ball, for which `φ(z) z` is
minus the gradient of a function `η` supported in the unit ball. The square of `1/(s + |x + ρz|)`
has integral at most `J/ρ²` over the unit ball, for all `s > 0` and all `x`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

/-- The closed unit ball, the set of parameters of all averages. -/
abbrev profileCut_ball : Set E := closedBall 0 1

theorem profileCut_isCompact_ball : IsCompact profileCut_ball := isCompact_closedBall _ _

/-- The inverse square of the distance is integrable near the origin. -/
theorem profileCut_integrable_sq : IntegrableOn (fun x : E => ‖x‖⁻¹ ^ 2) (closedBall 0 1) := by
  have hdim : Module.finrank ℝ E = 3 := by simp
  have h : IntegrableOn (fun x : E => ‖x‖⁻¹ ^ 2) (ball 0 2) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by rw [hdim]; norm_num)
      (by rw [hdim]; norm_num) ?_ (by fun_prop)
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_neg (norm_nonneg x), inv_pow]
    norm_cast
  exact h.mono_set (closedBall_subset_ball (by norm_num))

/-- The averages of the inverse square of the distance, uniformly in the centre. -/
theorem profileCut_exists_J : ∃ J : ℝ, 0 < J ∧ ∀ (s ρ : ℝ) (x : E), 0 < s → 0 < ρ →
    ∫ z in profileCut_ball, (s + ‖x + ρ • z‖)⁻¹ ^ 2 ≤ J * ρ⁻¹ ^ 2 := by
  set I := ∫ x in closedBall (0 : E) 1, ‖x‖⁻¹ ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => by positivity
  set v := volume.real (closedBall (0 : E) 1) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  refine ⟨I + v + 1, by positivity, fun s ρ x hs hρ => ?_⟩
  -- the bound of the integrand after a shift
  set a : E := ρ⁻¹ • x with ha
  have hxz : ∀ z : E, ‖x + ρ • z‖ = ρ * ‖z + a‖ := fun z => by
    have h : x + ρ • z = ρ • (z + a) := by
      rw [ha, smul_add, smul_inv_smul₀ hρ.ne', add_comm]
    rw [h, norm_smul, Real.norm_of_nonneg hρ.le]
  set g : E → ℝ := (closedBall (0 : E) 1).indicator fun y => ‖y‖⁻¹ ^ 2 with hg
  have hgi : Integrable g :=
    (integrable_indicator_iff measurableSet_closedBall).2 profileCut_integrable_sq
  have hg0 : ∀ y, 0 ≤ g y := fun y => indicator_nonneg (fun _ _ => by positivity) _
  have hle : ∀ z : E, z + a ≠ 0 → (s + ‖x + ρ • z‖)⁻¹ ^ 2 ≤ ρ⁻¹ ^ 2 * (g (z + a) + 1) := by
    intro z hz
    have hz0 : 0 < ‖z + a‖ := norm_pos_iff.2 hz
    have h1 : (s + ‖x + ρ • z‖)⁻¹ ^ 2 ≤ ρ⁻¹ ^ 2 * ‖z + a‖⁻¹ ^ 2 := by
      rw [← mul_pow, ← mul_inv, hxz]
      gcongr
      linarith
    refine h1.trans ?_
    gcongr
    by_cases h2 : z + a ∈ closedBall (0 : E) 1
    · rw [hg, indicator_of_mem h2]; linarith
    · rw [mem_closedBall_zero_iff, not_le] at h2
      have h3 : ‖z + a‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2.le
      have h4 : ‖z + a‖⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h3
      linarith [hg0 (z + a)]
  have hga : Integrable (fun z => g (z + a)) := hgi.comp_add_right a
  have hae : ∀ᵐ z ∂(volume.restrict profileCut_ball), z + a ≠ 0 := by
    refine ae_restrict_of_ae ?_
    have h0 : volume ({-a} : Set E) = 0 := measure_singleton _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz h
    exact hz (eq_neg_of_add_eq_zero_left h)
  have hc : IntegrableOn (fun _ : E => (1 : ℝ)) profileCut_ball :=
    continuous_const.continuousOn.integrableOn_compact profileCut_isCompact_ball
  calc ∫ z in profileCut_ball, (s + ‖x + ρ • z‖)⁻¹ ^ 2
      ≤ ∫ z in profileCut_ball, ρ⁻¹ ^ 2 * (g (z + a) + 1) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) ?_ ?_
        · exact (hga.integrableOn.add hc).const_mul _
        · filter_upwards [hae] with z hz using hle z hz
    _ = ρ⁻¹ ^ 2 * ((∫ z in profileCut_ball, g (z + a)) + v) := by
        rw [integral_const_mul, integral_add hga.integrableOn hc]
        simp [hv]
    _ ≤ ρ⁻¹ ^ 2 * (I + v) := by
        gcongr
        calc ∫ z in profileCut_ball, g (z + a) ≤ ∫ z, g (z + a) :=
              setIntegral_le_integral hga (Eventually.of_forall fun z => hg0 _)
          _ = ∫ z, g z := integral_add_right_eq_self g a
          _ = I := integral_indicator measurableSet_closedBall
    _ ≤ _ := by nlinarith [sq_nonneg ρ⁻¹]

/-- The same integral with the first power. -/
theorem profileCut_exists_J₁ : ∃ J : ℝ, 0 < J ∧ ∀ (s ρ : ℝ) (x : E), 0 < s → 0 < ρ →
    ∫ z in profileCut_ball, (s + ‖x + ρ • z‖)⁻¹ ≤ J * ρ⁻¹ := by
  obtain ⟨J, hJ, h⟩ := profileCut_exists_J
  set v := volume.real (closedBall (0 : E) 1) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  refine ⟨J + v, by positivity, fun s ρ x hs hρ => ?_⟩
  have hpos : ∀ z : E, 0 < s + ‖x + ρ • z‖ := fun z => by positivity
  have hc2 : IntegrableOn (fun z : E => (s + ‖x + ρ • z‖)⁻¹ ^ 2) profileCut_ball := by
    refine (Continuous.continuousOn ?_).integrableOn_compact profileCut_isCompact_ball
    exact (Continuous.inv₀ (by fun_prop) fun z => (hpos z).ne').pow 2
  have hc : IntegrableOn (fun _ : E => ρ⁻¹) profileCut_ball :=
    continuous_const.continuousOn.integrableOn_compact profileCut_isCompact_ball
  calc ∫ z in profileCut_ball, (s + ‖x + ρ • z‖)⁻¹
      ≤ ∫ z in profileCut_ball, (ρ * (s + ‖x + ρ • z‖)⁻¹ ^ 2 + ρ⁻¹) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_)
          ((hc2.const_mul ρ).add hc) (Eventually.of_forall fun z => ?_)
        · exact (inv_pos.2 (hpos z)).le
        · have h1 := (inv_pos.2 (hpos z)).le
          show (s + ‖x + ρ • z‖)⁻¹ ≤ ρ * (s + ‖x + ρ • z‖)⁻¹ ^ 2 + ρ⁻¹
          set b := (s + ‖x + ρ • z‖)⁻¹
          have h2 : 0 ≤ ρ⁻¹ * (ρ * b - 1) ^ 2 := by positivity
          have h3 : ρ⁻¹ * (ρ * b - 1) ^ 2 = ρ * b ^ 2 - 2 * b + ρ⁻¹ := by field_simp; ring
          linarith
    _ = ρ * (∫ z in profileCut_ball, (s + ‖x + ρ • z‖)⁻¹ ^ 2) + v * ρ⁻¹ := by
        rw [integral_add (hc2.const_mul ρ) hc, integral_const_mul]
        simp [hv]
    _ ≤ ρ * (J * ρ⁻¹ ^ 2) + v * ρ⁻¹ := by gcongr; exact h s ρ x hs hρ
    _ = _ := by field_simp

/-- The kernel `φ` and the function `η` with `∇η(z) = -φ(z) z`. -/
theorem profileCut_exists_kernel : ∃ φ η : E → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ η ∧
    (∀ z, 1 ≤ ‖z‖ → φ z = 0) ∧ (∀ z, 1 ≤ ‖z‖ → η z = 0) ∧
    ∫ z in profileCut_ball, φ z = 1 ∧ ∀ z v, fderiv ℝ η z v = - φ z * inner ℝ z v := by
  set w : ℝ → ℝ := fun r => Real.smoothTransition (1 - r) with hw
  have hws : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hanti : Antitone w := fun a b hab => Real.smoothTransition.monotone (by linarith)
  have hw' : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.1 hws).2
  have hd0 : ∀ r, deriv w r ≤ 0 := fun r => hanti.deriv_nonpos
  have hw1 : ∀ r, 1 ≤ r → w r = 0 := fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hd1 : ∀ r, 1 ≤ r → deriv w r = 0 := fun r hr => by
    refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [hw1 r hr]
    exact Real.smoothTransition.nonneg _
  set φ : E → ℝ := fun z => -2 * deriv w (‖z‖ ^ 2) with hφ
  set η : E → ℝ := fun z => w (‖z‖ ^ 2) with hη
  have hφs : ContDiff ℝ ∞ φ := contDiff_const.mul (hw'.comp (contDiff_norm_sq ℝ))
  have hηs : ContDiff ℝ ∞ η := hws.comp (contDiff_norm_sq ℝ)
  have h1 : ∀ z : E, 1 ≤ ‖z‖ → 1 ≤ ‖z‖ ^ 2 := fun z hz => one_le_pow₀ hz
  have hφ0 : ∀ z, 1 ≤ ‖z‖ → φ z = 0 := fun z hz => by simp [hφ, hd1 _ (h1 z hz)]
  have hφn : ∀ z, 0 ≤ φ z := fun z => by simp only [hφ]; linarith [hd0 (‖z‖ ^ 2)]
  have hηd : ∀ z v, fderiv ℝ η z v = - φ z * inner ℝ z v := fun z v => by
    have h2 : HasFDerivAt (fun y : E => ‖y‖ ^ 2) (2 • innerSL ℝ z) z :=
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have h3 := ((hws.differentiable (by simp) (‖z‖ ^ 2)).hasDerivAt).comp_hasFDerivAt z h2
    have h4 : fderiv ℝ η z = _ := h3.fderiv
    rw [h4]
    simp [hφ]
    ring
  -- the integral is positive
  have hset : ∫ z in profileCut_ball, φ z = ∫ z, φ z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact hφ0 z hz.le
  have hpos : 0 < ∫ z, φ z := by
    obtain ⟨r, hr, hr'⟩ := exists_deriv_eq_slope w zero_lt_one hws.continuous.continuousOn
      (hws.differentiable (by simp)).differentiableOn
    have hr2 : deriv w r = -1 := by
      rw [hr', hw1 1 le_rfl]
      simp [hw]
    refine hφs.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.intro profileCut_isCompact_ball fun z hz => ?_) hφn
      (x := √r • ee 0) ?_
    · rw [mem_closedBall_zero_iff, not_le] at hz
      exact hφ0 z hz.le
    · have h5 : ‖√r • ee 0‖ ^ 2 = r := by
        rw [norm_smul, cutoff_norm_ee, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hr.1.le]
      simp only [hφ, h5, hr2]
      norm_num
  set c := ∫ z, φ z with hc
  refine ⟨fun z => c⁻¹ * φ z, fun z => c⁻¹ * η z, contDiff_const.mul hφs, contDiff_const.mul hηs,
    fun z hz => by simp [hφ0 z hz], fun z hz => by simp [hη, hw1 _ (h1 z hz)], ?_, fun z v => ?_⟩
  · rw [integral_const_mul, hset, inv_mul_cancel₀ hpos.ne']
  · rw [fderiv_const_mul (hηs.differentiable (by simp) z)]
    show c⁻¹ * fderiv ℝ η z v = _
    rw [hηd]
    ring

end ClosedNS.Flat
