-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Form

/-!
# Integrals of the decay bounds

The square integral of `(s + |y|)⁻²`, and the pairing of a residual with such a bound and a square
integrable field.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Module
open scoped ContDiff ENNReal NNReal InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

theorem defect_int_four : ∃ I : ℝ, 0 < I ∧ ∀ s : ℝ, 0 < s →
    Integrable (fun y : E => (s + ‖y‖)⁻¹ ^ 4) ∧ ∫ y : E, (s + ‖y‖)⁻¹ ^ 4 ≤ I * s⁻¹ := by
  set f : E → ℝ := fun y => (1 + ‖y‖)⁻¹ ^ 4 with hf
  have hfi : Integrable f := by
    have h := integrable_one_add_norm (E := E) (μ := volume) (r := 4)
      (by rw [finrank_euclideanSpace_fin]; norm_num)
    refine h.congr (Eventually.of_forall fun y => ?_)
    have : 0 < 1 + ‖y‖ := by positivity
    simp only [hf]
    rw [Real.rpow_neg this.le, inv_pow]
    norm_cast
  have h0 : 0 ≤ ∫ y, f y := integral_nonneg fun y => by positivity
  refine ⟨(∫ y, f y) + 1, by linarith, fun s hs => ?_⟩
  have he : ∀ y : E, (s + ‖y‖)⁻¹ ^ 4 = s⁻¹ ^ 4 * f (s⁻¹ • y) := fun y => by
    simp only [hf]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_pow, ← mul_inv]
    congr 2
    field_simp
  simp only [he]
  refine ⟨(hfi.comp_smul (inv_ne_zero hs.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hs.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  rw [show s⁻¹ ^ 4 * s ^ 3 = s⁻¹ by field_simp, mul_comm]
  gcongr
  linarith

/-- The inequality of Cauchy and Schwarz on a set. -/
theorem defect_cs {S : Set E} {f g : E → ℝ} (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y)
    (hfm : AEStronglyMeasurable f (volume.restrict S))
    (hgm : AEStronglyMeasurable g (volume.restrict S))
    (hf2 : IntegrableOn (fun y => f y ^ 2) S) (hg2 : IntegrableOn (fun y => g y ^ 2) S) :
    IntegrableOn (fun y => f y * g y) S ∧
      ∫ y in S, f y * g y ≤ √(∫ y in S, f y ^ 2) * √(∫ y in S, g y ^ 2) := by
  have h1 : MemLp f 2 (volume.restrict S) := (memLp_two_iff_integrable_sq hfm).2 hf2
  have h2 : MemLp g 2 (volume.restrict S) := (memLp_two_iff_integrable_sq hgm).2 hg2
  refine ⟨h1.integrable_mul h2, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict S) (p := 2) (q := 2)
    ⟨by norm_num, by norm_num, by norm_num⟩ (Eventually.of_forall hf) (Eventually.of_forall hg)
    (by simpa using h1) (by simpa using h2)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h

/-- The pairing of a residual, bounded by a constant plus a multiple of `(s + |y|)⁻²`, with a
field. -/
theorem defect_pair : ∃ C : ℝ, 0 < C ∧ ∀ (R ρ s B₁ B₂ : ℝ) (F ph : E → E), 0 < R → R < ρ → 0 < s →
    0 ≤ B₁ → 0 ≤ B₂ → ContinuousOn ph (ball 0 ρ) →
    (∀ y ∈ ball (0 : E) R, ‖F y‖ ≤ B₁ + B₂ * (s + ‖y‖)⁻¹ ^ 2) → (∀ y ∉ ball (0 : E) R, F y = 0) →
    |∫ y in ball (0 : E) ρ, ⟪F y, ph y⟫_ℝ|
      ≤ C * (B₁ * √(R ^ 3) + B₂ * √(s⁻¹)) * √(∫ y in ball (0 : E) R, ‖ph y‖ ^ 2) := by
  obtain ⟨I, hI, hI4⟩ := defect_int_four
  set v : ℝ := (volume (ball (0 : E) 1)).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  refine ⟨√v + √I + 1, by positivity, fun R ρ s B₁ B₂ F ph hR hRρ hs hB₁ hB₂ hph hF hF0 => ?_⟩
  set P := √(∫ y in ball (0 : E) R, ‖ph y‖ ^ 2) with hP
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hsub : closedBall (0 : E) R ⊆ ball 0 ρ := closedBall_subset_ball hRρ
  have hcph : ContinuousOn (fun y => ‖ph y‖) (closedBall 0 R) := (hph.mono hsub).norm
  have hpm : AEStronglyMeasurable (fun y => ‖ph y‖) (volume.restrict (ball (0 : E) R)) :=
    (hcph.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hp2 : IntegrableOn (fun y => ‖ph y‖ ^ 2) (ball (0 : E) R) :=
    ((hcph.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hwc : Continuous fun y : E => (s + ‖y‖)⁻¹ ^ 2 := by
    refine Continuous.pow (Continuous.inv₀ (by fun_prop) fun y => ?_) 2
    positivity
  have hw2 : ∀ y : E, ((s + ‖y‖)⁻¹ ^ 2) ^ 2 = (s + ‖y‖)⁻¹ ^ 4 := fun y => by ring
  obtain ⟨a1, a2⟩ := defect_cs (S := ball (0 : E) R) (f := fun _ => 1) (g := fun y => ‖ph y‖)
    (fun _ => zero_le_one) (fun _ => norm_nonneg _) aestronglyMeasurable_const hpm
    (integrableOn_const measure_ball_lt_top.ne (by simp)) hp2
  obtain ⟨b1, b2⟩ := defect_cs (S := ball (0 : E) R) (f := fun y => (s + ‖y‖)⁻¹ ^ 2)
    (g := fun y => ‖ph y‖) (fun _ => by positivity) (fun _ => norm_nonneg _)
    hwc.aestronglyMeasurable hpm (by simp only [hw2]; exact (hI4 s hs).1.integrableOn) hp2
  have e1 : √(∫ _ in ball (0 : E) R, (1 : ℝ) ^ 2) = √v * √(R ^ 3) := by
    rw [← Real.sqrt_mul hv0]
    congr 1
    rw [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.addHaar_ball _ _ hR.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
  have e2 : √(∫ y in ball (0 : E) R, ((s + ‖y‖)⁻¹ ^ 2) ^ 2) ≤ √I * √(s⁻¹) := by
    rw [← Real.sqrt_mul hI.le]
    refine Real.sqrt_le_sqrt ?_
    simp only [hw2]
    exact (setIntegral_le_integral (hI4 s hs).1 (Eventually.of_forall fun y => by
      change (0 : ℝ) ≤ (s + ‖y‖)⁻¹ ^ 4; positivity)).trans (hI4 s hs).2
  rw [e1] at a2
  have h1 : ∫ y in ball (0 : E) ρ, ⟪F y, ph y⟫_ℝ = ∫ y in ball (0 : E) R, ⟪F y, ph y⟫_ℝ := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
      (ball_subset_ball hRρ.le) fun y hy => ?_)
    rw [hF0 y hy.2, inner_zero_left]
  rw [h1, ← Real.norm_eq_abs]
  have hgi : IntegrableOn (fun y => B₁ * (1 * ‖ph y‖) + B₂ * ((s + ‖y‖)⁻¹ ^ 2 * ‖ph y‖))
      (ball (0 : E) R) := (a1.const_mul B₁).add (b1.const_mul B₂)
  refine (norm_integral_le_of_norm_le hgi ?_).trans ?_
  · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ (B₁ + B₂ * (s + ‖y‖)⁻¹ ^ 2) * ‖ph y‖ := by gcongr; exact hF y hy
      _ = _ := by ring
  · rw [integral_add (a1.const_mul B₁) (b1.const_mul B₂), integral_const_mul B₁, integral_const_mul B₂]
    have c1 : B₁ * ∫ y in ball (0 : E) R, 1 * ‖ph y‖ ≤ B₁ * (√v * √(R ^ 3) * P) := by gcongr
    have c2 : B₂ * ∫ y in ball (0 : E) R, (s + ‖y‖)⁻¹ ^ 2 * ‖ph y‖
        ≤ B₂ * (√I * √(s⁻¹) * P) := by
      gcongr
      exact b2.trans (by gcongr)
    have d1 : 0 ≤ B₁ * √(R ^ 3) * P := by positivity
    have d2 : 0 ≤ B₂ * √(s⁻¹) * P := by positivity
    have d3 : 0 ≤ √v := Real.sqrt_nonneg _
    have d4 : 0 ≤ √I := Real.sqrt_nonneg _
    have f1 : √v * (B₁ * √(R ^ 3) * P) ≤ (√v + √I + 1) * (B₁ * √(R ^ 3) * P) :=
      mul_le_mul_of_nonneg_right (by linarith) d1
    have f2 : √I * (B₂ * √(s⁻¹) * P) ≤ (√v + √I + 1) * (B₂ * √(s⁻¹) * P) :=
      mul_le_mul_of_nonneg_right (by linarith) d2
    refine (add_le_add c1 c2).trans ?_
    calc _ = √v * (B₁ * √(R ^ 3) * P) + √I * (B₂ * √(s⁻¹) * P) := by ring
      _ ≤ _ := add_le_add f1 f2
      _ = _ := by ring

end ClosedNS
