-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Model.Geo

/-!
# The bound of the quadratic source

Hölder's inequality with the exponents `2`, `6`, `3`, together with the Sobolev inequality and the
interpolation inequality for the norm of `L³`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

section Trilinear

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The trilinear form of the source. -/
def model_tri (u w φ : VF M) : ℝ := - ∫ x, ⟪rot w x (u x), φ x⟫_ℝ ∂(vol M)

variable {u v w φ : VF M}

theorem model_tri_cont (hu : IsSmooth u) (hw : IsSmooth w) (hφ : IsSmooth φ) :
    Continuous fun x => ⟪rot w x (u x), φ x⟫_ℝ :=
  model_inner_cont (rot_smooth hw u hu) hφ

theorem model_tri_add₁ (hu : IsSmooth u) (hv : IsSmooth v) (hw : IsSmooth w) (hφ : IsSmooth φ) :
    model_tri (u + v) w φ = model_tri u w φ + model_tri v w φ := by
  simp only [model_tri]
  rw [← neg_add, ← integral_add (model_int (model_tri_cont hu hw hφ))
    (model_int (model_tri_cont hv hw hφ))]
  simp only [Pi.add_apply, map_add, inner_add_left]

theorem model_tri_smul₁ (r : ℝ) (u w φ : VF M) :
    model_tri (r • u) w φ = r * model_tri u w φ := by
  simp only [model_tri]
  rw [mul_neg, ← integral_const_mul]
  simp only [Pi.smul_apply, map_smul, real_inner_smul_left]

theorem model_tri_add₂ (hu : IsSmooth u) (hv : IsSmooth v) (hw : IsSmooth w) (hφ : IsSmooth φ) :
    model_tri u (v + w) φ = model_tri u v φ + model_tri u w φ := by
  simp only [model_tri]
  rw [← neg_add, ← integral_add (model_int (model_tri_cont hu hv hφ))
    (model_int (model_tri_cont hu hw hφ))]
  simp only [model_rot_add hv hw, add_apply, inner_add_left]

theorem model_tri_smul₂ (r : ℝ) (u : VF M) (hw : IsSmooth w) (φ : VF M) :
    model_tri u (r • w) φ = r * model_tri u w φ := by
  simp only [model_tri]
  rw [mul_neg, ← integral_const_mul]
  simp only [model_rot_smul r hw, smul_apply, real_inner_smul_left]

theorem model_tri_add₃ (hu : IsSmooth u) (hv : IsSmooth v) (hw : IsSmooth w) (hφ : IsSmooth φ) :
    model_tri u w (v + φ) = model_tri u w v + model_tri u w φ := by
  simp only [model_tri]
  rw [← neg_add, ← integral_add (model_int (model_tri_cont hu hw hv))
    (model_int (model_tri_cont hu hw hφ))]
  simp only [Pi.add_apply, inner_add_right]

theorem model_tri_smul₃ (r : ℝ) (u w φ : VF M) :
    model_tri u w (r • φ) = r * model_tri u w φ := by
  simp only [model_tri]
  rw [mul_neg, ← integral_const_mul]
  simp only [Pi.smul_apply, real_inner_smul_right]

/-- Hölder's inequality with the exponents `2`, `6` and `3`. -/
theorem model_holder {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g h : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) :
    ∫⁻ a, f a * (g a * h a) ∂μ ≤ (∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
      * ((∫⁻ a, g a ^ (6 : ℝ) ∂μ) ^ (1 / (6 : ℝ)) * (∫⁻ a, h a ^ (3 : ℝ) ∂μ) ^ (1 / (3 : ℝ))) := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) hf (hg.mul hh)
  have h2 := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr (p := 2) (q := 6) (r := 3)
    ⟨by norm_num, by norm_num, by norm_num⟩ μ hg hh
  exact h1.trans (by gcongr)

theorem model_rot_L2 (hw : IsSmooth w) :
    (∫⁻ x, ENNReal.ofReal (√2 * √(twoInner (rot w x) (rot w x))) ^ (2 : ℝ) ∂(vol M))
      ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal (√2 * √(h1In w w)) := by
  have h1 : ∀ x, ENNReal.ofReal (√2 * √(twoInner (rot w x) (rot w x))) ^ (2 : ℝ)
      = ENNReal.ofReal (2 * twoInner (rot w x) (rot w x)) := fun x => by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 1
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (model_two_nonneg _)]
  have h2 := (model_int (model_two_cont hw hw)).const_mul 2
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal h2
    (.of_forall fun x => mul_nonneg (by norm_num) (model_two_nonneg _)), integral_const_mul,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) (model_two_int_nonneg w))
      (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr
  rw [h1In]
  linarith [model_l2_nonneg w]

/-- The bound of the source, tested with a smooth solenoidal field. -/
theorem model_tri_bound : ∃ C : ℝ, 0 < C ∧ ∀ u w φ : Sol M, |model_tri u.1 w.1 φ.1|
    ≤ C * √(h1In u.1 u.1) * √(h1In w.1 w.1) * √(√(l2In φ.1 φ.1) * √(h1In φ.1 φ.1)) := by
  obtain ⟨C₆, hC₆, h6⟩ := sobolev_six (M := M)
  obtain ⟨C₃, hC₃, h3⟩ := lq_three (M := M)
  refine ⟨√2 * C₆ * C₃, by positivity, fun u w φ => ?_⟩
  obtain ⟨hu, hud⟩ := u.2
  obtain ⟨hw, hwd⟩ := w.2
  obtain ⟨hφ, hφd⟩ := φ.2
  have h6u := h6 _ hu
  have h3φ := h3 _ hφ
  rw [model_full hu hud] at h6u
  rw [model_full hφ hφd, model_l2Sq hφ] at h3φ
  have hm : ∀ {v : VF M}, IsSmooth v → AEMeasurable (fun x => ‖v x‖ₑ) (vol M) := fun hv => by
    have h1 := (ENNReal.continuous_ofReal.comp (model_norm_cont hv)).aemeasurable (μ := vol M)
    refine h1.congr (.of_forall fun x => ?_)
    exact ofReal_norm _
  have hmr : AEMeasurable (fun x => ENNReal.ofReal (√2 * √(twoInner (rot w.1 x) (rot w.1 x))))
      (vol M) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (model_two_cont hw hw).sqrt)).aemeasurable
  have h1 : ENNReal.ofReal |model_tri u.1 w.1 φ.1| ≤ ENNReal.ofReal (√2 * √(h1In w.1 w.1))
      * (ENNReal.ofReal (C₆ * √(h1In u.1 u.1))
        * ENNReal.ofReal (C₃ * √(√(l2In φ.1 φ.1) * √(h1In φ.1 φ.1)))) := by
    calc ENNReal.ofReal |model_tri u.1 w.1 φ.1|
        = ‖∫ x, ⟪rot w.1 x (u.1 x), φ.1 x⟫_ℝ ∂(vol M)‖ₑ := by
          rw [model_tri, abs_neg, ← Real.norm_eq_abs, ofReal_norm]
      _ ≤ ∫⁻ x, ‖⟪rot w.1 x (u.1 x), φ.1 x⟫_ℝ‖ₑ ∂(vol M) := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, ENNReal.ofReal (√2 * √(twoInner (rot w.1 x) (rot w.1 x)))
            * (‖u.1 x‖ₑ * ‖φ.1 x‖ₑ) ∂(vol M) := by
          refine lintegral_mono fun x => ?_
          rw [← ofReal_norm, ← ofReal_norm (u.1 x), ← ofReal_norm (φ.1 x),
            ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_assoc]
          exact (norm_inner_le_norm _ _).trans (by gcongr; exact model_two_bound _ _)
      _ ≤ _ := (model_holder (vol M) hmr (hm hu) (hm hφ)).trans
          (mul_le_mul' (model_rot_L2 hw) (mul_le_mul' h6u h3φ))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- A term of order zero is bounded in `L²`. -/
theorem model_zero_bound {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hc : SmoothEndo c) : ∃ C : ℝ, 0 < C ∧ ∀ u φ : Sol M,
      |∫ x, ⟪c x (u.1 x), φ.1 x⟫_ℝ ∂(vol M)| ≤ C * √(l2In u.1 u.1) * √(l2In φ.1 φ.1) := by
  obtain ⟨C, hC, hcb⟩ := model_endo_bound hc
  refine ⟨C, hC, fun u φ => ?_⟩
  have hu := u.2.1
  have hφ := φ.2.1
  have hsq : ∀ {v : VF M}, IsSmooth v →
      (∫⁻ x, ENNReal.ofReal ‖v x‖ ^ (2 : ℝ) ∂(vol M)) ^ (1 / (2 : ℝ))
        = ENNReal.ofReal (√(l2In v v)) := fun {v} hv => by
    have h1 : ∀ x, ENNReal.ofReal ‖v x‖ ^ (2 : ℝ) = ENNReal.ofReal ⟪v x, v x⟫_ℝ := fun x => by
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
        real_inner_self_eq_norm_sq]
    simp only [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal (model_int (model_inner_cont hv hv))
      (.of_forall fun x => real_inner_self_nonneg), ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun x => real_inner_self_nonneg) (by norm_num), ← Real.sqrt_eq_rpow]
    rfl
  have hm : ∀ {v : VF M}, IsSmooth v → AEMeasurable (fun x => ENNReal.ofReal ‖v x‖) (vol M) :=
    fun hv => (ENNReal.continuous_ofReal.comp (model_norm_cont hv)).aemeasurable
  have h1 : ENNReal.ofReal |∫ x, ⟪c x (u.1 x), φ.1 x⟫_ℝ ∂(vol M)|
      ≤ ENNReal.ofReal C * (ENNReal.ofReal (√(l2In u.1 u.1)) * ENNReal.ofReal (√(l2In φ.1 φ.1))) := by
    calc ENNReal.ofReal |∫ x, ⟪c x (u.1 x), φ.1 x⟫_ℝ ∂(vol M)|
        = ‖∫ x, ⟪c x (u.1 x), φ.1 x⟫_ℝ ∂(vol M)‖ₑ := by rw [← Real.norm_eq_abs, ofReal_norm]
      _ ≤ ∫⁻ x, ‖⟪c x (u.1 x), φ.1 x⟫_ℝ‖ₑ ∂(vol M) := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, ENNReal.ofReal C * (ENNReal.ofReal ‖u.1 x‖ * ENNReal.ofReal ‖φ.1 x‖)
            ∂(vol M) := by
          refine lintegral_mono fun x => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hC.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_assoc]
          exact (norm_inner_le_norm _ _).trans (by gcongr; exact hcb _ _)
      _ = ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ‖u.1 x‖ * ENNReal.ofReal ‖φ.1 x‖ ∂(vol M) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          refine mul_le_mul' le_rfl ?_
          rw [← hsq hu, ← hsq hφ]
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq (vol M) (p := 2) (q := 2)
            (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) (hm hu) (hm hφ)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine h1.trans (le_of_eq ?_)
  ring

end Trilinear

end ClosedNS
