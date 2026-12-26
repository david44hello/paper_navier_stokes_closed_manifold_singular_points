-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Interior.Calculus
public import ClosedNS.Interior.Norm

/-!
# Pairs of cutoff functions and weighted square integrals

A pair of cutoff functions, the first equal to one near the support of the second, and the square
integrals of a field and of its two-form with these weights.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- A smooth function with values in `[0,1]` and support in `V`. -/
structure interior_Cut (V : Set M) (χ : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ
  supp : tsupport χ ⊆ V
  range : ∀ x, χ x ∈ Icc (0 : ℝ) 1

/-- Two such functions, the first equal to one near the support of the second. -/
structure interior_Pair (V : Set M) (η χ : M → ℝ) : Prop where
  outer : interior_Cut V η
  inner : interior_Cut V χ
  one : ∀ x ∈ tsupport χ, ∀ᶠ z in 𝓝 x, η z = 1

variable {V : Set M} {η χ : M → ℝ}

theorem interior_Pair.one_at (h : interior_Pair V η χ) {x : M} (hx : x ∈ tsupport χ) : η x = 1 :=
  (h.one x hx).self_of_nhds

theorem interior_Pair.supp_le (h : interior_Pair V η χ) : tsupport χ ⊆ tsupport η := fun x hx =>
  subset_tsupport η (by rw [Function.mem_support, h.one_at hx]; exact one_ne_zero)

theorem interior_Pair.sq_le (h : interior_Pair V η χ) (x : M) : χ x ^ 2 ≤ η x ^ 2 := by
  by_cases hx : x ∈ tsupport χ
  · rw [h.one_at hx]
    exact pow_le_pow_left₀ (h.inner.range x).1 (h.inner.range x).2 2
  · rw [image_eq_zero_of_notMem_tsupport hx]
    exact pow_le_pow_left₀ le_rfl (h.outer.range x).1 2

theorem interior_Pair.mul_eq (h : interior_Pair V η χ) (X : VF M) :
    (fun x => η x • χ x • X x) = fun x => χ x • X x := by
  funext x
  by_cases hx : x ∈ tsupport χ
  · rw [h.one_at hx, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, smul_zero]

theorem interior_grad_off {x : M} (hx : x ∉ tsupport χ) : grad χ x = 0 := by
  have h1 : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [pressure_grad_congr h1, regular_grad_zero]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

theorem interior_Pair.grad_le (h : interior_Pair V η χ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, ‖grad χ x‖ ^ 2 ≤ K * η x ^ 2 := by
  have h1 := levelChart_normSq_continuous (grad_smooth h.inner.smooth)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  refine ⟨|K| + 1, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ tsupport χ
  · rw [h.one_at hx, one_pow, mul_one]
    have h2 := hK x (mem_univ x)
    rw [Real.norm_eq_abs] at h2
    linarith [le_abs_self (‖grad χ x‖ ^ 2), le_abs_self K]
  · rw [interior_grad_off hx, norm_zero, zero_pow two_ne_zero]
    positivity

/-- The square integral of a field with a weight. -/
def interior_L (χ : M → ℝ) (X : VF M) : ℝ := ∫ x, χ x ^ 2 * ‖X x‖ ^ 2 ∂(vol M)

/-- The square integral of the two-form of a field with a weight. -/
def interior_R (χ : M → ℝ) (X : VF M) : ℝ :=
  ∫ x, χ x ^ 2 * twoInner (rot X x) (rot X x) ∂(vol M)

theorem interior_L_nonneg (χ : M → ℝ) (X : VF M) : 0 ≤ interior_L χ X :=
  integral_nonneg fun x => by positivity

theorem interior_R_nonneg (χ : M → ℝ) (X : VF M) : 0 ≤ interior_R χ X :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (regular_two_nonneg _)

theorem interior_smul_smooth (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) {X : VF M} (hX : IsSmooth X) :
    IsSmooth fun x => χ x • X x := ContMDiff.smul_section hχ hX

theorem interior_L_cont (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) {X : VF M} (hX : IsSmooth X) :
    Continuous fun x => χ x ^ 2 * ‖X x‖ ^ 2 :=
  (hχ.continuous.pow 2).mul (levelChart_normSq_continuous hX)

theorem interior_R_cont (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) {X : VF M} (hX : IsSmooth X) :
    Continuous fun x => χ x ^ 2 * twoInner (rot X x) (rot X x) :=
  (hχ.continuous.pow 2).mul (levelChart_twoInner_continuous hX hX)

theorem interior_L_eq (χ : M → ℝ) (X : VF M) :
    l2In (fun x => χ x • X x) (fun x => χ x • X x) = interior_L χ X := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem interior_L_add (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) {X Y : VF M} (hX : IsSmooth X)
    (hY : IsSmooth Y) : interior_L χ (X + Y) ≤ 2 * interior_L χ X + 2 * interior_L χ Y := by
  have hXY : IsSmooth (X + Y) := ContMDiff.add_section hX hY
  rw [interior_L, interior_L, interior_L, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((volume_integrable (interior_L_cont hχ hX)).const_mul 2)
      ((volume_integrable (interior_L_cont hχ hY)).const_mul 2)]
  refine integral_mono (volume_integrable (interior_L_cont hχ hXY))
    (((volume_integrable (interior_L_cont hχ hX)).const_mul 2).add
      ((volume_integrable (interior_L_cont hχ hY)).const_mul 2)) fun x => ?_
  have h1 := mul_le_mul_of_nonneg_left (interior_norm_add_sq (X x) (Y x)) (sq_nonneg (χ x))
  simp only [Pi.add_apply]
  linarith

theorem interior_Pair.L_le (h : interior_Pair V η χ) {X : VF M} (hX : IsSmooth X) :
    interior_L χ X ≤ interior_L η X :=
  integral_mono (volume_integrable (interior_L_cont h.inner.smooth hX))
    (volume_integrable (interior_L_cont h.outer.smooth hX)) fun x =>
      mul_le_mul_of_nonneg_right (h.sq_le x) (sq_nonneg _)

theorem interior_Pair.R_le (h : interior_Pair V η χ) {X : VF M} (hX : IsSmooth X) :
    interior_R χ X ≤ interior_R η X :=
  integral_mono (volume_integrable (interior_R_cont h.inner.smooth hX))
    (volume_integrable (interior_R_cont h.outer.smooth hX)) fun x =>
      mul_le_mul_of_nonneg_right (h.sq_le x) (regular_two_nonneg _)

/-- The energy of a solenoidal field times a cutoff function. -/
theorem interior_Pair.energy_le (h : interior_Pair V η χ) : ∃ C : ℝ, 0 < C ∧ ∀ X : Sol M,
    fullEnergy (fun x => χ x • X.1 x) ≤ C * (interior_R χ X.1 + interior_L η X.1) := by
  obtain ⟨K, hK, hg⟩ := h.grad_le
  refine ⟨5 * K + 2, by positivity, fun X => ?_⟩
  have hX := X.2.1
  have hs := interior_smul_smooth h.inner.smooth hX
  have i1 := volume_integrable (interior_R_cont h.inner.smooth hX)
  have i2 := volume_integrable (interior_L_cont h.outer.smooth hX)
  have hc : Continuous fun x => twoInner (rot (fun x => χ x • X.1 x) x)
      (rot (fun x => χ x • X.1 x) x) + divg (fun x => χ x • X.1 x) x ^ 2
        + ‖χ x • X.1 x‖ ^ 2 :=
    ((levelChart_twoInner_continuous hs hs).add ((divg_smooth hs).continuous.pow 2)).add
      (levelChart_normSq_continuous hs)
  rw [interior_R, interior_L, ← integral_add i1 i2, ← integral_const_mul]
  refine integral_mono (volume_integrable hc) ((i1.add i2).const_mul _) fun x => ?_
  have h1 : twoInner (rot (fun x => χ x • X.1 x) x) (rot (fun x => χ x • X.1 x) x)
      ≤ 2 * (χ x ^ 2 * twoInner (rot X.1 x) (rot X.1 x))
        + 2 * (2 * ‖grad χ x‖ ^ 2 * ‖X.1 x‖ ^ 2) := by
    rw [interior_rot_smul h.inner.smooth hX x]
    refine (interior_two_add _ _).trans ?_
    rw [interior_two_smul_self]
    linarith [interior_wedge_sq χ X.1 x]
  have h2 : divg (fun x => χ x • X.1 x) x ^ 2 ≤ ‖grad χ x‖ ^ 2 * ‖X.1 x‖ ^ 2 := by
    rw [volume_divg_smul (volume_diffAt_of_smooth hX x)
      ((h.inner.smooth x).mdifferentiableAt (by simp)), X.2.2 x, mul_zero, zero_add, ← inner_grad,
      ← mul_pow]
    exact sq_le_sq' (abs_le.1 (abs_real_inner_le_norm _ _)).1
      (abs_le.1 (abs_real_inner_le_norm _ _)).2
  have h3 : ‖χ x • X.1 x‖ ^ 2 ≤ η x ^ 2 * ‖X.1 x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (h.sq_le x) (sq_nonneg _)
  have h4 : ‖grad χ x‖ ^ 2 * ‖X.1 x‖ ^ 2 ≤ K * η x ^ 2 * ‖X.1 x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hg x) (sq_nonneg _)
  have h5 : 0 ≤ χ x ^ 2 * twoInner (rot X.1 x) (rot X.1 x) :=
    mul_nonneg (sq_nonneg _) (regular_two_nonneg _)
  have h6 : 0 ≤ η x ^ 2 * ‖X.1 x‖ ^ 2 := by positivity
  simp only
  nlinarith [mul_nonneg hK.le h5, mul_nonneg hK.le h6]

/-- The two-form of a field and that of its product with a cutoff function. -/
theorem interior_Pair.rot_le (h : interior_Pair V η χ) : ∃ C : ℝ, 0 < C ∧ ∀ X : VF M,
    IsSmooth X → interior_R χ X ≤ C * ((∫ x, twoInner (rot (fun x => χ x • X x) x)
      (rot (fun x => χ x • X x) x) ∂(vol M)) + interior_L η X) := by
  obtain ⟨K, hK, hg⟩ := h.grad_le
  refine ⟨4 * K + 2, by positivity, fun X hX => ?_⟩
  have hs := interior_smul_smooth h.inner.smooth hX
  have i1 := volume_integrable (levelChart_twoInner_continuous hs hs)
  have i2 := volume_integrable (interior_L_cont h.outer.smooth hX)
  rw [interior_R, interior_L, ← integral_add i1 i2, ← integral_const_mul]
  refine integral_mono (volume_integrable (interior_R_cont h.inner.smooth hX))
    ((i1.add i2).const_mul _) fun x => ?_
  have h1 : χ x ^ 2 * twoInner (rot X x) (rot X x)
      ≤ 2 * twoInner (rot (fun x => χ x • X x) x) (rot (fun x => χ x • X x) x)
        + 2 * (2 * ‖grad χ x‖ ^ 2 * ‖X x‖ ^ 2) := by
    have e1 : χ x • rot X x = rot (fun x => χ x • X x) x + (-1 : ℝ) • interior_wedge χ X x := by
      rw [interior_rot_smul h.inner.smooth hX x]
      module
    rw [← interior_two_smul_self, e1]
    refine (interior_two_add _ _).trans ?_
    rw [interior_two_smul_self (-1)]
    linarith [interior_wedge_sq χ X x]
  have h4 : ‖grad χ x‖ ^ 2 * ‖X x‖ ^ 2 ≤ K * η x ^ 2 * ‖X x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hg x) (sq_nonneg _)
  have h5 : 0 ≤ twoInner (rot (fun x => χ x • X x) x) (rot (fun x => χ x • X x) x) :=
    regular_two_nonneg _
  have h6 : 0 ≤ η x ^ 2 * ‖X x‖ ^ 2 := by positivity
  simp only
  nlinarith [mul_nonneg hK.le h5, mul_nonneg hK.le h6]

end ClosedNS
