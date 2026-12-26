-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Regular

/-!
# Product rules and the pairing of two-forms

The rules for the two-form and the codifferential of a product with a function, and elementary
inequalities for the pointwise pairing `twoInner`.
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

/-! ### Inequalities in an inner product space -/

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem interior_absorb (a r s : V) :
    - ⟪a - s, a + r⟫_ℝ ≤ - (1 / 2) * ‖a‖ ^ 2 + 2 * ‖r‖ ^ 2 + 2 * ‖s‖ ^ 2 := by
  have h1 : ⟪a - s, a + r⟫_ℝ = ‖a‖ ^ 2 + ⟪a, r⟫_ℝ - ⟪s, a⟫_ℝ - ⟪s, r⟫_ℝ := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have h2 := abs_le.1 (abs_real_inner_le_norm a r)
  have h3 := abs_le.1 (abs_real_inner_le_norm s a)
  have h4 := abs_le.1 (abs_real_inner_le_norm s r)
  rw [h1]
  nlinarith [sq_nonneg (‖a‖ - 2 * ‖r‖), sq_nonneg (‖a‖ - 2 * ‖s‖), sq_nonneg (‖r‖ - ‖s‖),
    norm_nonneg a, norm_nonneg r, norm_nonneg s, sq_nonneg ‖r‖, sq_nonneg ‖s‖]

theorem interior_norm_add_sq (a b : V) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem interior_norm_three_sq (a b d : V) :
    ‖a + b - d‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le (a + b) d).trans (add_le_add (norm_add_le a b) le_rfl)) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖b‖ - ‖d‖)]

end Inner

/-! ### The pairing of two-forms -/

theorem interior_two_eq {x : M} (A : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) :
    twoInner A A = (1 / 2) * ∑ i, ‖A (frame x i)‖ ^ 2 := by
  simp only [twoInner, real_inner_self_eq_norm_sq]

theorem interior_two_absorb {x : M}
    (a r s : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) :
    - twoInner (a - s) (a + r)
      ≤ - (1 / 2) * twoInner a a + 2 * twoInner r r + 2 * twoInner s s := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    interior_absorb (a (frame x i)) (r (frame x i)) (s (frame x i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] at h1
  rw [interior_two_eq a, interior_two_eq r, interior_two_eq s]
  simp only [twoInner, _root_.sub_apply, _root_.add_apply]
  linarith

theorem interior_two_add {x : M} (a b : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) :
    twoInner (a + b) (a + b) ≤ 2 * twoInner a a + 2 * twoInner b b := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    interior_norm_add_sq (a (frame x i)) (b (frame x i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  simp only [interior_two_eq, _root_.add_apply]
  linarith

theorem interior_two_three {x : M} (a b d : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) :
    twoInner (a + b - d) (a + b - d) ≤ 3 * (twoInner a a + twoInner b b + twoInner d d) := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    interior_norm_three_sq (a (frame x i)) (b (frame x i)) (d (frame x i))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h1
  simp only [interior_two_eq, _root_.add_apply, _root_.sub_apply]
  linarith

theorem interior_two_smul {x : M} (r : ℝ)
    (a b : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) :
    twoInner (r • a) b = r * twoInner a b := by
  simp only [twoInner, _root_.smul_apply, real_inner_smul_left, ← Finset.mul_sum]
  ring

theorem interior_two_comm {x : M} (a b : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) :
    twoInner a b = twoInner b a := by
  simp only [twoInner, real_inner_comm]

theorem interior_two_smul_self {x : M} (r : ℝ)
    (a : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) :
    twoInner (r • a) (r • a) = r ^ 2 * twoInner a a := by
  rw [interior_two_smul, interior_two_comm, interior_two_smul]
  ring

/-- The length of `A v` in terms of the pairing. -/
theorem interior_apply_sq {x : M} (A : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
    (v : TangentSpace (𝓡 3) x) : ‖A v‖ ^ 2 ≤ 2 * twoInner A A * ‖v‖ ^ 2 := by
  have h1 : A v = ∑ i, ⟪frame x i, v⟫_ℝ • A (frame x i) := by
    conv_lhs => rw [← (frame x).sum_repr' v]
    simp [map_sum]
  have h2 : ‖A v‖ ≤ ∑ i, |⟪frame x i, v⟫_ℝ| * ‖A (frame x i)‖ := by
    rw [h1]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_smul]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |⟪frame x i, v⟫_ℝ|)
    fun i => ‖A (frame x i)‖
  have h5 : ∑ i, |⟪frame x i, v⟫_ℝ| ^ 2 = ‖v‖ ^ 2 := by
    rw [← (frame x).sum_sq_norm_inner_right v]
    simp
  rw [h5] at h4
  rw [interior_two_eq]
  linarith

/-- The two-form of a field is bounded by its covariant derivative. -/
theorem interior_two_nabla (u : VF M) (x : M) :
    ENNReal.ofReal (twoInner (rot u x) (rot u x)) ≤ 2 * nablaSq u x := by
  set N := nabla u x with hN
  have h1 : ∑ i, ‖ContinuousLinearMap.adjoint N (frame x i)‖ ^ 2
      = ∑ i, ‖N (frame x i)‖ ^ 2 := by
    have e1 : ∀ i, ‖ContinuousLinearMap.adjoint N (frame x i)‖ ^ 2
        = ∑ j, ⟪frame x i, N (frame x j)⟫_ℝ ^ 2 := fun i => by
      rw [← (frame x).sum_sq_norm_inner_left]
      simp [ContinuousLinearMap.adjoint_inner_left]
    have e2 : ∀ j, ‖N (frame x j)‖ ^ 2 = ∑ i, ⟪frame x i, N (frame x j)⟫_ℝ ^ 2 := fun j => by
      rw [← (frame x).sum_sq_norm_inner_right]
      simp
    simp_rw [e1, e2]
    exact Finset.sum_comm
  have h2 : twoInner (rot u x) (rot u x) ≤ 2 * ∑ i, ‖N (frame x i)‖ ^ 2 := by
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      interior_norm_add_sq (N (frame x i)) (-ContinuousLinearMap.adjoint N (frame x i))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, norm_neg, h1] at h3
    rw [interior_two_eq]
    have h4 : ∀ i, rot u x (frame x i)
        = N (frame x i) + -ContinuousLinearMap.adjoint N (frame x i) := fun i => by
      rw [← sub_eq_add_neg]
      rfl
    simp only [h4]
    linarith
  refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
  rw [chartCalc_nablaSq_eq, ENNReal.ofReal_mul (by norm_num)]
  norm_num [hN]

/-! ### Product rules -/

/-- The two-form `df ∧ X`. -/
def interior_wedge (f : M → ℝ) (X : VF M) (x : M) :
    TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x :=
  (innerSL ℝ (grad f x)).smulRight (X x) - (innerSL ℝ (X x)).smulRight (grad f x)

theorem interior_wedge_apply (f : M → ℝ) (X : VF M) (x : M) (v : TangentSpace (𝓡 3) x) :
    interior_wedge f X x v = ⟪grad f x, v⟫_ℝ • X x - ⟪X x, v⟫_ℝ • grad f x := by
  simp [interior_wedge]

theorem interior_wedge_sq (f : M → ℝ) (X : VF M) (x : M) :
    twoInner (interior_wedge f X x) (interior_wedge f X x)
      ≤ 2 * ‖grad f x‖ ^ 2 * ‖X x‖ ^ 2 := by
  have h1 : ∀ i, ‖interior_wedge f X x (frame x i)‖ ^ 2
      ≤ 2 * (⟪grad f x, frame x i⟫_ℝ ^ 2 * ‖X x‖ ^ 2)
        + 2 * (⟪X x, frame x i⟫_ℝ ^ 2 * ‖grad f x‖ ^ 2) := fun i => by
    have h2 := interior_norm_add_sq (⟪grad f x, frame x i⟫_ℝ • X x)
      (-(⟪X x, frame x i⟫_ℝ • grad f x))
    rw [norm_neg, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, ← sub_eq_add_neg, ← interior_wedge_apply] at h2
    exact h2
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  have h4 : ∀ w : TangentSpace (𝓡 3) x, ∑ i, ⟪w, frame x i⟫_ℝ ^ 2 = ‖w‖ ^ 2 := fun w => by
    rw [← (frame x).sum_sq_norm_inner_left w]
    simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h4] at h3
  rw [interior_two_eq]
  linarith

variable [T2Space M]

theorem interior_rot_smul {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {X : VF M}
    (hX : IsSmooth X) (x : M) :
    rot (fun y => f y • X y) x = f x • rot X x + interior_wedge f X x := by
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [regular_rot_apply, smooth_nabla_smul (hf x) (hX x), smooth_nabla_smul (hf x) (hX x),
    _root_.add_apply, _root_.smul_apply, interior_wedge_apply, ← inner_grad, ← inner_grad]
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, regular_rot_apply]
  rw [real_inner_comm v (X x)]
  ring

theorem interior_codiff_smul {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hB : SmoothEndo B) (x : M) :
    codiff (fun y => f y • B y) x = f x • codiff B x - B x (grad f x) := by
  have h1 : ∀ i, nabla (fun y => f y • B y (ext (frame x i) y)) x (frame x i)
      = f x • nabla (fun y => B y (ext (frame x i) y)) x (frame x i)
        + mvfderiv (𝓡 3) f x (frame x i) • B x (frame x i) := fun i => by
    have h2 := smooth_nabla_smul (hf x) (smooth_endo_at hB (smooth_ext_at (frame x i)))
      (frame x i)
    rw [smooth_ext_self] at h2
    exact h2
  rw [codiff, codiff, grad, map_sum]
  simp only [_root_.smul_apply, h1, map_smul]
  rw [smul_neg, Finset.smul_sum, ← neg_add', ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  module

theorem interior_smul_endo {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hB : SmoothEndo B) :
    SmoothEndo fun y => f y • B y := fun X hX => ContMDiff.smul_section hf (hB X hX)

theorem interior_grad_sq {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    grad (fun y => f y ^ 2) x = (2 * f x) • grad f x := by
  refine ext_inner_right ℝ fun v => ?_
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := (hf x).mdifferentiableAt (by simp)
  have h2 : (fun y => f y ^ 2) = f * f := by
    funext y
    exact sq (f y)
  rw [inner_grad, real_inner_smul_left, inner_grad, h2, mvfderiv_mul h1 h1]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

end ClosedNS
