-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Volume

/-!
# A solenoidal field that is not zero

If a smooth field `u` on a closed manifold has a two-form `rot u` that is not zero, then the
codifferential of `rot u` is a smooth solenoidal field that is not zero. The field `f grad h` has
the two-form `df ∧ dh`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

set_option linter.unusedSectionVars false in
/-- The two-form of a field is skew. -/
theorem examples_rot_skew (u : VF M) (x : M) (v w : TangentSpace (𝓡 3) x) :
    ⟪rot u x v, w⟫_ℝ = - ⟪v, rot u x w⟫_ℝ := by
  simp only [rot, _root_.sub_apply, inner_sub_left, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- The two-form of `f grad h` is `df ∧ dh`. -/
theorem examples_rot_smul_grad [T2Space M] {f h : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (x : M) (v w : TangentSpace (𝓡 3) x) :
    ⟪rot (fun y => f y • grad h y) x v, w⟫_ℝ
      = mvfderiv (𝓡 3) f x v * mvfderiv (𝓡 3) h x w
        - mvfderiv (𝓡 3) f x w * mvfderiv (𝓡 3) h x v := by
  have h0 : ⟪rot (grad h) x v, w⟫_ℝ = 0 := by
    rw [rot_grad hh, _root_.zero_apply, inner_zero_left]
  have hn := fun v => smooth_nabla_smul (hf x) (grad_smooth hh x) v
  simp only [rot, _root_.sub_apply, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left] at h0 ⊢
  rw [hn v, hn w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, inner_grad, real_inner_comm (grad h x) v,
    inner_grad]
  linear_combination f x * h0

variable [CompactSpace M] [T2Space M]

/-- A field whose two-form is not zero gives a solenoidal field that is not zero. -/
theorem examples_solenoidal {u : VF M} (hu : IsSmooth u) {x₀ : M} (h0 : rot u x₀ ≠ 0) :
    ∃ b : VF M, IsSmooth b ∧ (∀ x, divg b x = 0) ∧ ∃ x, b x ≠ 0 := by
  borelize M
  have hB := rot_smooth hu
  refine ⟨codiff (rot u), codiff_smooth hB, divg_codiff hB (examples_rot_skew u), ?_⟩
  by_contra hne
  push Not at hne
  have h1 := integral_codiff hB (examples_rot_skew u) hu
  simp only [hne, inner_zero_left, integral_zero] at h1
  have hc : Continuous fun x => twoInner (rot u x) (rot u x) := by
    have h2 : (fun x => twoInner (rot u x) (rot u x))
        = fun x => - divg (fun y => rot u y (u y)) x := by
      funext x
      rw [volume_divg_endo hB (examples_rot_skew u) hu x, hne, inner_zero_left, twoInner]
      ring
    rw [h2]
    exact (divg_smooth (hB u hu)).continuous.neg
  have hpos : ∀ x, 0 ≤ twoInner (rot u x) (rot u x) := fun x =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => real_inner_self_nonneg)
  have := vol_open_pos (M := M)
  have h3 := (integral_eq_zero_iff_of_nonneg hpos (volume_integrable hc)).1 h1.symm
  have h4 := congrFun ((hc.ae_eq_iff_eq (vol M) continuous_zero).1 h3) x₀
  have h5 : ∑ i, ⟪rot u x₀ (frame x₀ i), rot u x₀ (frame x₀ i)⟫_ℝ = 0 := by
    have h6 : (1 / 2 : ℝ) * ∑ i, ⟪rot u x₀ (frame x₀ i), rot u x₀ (frame x₀ i)⟫_ℝ = 0 := h4
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => real_inner_self_nonneg] at h5
  refine h0 (ContinuousLinearMap.ext fun v => ?_)
  rw [← (frame x₀).sum_repr' v, map_sum, _root_.zero_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_smul, inner_self_eq_zero.1 (h5 i hi), smul_zero]

end ClosedNS
