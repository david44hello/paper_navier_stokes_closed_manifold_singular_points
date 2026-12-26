-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Regular.Time

/-!
# Identities for the terms of the equations

The two-form of a field is skew, the transport term is orthogonal to the transported field, and
the viscous term is the form `d* d + 1` tested with a field.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

set_option linter.unusedSectionVars false

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

theorem regular_rot_apply (w : VF M) (x : M) (a b : TangentSpace (𝓡 3) x) :
    ⟪rot w x a, b⟫_ℝ = ⟪nabla w x a, b⟫_ℝ - ⟪a, nabla w x b⟫_ℝ := by
  change ⟪nabla w x a - ContinuousLinearMap.adjoint (nabla w x) a, b⟫_ℝ = _
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left]

theorem regular_rot_skew (w : VF M) (x : M) (a b : TangentSpace (𝓡 3) x) :
    ⟪rot w x a, b⟫_ℝ = - ⟪a, rot w x b⟫_ℝ := by
  rw [regular_rot_apply, real_inner_comm (rot w x b) a, regular_rot_apply,
    real_inner_comm a (nabla w x b), real_inner_comm b (nabla w x a)]
  ring

theorem regular_grad_zero (x : M) : grad (fun _ : M => (0 : ℝ)) x = 0 := by
  simp [grad, mvfderiv_const]

theorem regular_hodge {w : VF M} (hd : ∀ x, divg w x = 0) (x : M) :
    hodgeLap w x = codiff (rot w) x := by
  have : divg w = fun _ => (0 : ℝ) := funext hd
  rw [hodgeLap, this, regular_grad_zero, sub_zero]

variable [T2Space M]

theorem regular_joint_codiff {T : ℝ} {u : ℝ → VF M} (hu : JointSmooth (Ico 0 T) u)
    (hd : ∀ t ∈ Ico 0 T, ∀ x, divg (u t) x = 0) :
    JointSmooth (Ico 0 T) fun t => codiff (rot (u t)) := by
  refine hu.hodgeLap.congr fun z hz => ?_
  change (⟨z.2, codiff (rot (u z.1)) z.2⟩ : TangentBundle (𝓡 3) M) = ⟨z.2, hodgeLap (u z.1) z.2⟩
  rw [regular_hodge (hd z.1 hz.1)]

theorem regular_half_sq {w : VF M} (hw : IsSmooth w) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ‖w y‖ ^ 2 / 2 := by
  have h := JointSmooth.inner (T := 1) (regular_const hw) (regular_const hw)
  have h1 := regular_fun_slice h (t := 0) ⟨le_rfl, one_pos⟩
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ⟪w y, w y⟫_ℝ * (2 : ℝ)⁻¹ :=
    h1.mul contMDiff_const
  refine h2.congr fun y => ?_
  rw [real_inner_self_eq_norm_sq, div_eq_mul_inv]

theorem regular_nabla_inner {w : VF M} (hw : IsSmooth w) (x : M) (a : TangentSpace (𝓡 3) x) :
    ⟪nabla w x a, w x⟫_ℝ = ⟪grad (fun y => ‖w y‖ ^ 2 / 2) x, a⟫_ℝ := by
  have h1 := regular_rot_apply w x a (w x)
  have h2 := regular_rot_skew w x a (w x)
  have h3 : ⟪nabla w x (w x), a⟫_ℝ = ⟪rot w x (w x), a⟫_ℝ
      + ⟪grad (fun y => ‖w y‖ ^ 2 / 2) x, a⟫_ℝ := by rw [nabla_self hw, inner_add_left]
  rw [real_inner_comm] at h3
  rw [real_inner_comm a (rot w x (w x))] at h3
  linarith

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- A gradient is orthogonal to solenoidal fields. -/
theorem regular_grad_orth {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {X : VF M}
    (hX : IsSmooth X) (hd : ∀ x, divg X x = 0) : ∫ x, ⟪grad f x, X x⟫_ℝ ∂(vol M) = 0 := by
  rw [integral_grad hf hX]
  simp [hd]

theorem regular_smooth_rot {w X : VF M} (hw : IsSmooth w) (hX : IsSmooth X) :
    IsSmooth fun x => rot w x (X x) := rot_smooth hw X hX

/-- The transport of a field by a solenoidal field is orthogonal to the field. -/
theorem regular_transport_self {a w : VF M} (ha : IsSmooth a) (hd : ∀ x, divg a x = 0)
    (hw : IsSmooth w) : ∫ x, ⟪nabla w x (a x), w x⟫_ℝ ∂(vol M) = 0 := by
  simp only [regular_nabla_inner hw]
  exact regular_grad_orth (regular_half_sq hw) ha hd

/-- Tested with solenoidal fields the transport term is the two-form applied to the velocity. -/
theorem regular_transport {w φ : VF M} (hw : IsSmooth w) (hφ : IsSmooth φ)
    (hd : ∀ x, divg φ x = 0) :
    ∫ x, ⟪nabla w x (w x), φ x⟫_ℝ ∂(vol M) = ∫ x, ⟪rot w x (w x), φ x⟫_ℝ ∂(vol M) := by
  have h0 := regular_half_sq hw
  simp only [nabla_self hw, inner_add_left]
  rw [integral_add (regular_inner_int (regular_smooth_rot hw hw) hφ)
    (regular_inner_int (grad_smooth h0) hφ), regular_grad_orth h0 hφ hd, add_zero]

/-- The viscous term tested with a field. -/
theorem regular_h1In {w φ : VF M} (hw : IsSmooth w) (hφ : IsSmooth φ) :
    h1In w φ = l2In (codiff (rot w)) φ + l2In w φ := by
  rw [h1In, l2In, l2In, integral_codiff (rot_smooth hw) (regular_rot_skew w) hφ]

theorem regular_two_nonneg {x : M} (A : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) :
    0 ≤ twoInner A A :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)

theorem regular_l2_nonneg (w : VF M) : 0 ≤ l2In w w :=
  integral_nonneg fun _ => real_inner_self_nonneg

theorem regular_l2_le_h1 (w : VF M) : l2In w w ≤ h1In w w := by
  have : 0 ≤ ∫ x, twoInner (rot w x) (rot w x) ∂(vol M) :=
    integral_nonneg fun _ => regular_two_nonneg _
  rw [h1In]
  linarith

end ClosedNS
