-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Joint

/-!
# The operators of the equations under multiplication by a constant

The covariant derivative, the two-form, the codifferential, the gradient and the two viscous
operators are homogeneous of degree one on smooth fields. On fields without divergence both
viscous operators have the form `d* d + 1 - c` with a smooth field `c` of endomorphisms.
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
theorem main_smooth_smul (a : ℝ) {u : VF M} (hu : IsSmooth u) : IsSmooth (a • u) :=
  fun x => smooth_at_smul (f := fun _ => a) contMDiffAt_const (hu x)

theorem main_nabla_smul (a : ℝ) {u : VF M} {x : M} (hu : smooth_At u x)
    (v : TangentSpace (𝓡 3) x) : nabla (fun y => a • u y) x v = a • nabla u x v := by
  have h := smooth_nabla_smul (f := fun _ : M => a) (x := x) contMDiffAt_const hu v
  have h0 : mvfderiv (𝓡 3) (fun _ : M => a) x v = 0 := by
    simp [mvfderiv_const]
  rw [h, h0, zero_smul, add_zero]

theorem main_rot_smul (a : ℝ) {u : VF M} (hu : IsSmooth u) (x : M) :
    rot (a • u) x = a • rot u x := by
  have h : nabla (a • u) x = a • nabla u x :=
    ContinuousLinearMap.ext fun v => main_nabla_smul a (hu x) v
  rw [rot, h, rot, smul_sub]
  congr 1
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  simp [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]

theorem main_codiff_smul [T2Space M] (a : ℝ)
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hB : SmoothEndo B) (x : M) :
    codiff (fun y => a • B y) x = a • codiff B x := by
  rw [codiff, codiff, smul_neg, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := main_nabla_smul a (smooth_endo_at hB (smooth_ext_at (frame x i))) (frame x i)
  rw [smul_sub]
  exact congrArg₂ _ h rfl

theorem main_grad_smul (a : ℝ) (f : M → ℝ) (x : M) :
    grad (fun y => a * f y) x = a • grad f x := by
  refine ext_inner_right ℝ fun v => ?_
  have h : (fun y => a * f y) = fun y => a • f y := rfl
  rw [real_inner_smul_left, inner_grad, inner_grad, h, mvfderiv_fun_const_smul,
    _root_.smul_apply, smul_eq_mul]

theorem main_hodgeLap {u : VF M} (hu : ∀ x, divg u x = 0) (x : M) :
    hodgeLap u x = codiff (rot u) x := by
  have h : divg u = fun _ => (0 : ℝ) * 0 := by
    funext y
    rw [hu y, mul_zero]
  rw [hodgeLap, h, main_grad_smul 0 (fun _ => 0) x, zero_smul, sub_zero]

/-- On fields without divergence both viscous operators are `d* d + 1 - c` with a smooth field
`c` of endomorphisms. -/
theorem main_viscosity [T2Space M] (𝒱 : Viscosity) :
    ∃ c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x, SmoothEndo c ∧
      ∀ u : VF M, (∀ x, divg u x = 0) → ∀ x,
        𝒱.op u x = codiff (rot u) x + u x - c x (u x) := by
  cases 𝒱 with
  | hodge =>
    refine ⟨fun x => ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x), fun X hX => hX,
      fun u hu x => ?_⟩
    simp [Viscosity.op, main_hodgeLap hu]
  | deformation =>
    obtain ⟨r, hr, hr'⟩ := ricci_endo (M := M)
    refine ⟨fun x => ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) + (2 : ℝ) • r x,
      fun X hX x => smooth_at_add (hX x) (main_smooth_smul 2 (hr X hX) x), fun u hu x => ?_⟩
    have h : (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) + (2 : ℝ) • r x) (u x)
        = u x + (2 : ℝ) • ricci x (u x) := by
      simp [hr']
    simp only [Viscosity.op]
    rw [h, main_hodgeLap hu]
    abel

/-- The right side of `main_viscosity` is homogeneous of degree one. -/
theorem main_viscous_smul [T2Space M] (a : ℝ)
    (c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) {u : VF M} (hu : IsSmooth u)
    (x : M) : codiff (rot (a • u)) x + (a • u) x - c x ((a • u) x)
      = a • (codiff (rot u) x + u x - c x (u x)) := by
  have h : rot (a • u) = fun y => a • rot u y := funext (main_rot_smul a hu)
  rw [h, main_codiff_smul a (rot_smooth hu), Pi.smul_apply, map_smul, smul_sub, smul_add]

/-! ## Change of the time variable -/

variable {T : ℝ} {u : ℝ → VF M} {p : ℝ → M → ℝ}

theorem main_time_mem {a t : ℝ} (ha : 0 < a) : a * t ∈ Ico 0 (a * T) ↔ t ∈ Ico 0 T := by
  rw [mem_Ico, mem_Ico, mul_nonneg_iff_of_pos_left ha, mul_lt_mul_iff_right₀ ha]

theorem main_joint_scale {a : ℝ} (ha : 0 < a) (hu : JointSmooth (Ico 0 (a * T)) u) :
    JointSmooth (Ico 0 T) fun t => a • u (a * t) := by
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (a * z.1, z.2)) :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h : JointSmooth (Ico 0 T) fun t => u (a * t) :=
    ContMDiffOn.comp hu hφ.contMDiffOn fun z hz => ⟨(main_time_mem ha).2 hz.1, mem_univ _⟩
  exact JointSmoothFun.smul (p := fun _ _ => a) contMDiffOn_const h

set_option linter.unusedSectionVars false in
theorem main_jointFun_scale {a : ℝ} (ha : 0 < a) (hp : JointSmoothFun (Ico 0 (a * T)) p) :
    JointSmoothFun (Ico 0 T) fun t x => a ^ 2 * p (a * t) x := by
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (a * z.1, z.2)) :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h : JointSmoothFun (Ico 0 T) fun t => p (a * t) :=
    ContMDiffOn.comp hp hφ.contMDiffOn fun z hz => ⟨(main_time_mem ha).2 hz.1, mem_univ _⟩
  exact fun z hz => joint_funAt_mul (J := Ico 0 T) (z := z) (p := fun _ _ => a ^ 2)
    (q := fun t => p (a * t)) (joint_funAt_const (f := fun _ => a ^ 2) contMDiffAt_const) (h z hz)

theorem main_deriv_scale {a : ℝ} (ha : 0 < a) (hu : JointSmooth (Ico 0 (a * T)) u) {t : ℝ}
    (ht : t ∈ Ico 0 T) (x : M) : derivWithin (fun s => a • u (a * s) x) (Ico 0 T) t
      = a ^ 2 • derivWithin (fun s => u s x) (Ico 0 (a * T)) (a * t) := by
  have ht' := (main_time_mem (T := T) (t := t) ha).2 ht
  have hd : DifferentiableWithinAt ℝ (fun s => u s x) (Ico 0 (a * T)) (a * t) :=
    joint_at_time_diff (hu (a * t, x) ⟨ht', mem_univ _⟩)
  have h1 : HasDerivWithinAt (fun s => a * s) a (Ico 0 T) t := by
    simpa using (hasDerivWithinAt_id t (Ico 0 T)).const_mul a
  have h2 := (hd.hasDerivWithinAt.scomp t h1 fun s hs => (main_time_mem ha).2 hs).const_smul a
  rw [smul_smul, ← sq] at h2
  exact h2.derivWithin (uniqueDiffOn_Ico 0 T t ht)

end ClosedNS
