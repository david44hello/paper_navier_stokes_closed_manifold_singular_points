-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Volume.Gram

/-!
# Rules of calculus for the covariant derivative and the divergence

Locality, sums and products, the divergence as a trace, compatibility with the metric and
symmetry of the Levi-Civita connection.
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

/-- A vector field is differentiable at a point. -/
def volume_DiffAt (u : VF M) (x : M) : Prop :=
  MDifferentiableAt (𝓡 3) (𝓡 3).tangent (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) x

theorem volume_diffAt_of_smooth {u : VF M} (hu : IsSmooth u) (x : M) : volume_DiffAt u x :=
  (hu x).mdifferentiableAt (by simp)

theorem volume_nabla_congr {u v : VF M} {x : M} (hu : volume_DiffAt u x) (hv : volume_DiffAt v x)
    (h : ∀ᶠ y in 𝓝 x, u y = v y) : nabla u x = nabla v x :=
  (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hu hv univ_mem h

theorem volume_nabla_add {u v : VF M} {x : M} (hu : volume_DiffAt u x) (hv : volume_DiffAt v x) :
    nabla (u + v) x = nabla u x + nabla v x :=
  (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.add hu hv

theorem volume_nabla_zero (x : M) : nabla (0 : VF M) x = 0 :=
  (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.zero

theorem volume_nabla_smul {u : VF M} {f : M → ℝ} {x : M} (hu : volume_DiffAt u x)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (v : TangentSpace (𝓡 3) x) :
    nabla (fun y => f y • u y) x v = f x • nabla u x v + mvfderiv (𝓡 3) f x v • u x := by
  have h := (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.leibniz
    hu hf
  exact congrArg (fun L => L v) h

/-- The connection is compatible with the metric. -/
theorem volume_metric {u w : VF M} {x : M} (hu : volume_DiffAt u x) (hw : volume_DiffAt w x)
    (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => ⟪u y, w y⟫_ℝ) x v
      = ⟪nabla u x v, w x⟫_ℝ + ⟪u x, nabla w x v⟫_ℝ := by
  have h := (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 3)
    (M := M)).mvfderiv_inner_eq (ext v) hu hw
  simpa [ext, nabla] using h

/-- The connection is symmetric. -/
theorem volume_torsion {u w : VF M} {x : M} (hu : volume_DiffAt u x) (hw : volume_DiffAt w x) :
    nabla w x (u x) - nabla u x (w x) = VectorField.mlieBracket (𝓡 3) u w x :=
  (CovariantDerivative.torsion_eq_zero_iff (CovariantDerivative.leviCivitaConnection (𝓡 3) M)).1
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 3)) hu hw

/-- The divergence is the trace of the covariant derivative. -/
theorem volume_divg_trace (u : VF M) (x : M) :
    divg u x = LinearMap.trace ℝ (TangentSpace (𝓡 3) x)
      (nabla u x : TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x) := by
  rw [LinearMap.trace_eq_sum_inner _ (frame x), divg]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

theorem volume_divg_congr {u v : VF M} {x : M} (hu : volume_DiffAt u x) (hv : volume_DiffAt v x)
    (h : ∀ᶠ y in 𝓝 x, u y = v y) : divg u x = divg v x := by
  rw [divg, divg, volume_nabla_congr hu hv h]

theorem volume_divg_add {u v : VF M} {x : M} (hu : volume_DiffAt u x) (hv : volume_DiffAt v x) :
    divg (u + v) x = divg u x + divg v x := by
  simp [divg, volume_nabla_add hu hv, inner_add_left, Finset.sum_add_distrib]

theorem volume_divg_zero (x : M) : divg (0 : VF M) x = 0 := by
  simp [divg, volume_nabla_zero]

theorem volume_diffAt_smul {u : VF M} {f : M → ℝ} {x : M} (hu : volume_DiffAt u x)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) : volume_DiffAt (fun y => f y • u y) x :=
  hf.smul_section hu

theorem volume_diffAt_sum {ι : Type*} (s : Finset ι) {u : ι → VF M} {x : M}
    (hu : ∀ i ∈ s, volume_DiffAt (u i) x) : volume_DiffAt (fun y => ∑ i ∈ s, u i y) x :=
  MDifferentiableAt.sum_section hu

/-- The product rule for the divergence. -/
theorem volume_divg_smul {u : VF M} {f : M → ℝ} {x : M} (hu : volume_DiffAt u x)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) :
    divg (fun y => f y • u y) x = f x * divg u x + mvfderiv (𝓡 3) f x (u x) := by
  have h1 : mvfderiv (𝓡 3) f x (u x)
      = ∑ i, mvfderiv (𝓡 3) f x (frame x i) * ⟪u x, frame x i⟫_ℝ := by
    conv_lhs => rw [← (frame x).sum_repr (u x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, (frame x).repr_apply_apply, real_inner_comm, smul_eq_mul, mul_comm]
  rw [h1, divg, divg, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [volume_nabla_smul hu hf, inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem volume_divg_sum {ι : Type*} (s : Finset ι) {u : ι → VF M} {x : M}
    (hu : ∀ i ∈ s, volume_DiffAt (u i) x) :
    divg (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, divg (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact volume_divg_zero x
  | insert a s ha ih =>
    have h1 : (fun y => ∑ i ∈ insert a s, u i y) = u a + fun y => ∑ i ∈ s, u i y := by
      funext y
      simp [Finset.sum_insert ha]
    rw [h1, volume_divg_add (hu a (by simp))
      (volume_diffAt_sum s fun i hi => hu i (by simp [hi])), Finset.sum_insert ha,
      ih fun i hi => hu i (by simp [hi])]

end ClosedNS
