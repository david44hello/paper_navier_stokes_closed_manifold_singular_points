-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Smooth
public import ClosedNS.Joint.Calculus

/-!
# Fields that are smooth in time and space

The operations of vector calculus keep joint smoothness on a time interval that contains its
starting time.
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

/-- A time-dependent vector field is smooth in time and space for the times in `J`. -/
def JointSmooth (J : Set ℝ) (u : ℝ → VF M) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
    (fun z : ℝ × M => (⟨z.2, u z.1 z.2⟩ : TangentBundle (𝓡 3) M)) (J ×ˢ univ)

/-- A time-dependent function is smooth in time and space for the times in `J`. -/
def JointSmoothFun (J : Set ℝ) (p : ℝ → M → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => p z.1 z.2) (J ×ˢ univ)

variable {T : ℝ} {u v : ℝ → VF M} {p : ℝ → M → ℝ}

theorem JointSmooth.slice (hu : JointSmooth (Ico 0 T) u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    IsSmooth (u t) := by
  exact fun x => joint_at_slice ht (hu (t, x) ⟨ht, mem_univ _⟩)

theorem JointSmooth.add (hu : JointSmooth (Ico 0 T) u) (hv : JointSmooth (Ico 0 T) v) :
    JointSmooth (Ico 0 T) fun t => u t + v t := by
  exact fun z hz => joint_at_add (hu z hz) (hv z hz)

theorem JointSmoothFun.smul (hp : JointSmoothFun (Ico 0 T) p) (hu : JointSmooth (Ico 0 T) u) :
    JointSmooth (Ico 0 T) fun t x => p t x • u t x := by
  exact fun z hz => joint_at_smul (hp z hz) (hu z hz)

theorem JointSmooth.inner (hu : JointSmooth (Ico 0 T) u) (hv : JointSmooth (Ico 0 T) v) :
    JointSmoothFun (Ico 0 T) fun t x => ⟪u t x, v t x⟫_ℝ := by
  exact fun z hz => joint_at_inner (hu z hz) (hv z hz)

theorem JointSmooth.endo [T2Space M]
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hB : SmoothEndo B)
    (hu : JointSmooth (Ico 0 T) u) : JointSmooth (Ico 0 T) fun t x => B x (u t x) := by
  exact fun z hz => joint_at_endo_near hz.1 (fun X hX => smooth_endo_at hB hX) (hu z hz)

theorem JointSmooth.rot [T2Space M] (hu : JointSmooth (Ico 0 T) u)
    (hv : JointSmooth (Ico 0 T) v) :
    JointSmooth (Ico 0 T) fun t x => ClosedNS.rot (u t) x (v t x) := by
  exact fun z hz => joint_at_rot hz.1 (fun w hw => hu w ⟨hw, mem_univ _⟩) (hv z hz)

theorem JointSmooth.nabla [T2Space M] (hu : JointSmooth (Ico 0 T) u)
    (hv : JointSmooth (Ico 0 T) v) :
    JointSmooth (Ico 0 T) fun t x => ClosedNS.nabla (u t) x (v t x) := by
  exact fun z hz => joint_at_nabla hz.1 (fun w hw => hu w ⟨hw, mem_univ _⟩) (hv z hz)

theorem JointSmooth.divg [T2Space M] (hu : JointSmooth (Ico 0 T) u) :
    JointSmoothFun (Ico 0 T) fun t => ClosedNS.divg (u t) := by
  exact fun z hz => joint_funAt_divg hz.1 fun w hw => hu w ⟨hw, mem_univ _⟩

theorem JointSmoothFun.grad (hp : JointSmoothFun (Ico 0 T) p) :
    JointSmooth (Ico 0 T) fun t => ClosedNS.grad (p t) := by
  exact fun z hz => joint_at_grad hz.1 (hp z hz)

theorem JointSmooth.hodgeLap [T2Space M] (hu : JointSmooth (Ico 0 T) u) :
    JointSmooth (Ico 0 T) fun t => ClosedNS.hodgeLap (u t) := by
  exact fun z hz => joint_at_hodgeLap hz.1 fun w hw => hu w ⟨hw, mem_univ _⟩

/-- The time derivative, one-sided at time zero. -/
theorem JointSmooth.deriv (hu : JointSmooth (Ico 0 T) u) :
    JointSmooth (Ico 0 T) fun t x => derivWithin (fun s => u s x) (Ico 0 T) t := by
  exact fun z hz => joint_at_time_deriv hz.1 fun w hw => hu w ⟨hw, mem_univ _⟩

/-- The time derivative commutes with the two-form of a field. -/
theorem JointSmooth.deriv_rot [T2Space M] (hu : JointSmooth (Ico 0 T) u) {t : ℝ}
    (ht : t ∈ Ico 0 T) (x : M) (v : TangentSpace (𝓡 3) x) :
    HasDerivWithinAt (fun s => ClosedNS.rot (u s) x v)
      (ClosedNS.rot (fun y => derivWithin (fun s => u s y) (Ico 0 T) t) x v) (Ico 0 T) t := by
  exact joint_time_rot ht (fun w hw => hu w ⟨hw, mem_univ _⟩) x v

end ClosedNS
