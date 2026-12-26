-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Joint.Field

/-!
# Derivatives in space and in time of functions that are smooth in time and space

The derivative in space along a smooth field and the one-sided derivative in time of a function
that is smooth in time and space are smooth in time and space.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

/-- The derivative of a function of two variables in the second variable, at a point and in a
direction that depend smoothly on the first variable, is smooth. -/
theorem joint_param_deriv {F G H K N P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {I : ModelWithCorners ℝ F G} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace K] {I' : ModelWithCorners ℝ H K} [TopologicalSpace N] [ChartedSpace G N]
    [IsManifold I 1 N] [TopologicalSpace P] [ChartedSpace K P] [IsManifold I' 1 P]
    {f : N → P → ℝ} {g : N → P} {s : Set N} {r : Set P} {x₀ : N}
    (hf : ContMDiffWithinAt (I.prod I') 𝓘(ℝ, ℝ) ∞ (Function.uncurry f) (s ×ˢ r) (x₀, g x₀))
    {X : ∀ y : N, TangentSpace I' (g y)}
    (hX : ContMDiffWithinAt I I'.tangent ∞ (fun y => (⟨g y, X y⟩ : TangentBundle I' P)) s x₀)
    (hx₀ : x₀ ∈ s) (hg : MapsTo g s r) (hr : UniqueMDiffOn I' r) :
    ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞ (fun y => mvfderivWithin I' (f y) r (g y) (X y)) s x₀ := by
  have hg' : ContMDiffWithinAt I I' ∞ g s x₀ := (contMDiffWithinAt_totalSpace_iff.1 hX).1
  have h1 := ContMDiffWithinAt.mfderivWithin (m := ∞) hf hg' hx₀ hg (by simp) hr
  have hb : ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞ (fun y => f y (g y)) s x₀ :=
    ContMDiffWithinAt.comp (f := fun y => (y, g y)) x₀ hf (contMDiffWithinAt_id.prodMk hg')
      (fun y hy => ⟨hy, hg hy⟩)
  have h2 := ContMDiffWithinAt.clm_apply_of_inCoordinates (E₁ := (TangentSpace I' : P → Type _))
    (E₂ := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) (b₁ := g) (b₂ := fun y => f y (g y))
    (ϕ := fun y => mfderivWithin I' 𝓘(ℝ, ℝ) (f y) r (g y)) h1 hX hb
  convert (contMDiffWithinAt_totalSpace_iff.mp h2).2
  simp
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {T : ℝ} {p : ℝ → M → ℝ} {z : ℝ × M}

/-- The derivative in space along a smooth field is smooth in time and space. -/
theorem joint_funAt_space_deriv [IsManifold (𝓡 3) ∞ M] {J : Set ℝ} (hz : z.1 ∈ J)
    (hp : joint_FunAt J p z) {X : ℝ → VF M} (hX : joint_At J X z) :
    joint_FunAt J (fun t x => mvfderiv (𝓡 3) (p t) x (X t x)) z := by
  have h1 : ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun (w : ℝ × M) (y : M) => p w.1 y) ((J ×ˢ univ) ×ˢ univ) (z, z.2) := by
    have h2 : ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun w : (ℝ × M) × M => (w.1.1, w.2)) ((J ×ˢ univ) ×ˢ univ) (z, z.2) :=
      (contMDiffWithinAt_fst.fst).prodMk contMDiffWithinAt_snd
    exact ContMDiffWithinAt.comp (f := fun w : (ℝ × M) × M => (w.1.1, w.2)) (z, z.2) hp h2
      (fun w hw => ⟨hw.1.1, mem_univ _⟩)
  have h3 := joint_param_deriv (g := fun w : ℝ × M => w.2) h1 hX ⟨hz, mem_univ _⟩
    (mapsTo_univ _ _) uniqueMDiffOn_univ
  simp only [mvfderivWithin_univ] at h3
  exact h3

/-- The derivative in time is smooth in time and space. -/
theorem joint_funAt_time_deriv [IsManifold (𝓡 3) ∞ M] (hz : z.1 ∈ Ico 0 T)
    (hp : joint_FunAt (Ico 0 T) p z) :
    joint_FunAt (Ico 0 T) (fun t x => derivWithin (fun s => p s x) (Ico 0 T) t) z := by
  have h1 : ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun (w : ℝ × M) (s : ℝ) => p s w.2)
      ((Ico 0 T ×ˢ univ) ×ˢ Ico 0 T) (z, z.1) := by
    have h2 : ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun w : (ℝ × M) × ℝ => (w.2, w.1.2)) ((Ico 0 T ×ˢ univ) ×ˢ Ico 0 T) (z, z.1) :=
      contMDiffWithinAt_snd.prodMk (contMDiffWithinAt_fst.snd)
    exact ContMDiffWithinAt.comp (f := fun w : (ℝ × M) × ℝ => (w.2, w.1.2)) (z, z.1) hp h2
      (fun w hw => ⟨hw.2, mem_univ _⟩)
  have h4 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ).tangent ∞
      (fun w : ℝ × M => (⟨w.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (Ico 0 T ×ˢ univ) z := by
    rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_fst, ?_⟩
    simpa using contMDiffWithinAt_const
  have h3 := joint_param_deriv (g := fun w : ℝ × M => w.1) h1 h4 ⟨hz, mem_univ _⟩
    (fun w hw => hw.1) (uniqueDiffOn_Ico 0 T).uniqueMDiffOn
  refine h3.congr (fun w _ => ?_) ?_ <;>
  · rw [mvfderivWithin, mfderivWithin_eq_fderivWithin]
    rfl

end ClosedNS
