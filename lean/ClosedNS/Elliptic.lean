-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Energy
public import ClosedNS.Sobolev
public import ClosedNS.Flat.LocalReg
public import ClosedNS.Elliptic.Local
public import ClosedNS.Elliptic.Glue

/-!
# The inverse of the Hodge Laplacian plus one preserves smooth solenoidal fields

Elliptic regularity on the closed manifold.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M]

variable [CompactSpace M] [T2Space M]

/-- The equation of the full Hodge Laplacian plus one has a smooth solution for smooth data. -/
theorem elliptic_solution {f : VF M} (hf : IsSmooth f) : ∃ u : VF M, IsSmooth u ∧
    ∀ φ, IsSmooth φ → elliptic_form u φ = l2In f φ := by
  obtain ⟨δ, hδ, hloc⟩ := elliptic_local (M := M)
  obtain ⟨N, p, ℓ, A, Φ, G, hA, hch, hcov⟩ := exists_atlas (M := M) hδ
  obtain ⟨u, hu, hc, hl⟩ := elliptic_sequence hf
  choose w hw hwl using fun i => hloc (p i) ℓ A (Φ i) (G i) (hch i) hA f u hf hu hc hl
  obtain ⟨v, hv, hvl⟩ := elliptic_glue hch hcov hu hw hwl
  exact ⟨v, hv, fun φ hφ => tendsto_nhds_unique (elliptic_form_limit hu hv hvl hφ) (hl φ hφ)⟩

/-- For smooth solenoidal data the solution is smooth and solenoidal. -/
theorem elliptic_solution_sol (f : Sol M) : ∃ u : Sol M, ∀ φ : VF M, IsSmooth φ →
    elliptic_form u.1 φ = l2In f.1 φ := by
  obtain ⟨u, hu, h⟩ := elliptic_solution f.2.1
  exact ⟨⟨u, hu, elliptic_solenoidal hu f.2.1 f.2.2 h⟩, h⟩

theorem resolvent_smooth (f : Sol M) : ∃ u : Sol M, ∀ φ : VF M, IsSmooth φ →
    h1In u.1 φ = l2In f.1 φ := by
  obtain ⟨u, h⟩ := elliptic_solution_sol f
  refine ⟨u, fun φ hφ => ?_⟩
  rw [← h φ hφ, elliptic_form]
  simp [u.2.2]

/-- The strong form of the previous theorem. -/
theorem resolvent_strong (f : Sol M) : ∃ u : Sol M, ∀ x, codiff (rot u.1) x + u.1 x = f.1 x := by
  obtain ⟨u, h⟩ := elliptic_solution_sol f
  refine ⟨u, fun x => ?_⟩
  have h1 : divg u.1 = fun _ => (0 : ℝ) := funext u.2.2
  have h2 : grad (divg u.1) x = 0 := by
    rw [h1, grad]
    simp [mvfderiv_const]
  have h3 : elliptic_op u.1 x = codiff (rot u.1) x - grad (divg u.1) x + u.1 x := rfl
  rw [← elliptic_strong u.2.1 f.2.1 h x, h3, h2, sub_zero]

end ClosedNS
