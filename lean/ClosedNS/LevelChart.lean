-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Model
public import ClosedNS.Elliptic
public import ClosedNS.Flat.SobNorm
public import ClosedNS.LevelChart.Limit

/-!
# The powers of the inverse operator and derivatives in charts

If a smooth solenoidal field is `J^m x`, then in a scaled chart that is flat enough the field, cut off
inside the chart, has derivatives up to order `m` whose `L²` norms are bounded by the norm of `x`. The
constant may depend on `m`, on the chart and on the cutoff.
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

variable {𝓜 : EnergyModel M} {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V}
    {J : 𝓜.H →L[ℝ] 𝓜.H} {T N D' : ℝ → 𝓜.H →L[ℝ] 𝓜.H} {U : 𝓜.V ≃ₗᵢ[ℝ] 𝓜.H} (hS : IsHeat 𝓜 S D)
    (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v))
include hS hF hU

/-- Every smooth solenoidal field lies in the range of every power of `J`. -/
theorem sol_mem_range (u : Sol M) (m : ℕ) : ∃ x, 𝓜.toH u = (J ^ m) x := by
  exact levelChart_mem_range hF hU m u

theorem level_dense (m : ℕ) : Dense {x : 𝓜.H | ∃ u : Sol M, 𝓜.toH u = (J ^ m) x} := by
  exact levelChart_dense hF hU m

theorem level_chart (m : ℕ) {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}
    (h : IsScaledChart p ℓ ρ A Φ G) (hsmall : A * ℓ * ρ ≤ 1 / 100) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Sol M) (x : 𝓜.H), 𝓜.toH u = (J ^ m) x →
      Flat.sobE m ((ball (0 : E) ρ).indicator (hat ℓ Φ G fun z => χ z • u.1 z))
        ≤ ENNReal.ofReal (C * ‖x‖) := by
  obtain ⟨C, hC, hb⟩ := Flat.levelChart_dom_exists (levelChart_all hF hU h hsmall m χ hχ hs)
  refine ⟨C, hC, fun u x hux => ?_⟩
  rw [ENNReal.ofReal_mul hC.le, ofReal_norm]
  exact hb (u, x) hux

/-- An element in the range of every power of `J` is a smooth solenoidal field. -/
theorem level_smooth {x : 𝓜.H} (hx : ∀ m : ℕ, ∃ y, x = (J ^ m) y) : ∃ u : Sol M, 𝓜.toH u = x := by
  exact levelChart_limit hF hU hx

end ClosedNS
