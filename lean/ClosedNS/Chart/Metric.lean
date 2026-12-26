-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Volume.Gram

/-!
# The matrix of the metric in a preferred chart

The matrix `g` with `⟪g v, w⟫ = ⟪Dψ v, Dψ w⟫`, where `ψ` is the inverse of a preferred chart. It
is smooth and positive, and at each point a linear change of coordinates makes it the identity.
-/

@[expose] public section

open Set Filter Topology Metric Bundle Module Manifold
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]

/-- The matrix of the metric in the preferred chart at `x₀`. -/
def chart_metric (x₀ : M) (z : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ j : Fin 3, ⟪volume_D x₀ z v,
        volume_D x₀ z (EuclideanSpace.single j (1 : ℝ))⟫_ℝ • EuclideanSpace.single j (1 : ℝ)
      map_add' := fun v w => by
        simp only [map_add, inner_add_left, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [map_smul, real_inner_smul_left, Finset.smul_sum, smul_smul, RingHom.id_apply] }

omit [IsManifold (𝓡 3) ∞ M] in
theorem chart_metric_apply (x₀ : M) (z v : E) : chart_metric x₀ z v = ∑ j : Fin 3,
    ⟪volume_D x₀ z v, volume_D x₀ z (EuclideanSpace.single j (1 : ℝ))⟫_ℝ •
      EuclideanSpace.single j (1 : ℝ) := rfl

omit [IsManifold (𝓡 3) ∞ M] in
theorem chart_metric_inner (x₀ : M) (z v w : E) :
    ⟪chart_metric x₀ z v, w⟫_ℝ = ⟪volume_D x₀ z v, volume_D x₀ z w⟫_ℝ := by
  have hw : w = ∑ j : Fin 3, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  conv_rhs => rw [hw, map_sum, inner_sum]
  rw [chart_metric_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
  simp [mul_comm]

theorem chart_metric_pos (x₀ : M) {z : E} (hz : z ∈ (extChartAt (𝓡 3) x₀).target) {v : E}
    (hv : v ≠ 0) : 0 < ⟪chart_metric x₀ z v, v⟫_ℝ := by
  rw [chart_metric_inner]
  refine real_inner_self_pos.2 fun h => hv ?_
  exact (volume_D_invertible x₀ hz).injective (h.trans (map_zero _).symm)

/-- At each point a linear change of coordinates makes the metric the flat one. -/
theorem chart_exists_linear (x₀ : M) {z : E} (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    ∃ L : E ≃L[ℝ] E, ∀ v w, ⟪chart_metric x₀ z (L v), L w⟫_ℝ = ⟪v, w⟫_ℝ := by
  obtain ⟨e, he⟩ := volume_D_invertible x₀ hz
  have hcard : finrank ℝ (TangentSpace (𝓡 3) (volume_psi x₀ z)) = 3 := by
    change finrank ℝ E = 3
    simp
  let b := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) (volume_psi x₀ z))).reindex
    (finCongr hcard)
  let L : E ≃ₗ[ℝ] E := b.repr.symm.toLinearEquiv.trans e.toLinearEquiv.symm
  have hL : ∀ v, volume_D x₀ z (L v) = b.repr.symm v := fun v => by
    rw [← he]
    exact e.toLinearEquiv.apply_symm_apply _
  refine ⟨L.toContinuousLinearEquiv, fun v w => ?_⟩
  rw [chart_metric_inner]
  change ⟪volume_D x₀ z (L v), volume_D x₀ z (L w)⟫_ℝ = _
  rw [hL, hL, LinearIsometryEquiv.inner_map_map]

variable [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

theorem chart_metric_smooth (x₀ : M) :
    ContDiffOn ℝ ∞ (chart_metric x₀) (extChartAt (𝓡 3) x₀).target := by
  refine contDiffOn_clm_apply.2 fun v => ?_
  simp only [chart_metric_apply]
  exact ContDiffOn.sum fun j _ => (volume_metric_smooth x₀ v _).smul contDiffOn_const

end ClosedNS
