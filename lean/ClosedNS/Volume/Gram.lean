-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Smooth

/-!
# The metric in a chart

The coordinate fields of a chart, their Gram matrix, and the volume density: smooth and positive
on the target of the chart.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

/-- The inverse of the preferred chart at `x₀`. -/
abbrev volume_psi (x₀ : M) : E → M := (extChartAt (𝓡 3) x₀).symm

/-- The derivative of the inverse chart. -/
abbrev volume_D (x₀ : M) (y : E) : E →L[ℝ] TangentSpace (𝓡 3) (volume_psi x₀ y) :=
  mfderiv (𝓡 3) (𝓡 3) (volume_psi x₀) y

omit [IsManifold (𝓡 3) ∞ M] in
theorem volume_target_open (x₀ : M) : IsOpen (extChartAt (𝓡 3) x₀).target :=
  isOpen_extChartAt_target x₀

omit [IsManifold (𝓡 3) ∞ M] in
theorem volume_source_open (x₀ : M) : IsOpen (extChartAt (𝓡 3) x₀).source :=
  isOpen_extChartAt_source x₀

theorem volume_psi_smooth (x₀ : M) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (volume_psi x₀) (extChartAt (𝓡 3) x₀).target :=
  contMDiffOn_extChartAt_symm x₀

theorem volume_psi_smoothAt (x₀ : M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (volume_psi x₀) y :=
  (volume_psi_smooth x₀).contMDiffAt ((volume_target_open x₀).mem_nhds hy)

theorem volume_D_invertible (x₀ : M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    (volume_D x₀ y).IsInvertible := by
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) hy
  rwa [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]

/-- The Gram matrix of the coordinate fields. -/
def volume_gram (x₀ : M) (y : E) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 =>
    (⟪volume_D x₀ y (EuclideanSpace.single i (1 : ℝ)),
      volume_D x₀ y (EuclideanSpace.single j (1 : ℝ))⟫_ℝ)

omit [IsManifold (𝓡 3) ∞ M] in
theorem volume_density_eq (x₀ : M) (y : E) :
    chartDensity x₀ y = √(volume_gram x₀ y).det := rfl

theorem volume_gram_pos (x₀ : M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    (volume_gram x₀ y).PosDef := by
  have hli : LinearIndependent ℝ fun i : Fin 3 =>
      volume_D x₀ y (EuclideanSpace.single i (1 : ℝ)) := by
    have h1 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
    have h2 := h1.map' (volume_D x₀ y : E →ₗ[ℝ] TangentSpace (𝓡 3) (volume_psi x₀ y))
      (LinearMap.ker_eq_bot.2 (volume_D_invertible x₀ hy).injective)
    convert h2 using 2 with i
    simp
  exact Matrix.posDef_gram_of_linearIndependent hli

theorem volume_density_pos (x₀ : M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    0 < chartDensity x₀ y := Real.sqrt_pos.2 (volume_gram_pos x₀ hy).det_pos

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)] in
theorem volume_D_section (x₀ : M) (v : E) :
    ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨volume_psi x₀ y, volume_D x₀ y v⟩ : TangentBundle (𝓡 3) M))
      (extChartAt (𝓡 3) x₀).target := by
  have h1 := (volume_psi_smooth x₀).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (volume_target_open x₀).uniqueMDiffOn
  have h2 : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun y : E => (⟨y, v⟩ : TangentBundle (𝓡 3) E)) (extChartAt (𝓡 3) x₀).target :=
    contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const
  have h3 := h1.comp h2 (fun y hy => hy)
  refine h3.congr fun y hy => ?_
  simp only [Function.comp, tangentMapWithin]
  rw [mfderivWithin_of_isOpen (volume_target_open x₀) hy]
  rfl

variable [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

theorem volume_metric_smooth (x₀ : M) (v w : E) :
    ContDiffOn ℝ ∞ (fun y => ⟪volume_D x₀ y v, volume_D x₀ y w⟫_ℝ)
      (extChartAt (𝓡 3) x₀).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact (volume_D_section x₀ v).inner_bundle (volume_D_section x₀ w)

theorem volume_det_smooth (x₀ : M) :
    ContDiffOn ℝ ∞ (fun y => (volume_gram x₀ y).det) (extChartAt (𝓡 3) x₀).target := by
  have h : ∀ i j, ContDiffOn ℝ ∞ (fun y => volume_gram x₀ y i j) (extChartAt (𝓡 3) x₀).target :=
    fun i j => volume_metric_smooth x₀ _ _
  simp only [Matrix.det_fin_three]
  fun_prop

theorem volume_density_smooth (x₀ : M) :
    ContDiffOn ℝ ∞ (chartDensity x₀) (extChartAt (𝓡 3) x₀).target := by
  intro y hy
  exact (volume_det_smooth x₀ y hy).sqrt (volume_gram_pos x₀ hy).det_pos.ne'

end ClosedNS
