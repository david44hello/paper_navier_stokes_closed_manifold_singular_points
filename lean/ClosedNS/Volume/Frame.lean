-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Volume.Calc

/-!
# The coordinate fields of a chart

The coordinate fields commute, and their divergence is the logarithmic derivative of the volume
density.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

/-- The derivative of a determinant when the derivative of the matrix is `A g + g Aᵀ`. -/
theorem volume_det_deriv {g : E → Matrix (Fin 3) (Fin 3) ℝ} {y : E}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) y) (v : E)
    (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i j, fderiv ℝ (fun z => g z i j) y v
      = (∑ l, A i l * g y l j) + ∑ l, A j l * g y i l) :
    fderiv ℝ (fun z => (g z).det) y v = 2 * (∑ i, A i i) * (g y).det := by
  simp (disch := fun_prop) only [Matrix.det_fin_three, fderiv_fun_sub, fderiv_fun_add,
    fderiv_fun_mul, sub_apply, add_apply, smul_apply, h, smul_eq_mul, Fin.sum_univ_three]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

/-- A constant vector field on three-space. -/
def volume_cst (v : E) : ∀ y : E, TangentSpace 𝓘(ℝ, E) y := fun _ => v

/-- The coordinate fields of the chart at `x₀`. -/
def volume_e (x₀ : M) (i : Fin 3) : VF M :=
  VectorField.mpullback (𝓡 3) 𝓘(ℝ, E) (extChartAt (𝓡 3) x₀)
    (volume_cst (EuclideanSpace.single i (1 : ℝ)))

theorem volume_phi_smoothAt (x₀ : M) {x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, E) ∞ (extChartAt (𝓡 3) x₀) x :=
  contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hx)

theorem volume_const_smooth (v : E) (y : E) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
    (fun y : E => (⟨y, volume_cst v y⟩ : TangentBundle (𝓡 3) E)) y :=
  contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const

theorem volume_e_smoothAt (x₀ : M) (i : Fin 3) {x : M}
    (hx : x ∈ (extChartAt (𝓡 3) x₀).source) :
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y, volume_e x₀ i y⟩ : TangentBundle (𝓡 3) M)) x :=
  ContMDiffAt.mpullback_vectorField_preimage (volume_const_smooth _ _)
    (volume_phi_smoothAt x₀ hx) (isInvertible_mfderiv_extChartAt hx) (by simp)

theorem volume_e_bracket (x₀ : M) (i j : Fin 3) {x : M}
    (hx : x ∈ (extChartAt (𝓡 3) x₀).source) :
    VectorField.mlieBracket (𝓡 3) (volume_e x₀ i) (volume_e x₀ j) x = 0 := by
  have : IsManifold (𝓡 3) (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have h := VectorField.mpullback_mlieBracket (I := 𝓡 3) (I' := 𝓘(ℝ, E)) (n := ∞)
    (f := extChartAt (𝓡 3) x₀) (x₀ := x)
    ((volume_const_smooth (EuclideanSpace.single i (1 : ℝ)) _).mdifferentiableAt (by simp))
    ((volume_const_smooth (EuclideanSpace.single j (1 : ℝ)) _).mdifferentiableAt (by simp))
    (volume_phi_smoothAt x₀ hx) (by simp)
  rw [volume_e, volume_e, ← h, VectorField.mpullback_apply]
  have h0 : VectorField.mlieBracket 𝓘(ℝ, E)
      (volume_cst (EuclideanSpace.single i (1 : ℝ)))
      (volume_cst (EuclideanSpace.single j (1 : ℝ))) (extChartAt (𝓡 3) x₀ x) = 0 := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change (fderivWithin ℝ (fun _ : E => (EuclideanSpace.single j (1 : ℝ) : E)) univ
        (extChartAt (𝓡 3) x₀ x) (EuclideanSpace.single i (1 : ℝ)) : E)
      - fderivWithin ℝ (fun _ : E => (EuclideanSpace.single i (1 : ℝ) : E)) univ
        (extChartAt (𝓡 3) x₀ x) (EuclideanSpace.single j (1 : ℝ)) = 0
    simp only [fderivWithin_const_apply, zero_apply, sub_zero]
  rw [h0]
  exact map_zero _

/-- The derivative of the chart and of its inverse. -/
theorem volume_dphi_D (x₀ : M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) (v : E) :
    (mfderiv (𝓡 3) 𝓘(ℝ, E) (extChartAt (𝓡 3) x₀) (volume_psi x₀ y) (volume_D x₀ y v) : E) = v := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 3) hy
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact congrArg (fun L => L v) h

theorem volume_D_dphi (x₀ : M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (v : TangentSpace (𝓡 3) (volume_psi x₀ y)) :
    volume_D x₀ y (mfderiv (𝓡 3) 𝓘(ℝ, E) (extChartAt (𝓡 3) x₀) (volume_psi x₀ y) v) = v := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 3) hy
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact congrArg (fun L => L v) h

theorem volume_e_psi (x₀ : M) (i : Fin 3) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    volume_e x₀ i (volume_psi x₀ y) = volume_D x₀ y (EuclideanSpace.single i (1 : ℝ)) := by
  have hs : volume_psi x₀ y ∈ (extChartAt (𝓡 3) x₀).source := (extChartAt (𝓡 3) x₀).map_target hy
  have hinv := isInvertible_mfderiv_extChartAt (I := 𝓡 3) hs
  rw [volume_e, VectorField.mpullback_apply]
  apply hinv.injective
  rw [hinv.self_apply_inverse]
  exact (volume_dphi_D x₀ hy _).symm

end ClosedNS
