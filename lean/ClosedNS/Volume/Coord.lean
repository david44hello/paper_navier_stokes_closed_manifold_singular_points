-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Volume.Frame

/-!
# The divergence in coordinates

The volume density times the divergence is the flat divergence of the density times the
components of the field.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

/-- The derivative of a function in the chart. -/
theorem volume_fderiv_comp (x₀ : M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) {F : M → ℝ}
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F (volume_psi x₀ y)) (v : E) :
    fderiv ℝ (fun z => F (volume_psi x₀ z)) y v
      = mvfderiv (𝓡 3) F (volume_psi x₀ y) (volume_D x₀ y v) := by
  have h := mvfderiv_comp_apply y hF ((volume_psi_smoothAt x₀ hy).mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv] at h
  exact h

theorem volume_diff_comp (x₀ : M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) {F : M → ℝ}
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F (volume_psi x₀ y)) :
    DifferentiableAt ℝ (fun z => F (volume_psi x₀ z)) y :=
  (hF.comp y ((volume_psi_smoothAt x₀ hy).mdifferentiableAt (by simp))).differentiableAt

/-- The coordinate fields are a basis at every point of the domain. -/
theorem volume_exists_basis (x₀ : M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (volume_psi x₀ y)),
      ∀ i, b i = volume_e x₀ i (volume_psi x₀ y) := by
  obtain ⟨e, he⟩ := volume_D_invertible x₀ hy
  refine ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map e.toLinearEquiv, fun i => ?_⟩
  rw [volume_e_psi x₀ i hy, ← he]
  simp

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

theorem volume_e_diffAt (x₀ : M) (i : Fin 3) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    volume_DiffAt (volume_e x₀ i) (volume_psi x₀ y) :=
  (volume_e_smoothAt x₀ i ((extChartAt (𝓡 3) x₀).map_target hy)).mdifferentiableAt (by simp)

theorem volume_gram_e (x₀ : M) (i j : Fin 3) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    volume_gram x₀ y i j
      = ⟪volume_e x₀ i (volume_psi x₀ y), volume_e x₀ j (volume_psi x₀ y)⟫_ℝ := by
  rw [volume_e_psi x₀ i hy, volume_e_psi x₀ j hy]
  rfl

theorem volume_gram_deriv (x₀ : M) (i j k : Fin 3) {y : E}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    fderiv ℝ (fun z => volume_gram x₀ z i j) y (EuclideanSpace.single k (1 : ℝ))
      = ⟪nabla (volume_e x₀ i) (volume_psi x₀ y) (volume_e x₀ k (volume_psi x₀ y)),
          volume_e x₀ j (volume_psi x₀ y)⟫_ℝ
        + ⟪volume_e x₀ i (volume_psi x₀ y),
          nabla (volume_e x₀ j) (volume_psi x₀ y) (volume_e x₀ k (volume_psi x₀ y))⟫_ℝ := by
  have h1 : (fun z => volume_gram x₀ z i j) =ᶠ[𝓝 y] fun z =>
      (fun x => ⟪volume_e x₀ i x, volume_e x₀ j x⟫_ℝ) (volume_psi x₀ z) := by
    filter_upwards [(volume_target_open x₀).mem_nhds hy] with z hz
    exact volume_gram_e x₀ i j hz
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => ⟪volume_e x₀ i x, volume_e x₀ j x⟫_ℝ)
      (volume_psi x₀ y) :=
    MDifferentiableAt.inner_bundle (volume_e_diffAt x₀ i hy) (volume_e_diffAt x₀ j hy)
  rw [h1.fderiv_eq, volume_fderiv_comp x₀ hy h2, ← volume_e_psi x₀ k hy,
    volume_metric (volume_e_diffAt x₀ i hy) (volume_e_diffAt x₀ j hy)]

/-- The divergence of a coordinate field is the logarithmic derivative of the density. -/
theorem volume_density_deriv (x₀ : M) (k : Fin 3) {y : E}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    fderiv ℝ (chartDensity x₀) y (EuclideanSpace.single k (1 : ℝ))
      = chartDensity x₀ y * divg (volume_e x₀ k) (volume_psi x₀ y) := by
  obtain ⟨b, hb⟩ := volume_exists_basis x₀ hy
  have hxs : volume_psi x₀ y ∈ (extChartAt (𝓡 3) x₀).source := (extChartAt (𝓡 3) x₀).map_target hy
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i l =>
    b.repr (nabla (volume_e x₀ i) (volume_psi x₀ y) (volume_e x₀ k (volume_psi x₀ y))) l
  have hsum : ∀ i, nabla (volume_e x₀ i) (volume_psi x₀ y) (volume_e x₀ k (volume_psi x₀ y))
      = ∑ l, A i l • volume_e x₀ l (volume_psi x₀ y) := by
    intro i
    refine (b.sum_repr _).symm.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [hb]
    rfl
  have htr : divg (volume_e x₀ k) (volume_psi x₀ y) = ∑ i, A i i := by
    rw [volume_divg_trace, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := volume_torsion (volume_e_diffAt x₀ i hy) (volume_e_diffAt x₀ k hy)
    rw [volume_e_bracket x₀ i k hxs, sub_eq_zero] at h1
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb, ContinuousLinearMap.coe_coe, h1]
    rfl
  have hdiff : ∀ i j, DifferentiableAt ℝ (fun z => volume_gram x₀ z i j) y := fun i j =>
    ((volume_metric_smooth x₀ _ _).contDiffAt
      ((volume_target_open x₀).mem_nhds hy)).differentiableAt (by simp)
  have hdet := volume_det_deriv hdiff (EuclideanSpace.single k (1 : ℝ)) A (by
    intro i j
    rw [volume_gram_deriv x₀ i j k hy, hsum i, hsum j, sum_inner, inner_sum]
    simp only [real_inner_smul_left, real_inner_smul_right, volume_gram_e x₀ _ _ hy])
  have hpos := (volume_gram_pos x₀ hy).det_pos
  have hdd : DifferentiableAt ℝ (fun z => (volume_gram x₀ z).det) y :=
    ((volume_det_smooth x₀).contDiffAt
      ((volume_target_open x₀).mem_nhds hy)).differentiableAt (by simp)
  have h2 : chartDensity x₀ = fun z => √((volume_gram x₀ z).det) := rfl
  rw [h2, fderiv_sqrt hdd hpos.ne', smul_apply, hdet, htr, smul_eq_mul]
  have h3 := Real.sq_sqrt hpos.le
  have h4 := (Real.sqrt_pos.2 hpos).ne'
  field_simp
  rw [h3, mul_comm]

/-- The components of a vector field in the chart, as functions on the manifold. -/
def volume_c (x₀ : M) (X : VF M) (k : Fin 3) (x : M) : ℝ :=
  (mvfderiv (𝓡 3) (extChartAt (𝓡 3) x₀) x (X x) : E) k

theorem volume_c_smoothAt (x₀ : M) {X : VF M} (hX : IsSmooth X) (k : Fin 3) {x : M}
    (hx : x ∈ (extChartAt (𝓡 3) x₀).source) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (volume_c x₀ X k) x := by
  have h := (volume_phi_smoothAt x₀ hx).mvfderiv (hX x) (m := ∞) (by simp)
  exact (EuclideanSpace.proj (𝕜 := ℝ) k : E →L[ℝ] ℝ).contMDiff.contMDiffAt.comp x h

theorem volume_c_sum (x₀ : M) (X : VF M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    X (volume_psi x₀ y)
      = ∑ k, volume_c x₀ X k (volume_psi x₀ y) • volume_e x₀ k (volume_psi x₀ y) := by
  conv_lhs => rw [← volume_D_dphi x₀ hy (X (volume_psi x₀ y))]
  set w : E := mfderiv (𝓡 3) 𝓘(ℝ, E) (extChartAt (𝓡 3) x₀) (volume_psi x₀ y) (X (volume_psi x₀ y))
    with hw
  have h1 : w = ∑ k, w k • (EuclideanSpace.single k (1 : ℝ) : E) := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
    simpa using h.symm
  conv_lhs => rw [h1, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, volume_e_psi x₀ k hy]
  rfl

/-- The coordinate formula for the divergence. -/
theorem volume_divg_coord (x₀ : M) {X : VF M} (hX : IsSmooth X) {y : E}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    ∑ k, fderiv ℝ (fun z => chartDensity x₀ z * volume_c x₀ X k (volume_psi x₀ z)) y
      (EuclideanSpace.single k (1 : ℝ)) = chartDensity x₀ y * divg X (volume_psi x₀ y) := by
  have hs : volume_psi x₀ y ∈ (extChartAt (𝓡 3) x₀).source := (extChartAt (𝓡 3) x₀).map_target hy
  have hc : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (volume_c x₀ X k) (volume_psi x₀ y) :=
    fun k => (volume_c_smoothAt x₀ hX k hs).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (chartDensity x₀) y :=
    ((volume_density_smooth x₀).contDiffAt
      ((volume_target_open x₀).mem_nhds hy)).differentiableAt (by simp)
  have hev : ∀ᶠ x in 𝓝 (volume_psi x₀ y), X x = ∑ k, volume_c x₀ X k x • volume_e x₀ k x := by
    filter_upwards [(volume_source_open x₀).mem_nhds hs] with x hx
    have h := volume_c_sum x₀ X ((extChartAt (𝓡 3) x₀).map_source hx)
    have h1 : volume_psi x₀ (extChartAt (𝓡 3) x₀ x) = x := (extChartAt (𝓡 3) x₀).left_inv hx
    rwa [h1] at h
  have hsm : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      volume_DiffAt (fun x => volume_c x₀ X k x • volume_e x₀ k x) (volume_psi x₀ y) :=
    fun k _ => volume_diffAt_smul (volume_e_diffAt x₀ k hy) (hc k)
  rw [volume_divg_congr (volume_diffAt_of_smooth hX _) (volume_diffAt_sum _ hsm) hev,
    volume_divg_sum _ hsm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [volume_divg_smul (volume_e_diffAt x₀ k hy) (hc k),
    fderiv_fun_mul hd (volume_diff_comp x₀ hy (hc k)), add_apply, smul_apply, smul_apply,
    volume_fderiv_comp x₀ hy (hc k), volume_density_deriv x₀ k hy, volume_e_psi x₀ k hy]
  simp only [smul_eq_mul]
  ring

end ClosedNS
