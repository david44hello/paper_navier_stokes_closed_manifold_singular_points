-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartCalc.Inverse
public import ClosedNS.ChartCalc.Algebra

/-!
# The coordinate fields of a scaled chart

The coordinate fields commute. The covariant derivative of a field is the ordinary derivative of
its components plus the Christoffel symbols, which are bounded by the derivative of the metric.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

/-- The derivative of the chart. -/
abbrev chartCalc_D (Φ : E → M) (y : E) : E →L[ℝ] TangentSpace (𝓡 3) (Φ y) :=
  mfderiv (𝓡 3) (𝓡 3) Φ y

/-- The inverse of the derivative of the chart. -/
abbrev chartCalc_Di (Φ : E → M) (y : E) : TangentSpace (𝓡 3) (Φ y) →L[ℝ] E :=
  (mfderiv (𝓡 3) (𝓡 3) Φ y).inverse

/-- The vector field on the manifold that is the constant field `v` in the chart. -/
def chartCalc_e (ρ : ℝ) (Φ : E → M) (v : E) : VF M :=
  VectorField.mpullback (𝓡 3) 𝓘(ℝ, E) (chartCalc_inv ρ Φ) (volume_cst v)

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem chartCalc_D_Di (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (v : TangentSpace (𝓡 3) (Φ y)) : chartCalc_D Φ y (chartCalc_Di Φ y v) = v :=
  (h.invertible y hy).self_apply_inverse v

theorem chartCalc_Di_D (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (v : E) :
    chartCalc_Di Φ y (chartCalc_D Φ y v) = v :=
  (h.invertible y hy).inverse_apply_self v

theorem chartCalc_metric (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (v w : E) :
    ⟪chartCalc_D Φ y v, chartCalc_D Φ y w⟫_ℝ = ℓ ^ 2 * ⟪G y v, w⟫_ℝ := h.metric y hy v w

theorem chartCalc_e_apply (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (v : E) :
    chartCalc_e ρ Φ v (Φ y) = chartCalc_D Φ y v := by
  have hinv := chartCalc_inv_invertible h hy
  rw [chartCalc_e, VectorField.mpullback_apply]
  apply hinv.injective
  exact (hinv.self_apply_inverse _).trans (chartCalc_inv_deriv h hy v).symm

theorem chartCalc_e_smoothAt (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (v : E) :
    smooth_At (chartCalc_e ρ Φ v) (Φ y) :=
  ContMDiffAt.mpullback_vectorField_preimage (volume_const_smooth _ _)
    (chartCalc_inv_smoothAt h hy) (chartCalc_inv_invertible h hy) (by simp)

theorem chartCalc_e_diffAt (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (v : E) :
    volume_DiffAt (chartCalc_e ρ Φ v) (Φ y) := smooth_at_mdiff (chartCalc_e_smoothAt h hy v)

theorem chartCalc_e_bracket (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (v w : E) :
    VectorField.mlieBracket (𝓡 3) (chartCalc_e ρ Φ v) (chartCalc_e ρ Φ w) (Φ y) = 0 := by
  have : IsManifold (𝓡 3) (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have h1 := VectorField.mpullback_mlieBracket (I := 𝓡 3) (I' := 𝓘(ℝ, E)) (n := ∞)
    (f := chartCalc_inv ρ Φ) (x₀ := Φ y)
    ((volume_const_smooth v _).mdifferentiableAt (by simp))
    ((volume_const_smooth w _).mdifferentiableAt (by simp))
    (chartCalc_inv_smoothAt h hy) (by simp)
  rw [chartCalc_e, chartCalc_e, ← h1, VectorField.mpullback_apply]
  have h0 : VectorField.mlieBracket 𝓘(ℝ, E) (volume_cst v) (volume_cst w)
      (chartCalc_inv ρ Φ (Φ y)) = 0 := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change (fderivWithin ℝ (fun _ : E => w) univ (chartCalc_inv ρ Φ (Φ y)) v : E)
      - fderivWithin ℝ (fun _ : E => v) univ (chartCalc_inv ρ Φ (Φ y)) w = 0
    simp only [fderivWithin_const_apply, zero_apply, sub_zero]
  rw [h0]
  exact map_zero _

/-- The derivative in the chart of a function on the manifold. -/
theorem chartCalc_fderiv_comp (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    {F : M → ℝ} (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F (Φ y)) (v : E) :
    fderiv ℝ (fun z => F (Φ z)) y v = mvfderiv (𝓡 3) F (Φ y) (chartCalc_D Φ y v) := by
  have h1 := mvfderiv_comp_apply y hF (chartCalc_mdiffAt h hy) v
  rw [mvfderiv_eq_fderiv] at h1
  exact h1

/-- The connection in the coordinate frame is symmetric. -/
theorem chartCalc_symm (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (v w : E) :
    nabla (chartCalc_e ρ Φ v) (Φ y) (chartCalc_D Φ y w)
      = nabla (chartCalc_e ρ Φ w) (Φ y) (chartCalc_D Φ y v) := by
  have h1 := volume_torsion (chartCalc_e_diffAt h hy w) (chartCalc_e_diffAt h hy v)
  rw [chartCalc_e_bracket h hy, chartCalc_e_apply h hy, chartCalc_e_apply h hy] at h1
  exact sub_eq_zero.1 h1

theorem chartCalc_G_diffAt (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    DifferentiableAt ℝ G y :=
  (h.smooth_G.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)

/-- The derivative of the coefficients of the metric. -/
theorem chartCalc_metric_deriv (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (v w k : E) :
    ℓ ^ 2 * ⟪fderiv ℝ G y k v, w⟫_ℝ
      = ⟪nabla (chartCalc_e ρ Φ v) (Φ y) (chartCalc_D Φ y k), chartCalc_D Φ y w⟫_ℝ
        + ⟪chartCalc_D Φ y v, nabla (chartCalc_e ρ Φ w) (Φ y) (chartCalc_D Φ y k)⟫_ℝ := by
  have h1 : (fun z => (fun x => ⟪chartCalc_e ρ Φ v x, chartCalc_e ρ Φ w x⟫_ℝ) (Φ z))
      =ᶠ[𝓝 y] fun z => ℓ ^ 2 * ⟪G z v, w⟫_ℝ := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    simp only [chartCalc_e_apply h hz]
    exact h.metric z hz v w
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun x => ⟪chartCalc_e ρ Φ v x, chartCalc_e ρ Φ w x⟫_ℝ) (Φ y) :=
    MDifferentiableAt.inner_bundle (chartCalc_e_diffAt h hy v) (chartCalc_e_diffAt h hy w)
  have h3 := chartCalc_fderiv_comp h hy h2 k
  rw [h1.fderiv_eq, volume_metric (chartCalc_e_diffAt h hy v) (chartCalc_e_diffAt h hy w),
    chartCalc_e_apply h hy, chartCalc_e_apply h hy] at h3
  rw [← h3]
  have h4 : HasFDerivAt (fun z => ℓ ^ 2 * ⟪G z v, w⟫_ℝ)
      ((ℓ ^ 2) • ((innerSL ℝ w).comp
        ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ G y)))) y := by
    have h5 := (((innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E v)).hasFDerivAt.comp y
      (chartCalc_G_diffAt h hy).hasFDerivAt).const_mul (ℓ ^ 2)
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [real_inner_comm]
  rw [h4.fderiv]
  simp [real_inner_comm]

/-- The Christoffel symbols by the formula of Koszul. -/
theorem chartCalc_koszul (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (v w z : E) :
    2 * ⟪nabla (chartCalc_e ρ Φ v) (Φ y) (chartCalc_D Φ y w), chartCalc_D Φ y z⟫_ℝ
      = ℓ ^ 2 * (⟪fderiv ℝ G y w v, z⟫_ℝ + ⟪fderiv ℝ G y v w, z⟫_ℝ
        - ⟪fderiv ℝ G y z v, w⟫_ℝ) := by
  have h1 := chartCalc_metric_deriv h hy v z w
  have h2 := chartCalc_metric_deriv h hy w z v
  have h3 := chartCalc_metric_deriv h hy v w z
  rw [chartCalc_symm h hy z w] at h1
  rw [chartCalc_symm h hy z v, chartCalc_symm h hy w v] at h2
  have h4 := real_inner_comm (chartCalc_D Φ y w)
    (nabla (chartCalc_e ρ Φ v) (Φ y) (chartCalc_D Φ y z))
  linarith

end ClosedNS
