-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Model
public import ClosedNS.LevelSource.Calc

/-!
# The linearized source at one point

The source of the equation linearized about a field `a` is, at one point of the chart, a linear
function of the value and the derivative of the other field. Its bound and its linearity.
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

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem chartSource_mat_diffAt (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    DifferentiableAt ℝ (mat G) y :=
  ((sobolev_mat_smooth h).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)

/-- The size of the metric matrix over the density, and of its derivative. -/
theorem chartSource_mat_bound (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    ‖mat G y‖ ≤ 5 / 2 ∧ ‖fderiv ℝ (mat G) y‖ ≤ 17 * (A * ℓ) := by
  have hκ : 0 < A * ℓ := mul_pos h.const_pos h.scale_pos
  have hd := chartCalc_dens_pos h hy
  have hdi : (dens G y)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hd (by norm_num)]
    linarith [((chart_dens h).2 y hy).1]
  have hdi0 : 0 < (dens G y)⁻¹ := inv_pos.2 hd
  have hG : ‖G y‖ ≤ 5 / 4 := by
    have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h2 := norm_add_le (G y - 1) 1
    rw [sub_add_cancel] at h2
    linarith [h.small y hy]
  constructor
  · rw [mat, norm_smul, Real.norm_of_nonneg hdi0.le]
    calc _ ≤ 2 * (5 / 4 : ℝ) := by gcongr
      _ = _ := by norm_num
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_
    have h1 := chartCalc_dens_deriv_le h hy k
    have h2 := (hasDerivAt_inv hd.ne').comp_hasFDerivAt y (chartCalc_dens_diffAt h hy).hasFDerivAt
    have h3 : fderiv ℝ (mat G) y = _ := (h2.smul (chartCalc_G_diffAt h hy).hasFDerivAt).fderiv
    have h4 : fderiv ℝ (mat G) y k = (dens G y)⁻¹ • fderiv ℝ G y k
        + (-(dens G y ^ 2)⁻¹ * fderiv ℝ (dens G) y k) • G y := by
      rw [h3]
      rfl
    have h5 : ‖(dens G y)⁻¹ • fderiv ℝ G y k‖ ≤ 2 * (A * ℓ * ‖k‖) := by
      rw [norm_smul, Real.norm_of_nonneg hdi0.le]
      gcongr
      exact (fderiv ℝ G y).le_of_opNorm_le (h.deriv_one y hy) k
    have h6 : ‖(-(dens G y ^ 2)⁻¹ * fderiv ℝ (dens G) y k) • G y‖
        ≤ 12 * (A * ℓ) * ‖k‖ * (5 / 4) := by
      rw [norm_smul, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      refine mul_le_mul ?_ hG (norm_nonneg _) (by positivity)
      calc _ ≤ (dens G y ^ 2)⁻¹ * (dens G y * (6 * (A * ℓ) * ‖k‖)) := by gcongr
        _ = (dens G y)⁻¹ * (6 * (A * ℓ) * ‖k‖) := by field_simp
        _ ≤ 2 * (6 * (A * ℓ) * ‖k‖) := by gcongr
        _ = _ := by ring
    rw [h4]
    exact (norm_add_le _ _).trans ((add_le_add h5 h6).trans_eq (by ring))

/-- The curl of the dual one-form as a function of the derivative `D` and the value `v`. -/
def chartSource_curlF (G : E → E →L[ℝ] E) (y : E) (D : E →L[ℝ] E) (v : E) : E :=
  Flat.heatPot_curlL (mat G y ∘L D + (fderiv ℝ (mat G) y).flip v)

theorem chartSource_curl_eq (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    {v : E → E} (hv : DifferentiableAt ℝ v y) :
    chartCurl G v y = chartSource_curlF G y (fderiv ℝ v y) (v y) := by
  rw [chartCurl, Flat.heatPot_curl_eq, chartSource_curlF]
  congr 1
  exact ((chartSource_mat_diffAt h hy).hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv

theorem chartSource_curlF_bound (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (D : E →L[ℝ] E) (v : E) : ‖chartSource_curlF G y D v‖
      ≤ ‖Flat.heatPot_curlL‖ * (17 * (‖D‖ + A * ℓ * ‖v‖)) := by
  obtain ⟨h1, h2⟩ := chartSource_mat_bound h hy
  have hκ : 0 < A * ℓ := mul_pos h.const_pos h.scale_pos
  refine (Flat.heatPot_curlL.le_opNorm _).trans ?_
  gcongr
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖mat G y ∘L D‖ ≤ 5 / 2 * ‖D‖ :=
    ((mat G y).opNorm_comp_le D).trans (by gcongr)
  have h4 : ‖(fderiv ℝ (mat G) y).flip v‖ ≤ 17 * (A * ℓ) * ‖v‖ := by
    refine ((fderiv ℝ (mat G) y).flip.le_opNorm v).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    gcongr
  linarith [norm_nonneg D]

theorem chartSource_curlF_add (G : E → E →L[ℝ] E) (y : E) (D D' : E →L[ℝ] E) (v v' : E) :
    chartSource_curlF G y (D + D') (v + v')
      = chartSource_curlF G y D v + chartSource_curlF G y D' v' := by
  rw [chartSource_curlF, chartSource_curlF, chartSource_curlF, ← map_add]
  congr 1
  rw [ContinuousLinearMap.comp_add, map_add]
  abel

theorem chartSource_curlF_smul (G : E → E →L[ℝ] E) (y : E) (r : ℝ) (D : E →L[ℝ] E) (v : E) :
    chartSource_curlF G y (r • D) (r • v) = r • chartSource_curlF G y D v := by
  rw [chartSource_curlF, chartSource_curlF, ← map_smul, ContinuousLinearMap.comp_smul, map_smul,
    smul_add]

/-- The gradient of an inner product as a function of the values and the derivatives. -/
def chartSource_gradF (Da : E →L[ℝ] E) (a : E) (D : E →L[ℝ] E) (v : E) : E :=
  Flat.heatPot_gradL (innerSL ℝ a ∘L D + innerSL ℝ v ∘L Da)

theorem chartSource_grad_eq {a v : E → E} {y : E} (ha : DifferentiableAt ℝ a y)
    (hv : DifferentiableAt ℝ v y) :
    Flat.heatPot_gradS (fun z => ⟪a z, v z⟫_ℝ) y
      = chartSource_gradF (fderiv ℝ a y) (a y) (fderiv ℝ v y) (v y) := by
  rw [Flat.heatPot_gradS_eq, chartSource_gradF]
  congr 1
  refine ContinuousLinearMap.ext fun w => ?_
  rw [fderiv_inner_apply ℝ ha hv]
  simp [real_inner_comm]

theorem chartSource_gradF_bound (Da : E →L[ℝ] E) (a : E) (D : E →L[ℝ] E) (v : E) :
    ‖chartSource_gradF Da a D v‖
      ≤ ‖Flat.heatPot_gradL‖ * (‖a‖ * ‖D‖ + ‖v‖ * ‖Da‖) := by
  refine (Flat.heatPot_gradL.le_opNorm _).trans ?_
  gcongr
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])

theorem chartSource_gradF_add (Da : E →L[ℝ] E) (a : E) (D D' : E →L[ℝ] E) (v v' : E) :
    chartSource_gradF Da a (D + D') (v + v')
      = chartSource_gradF Da a D v + chartSource_gradF Da a D' v' := by
  rw [chartSource_gradF, chartSource_gradF, chartSource_gradF, ← map_add]
  congr 1
  rw [ContinuousLinearMap.comp_add, map_add, ContinuousLinearMap.add_comp]
  abel

theorem chartSource_gradF_smul (Da : E →L[ℝ] E) (a : E) (r : ℝ) (D : E →L[ℝ] E) (v : E) :
    chartSource_gradF Da a (r • D) (r • v) = r • chartSource_gradF Da a D v := by
  rw [chartSource_gradF, chartSource_gradF, ← map_smul, ContinuousLinearMap.comp_smul, map_smul,
    ContinuousLinearMap.smul_comp, smul_add]

/-- The linearized source as a function of the derivative and the value of the second field. -/
def chartSource_L (G : E → E →L[ℝ] E) (a : E → E) (y : E) (D : E →L[ℝ] E) (v : E) : E :=
  - ((dens G y)⁻¹ • (cross (chartCurl G a y) v + cross (chartSource_curlF G y D v) (a y)))
    - chartSource_gradF (fderiv ℝ a y) (a y) D v

theorem chartSource_L_add (G : E → E →L[ℝ] E) (a : E → E) (y : E) (D D' : E →L[ℝ] E) (v v' : E) :
    chartSource_L G a y (D + D') (v + v') = chartSource_L G a y D v + chartSource_L G a y D' v' := by
  simp only [chartSource_L, chartSource_curlF_add, chartSource_gradF_add,
    ← levelSource_cross_apply, map_add, _root_.add_apply]
  module

theorem chartSource_L_smul (G : E → E →L[ℝ] E) (a : E → E) (y : E) (r : ℝ) (D : E →L[ℝ] E)
    (v : E) : chartSource_L G a y (r • D) (r • v) = r • chartSource_L G a y D v := by
  simp only [chartSource_L, chartSource_curlF_smul, chartSource_gradF_smul,
    ← levelSource_cross_apply, map_smul, _root_.smul_apply]
  module

theorem chartSource_cross_norm (v w : E) : ‖cross v w‖ ≤ ‖levelSource_cross‖ * ‖v‖ * ‖w‖ :=
  levelSource_cross.le_opNorm₂ v w

/-- The constant in the pointwise bound of the linearized source. -/
def chartSource_K : ℝ :=
  34 * ‖levelSource_cross‖ * ‖Flat.heatPot_curlL‖ + ‖Flat.heatPot_gradL‖

theorem chartSource_K_nonneg : 0 ≤ chartSource_K := by
  rw [chartSource_K]
  positivity

/-- The pointwise bound of the linearized source. -/
theorem chartSource_L_bound (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    {a : E → E} (ha : DifferentiableAt ℝ a y) (D : E →L[ℝ] E) (v : E) :
    ‖chartSource_L G a y D v‖ ≤ chartSource_K * ((‖fderiv ℝ a y‖ + A * ℓ * ‖a y‖) * ‖v‖
      + (‖D‖ + A * ℓ * ‖v‖) * ‖a y‖) := by
  have hκ : 0 < A * ℓ := mul_pos h.const_pos h.scale_pos
  have hd := chartCalc_dens_pos h hy
  have hdi : (dens G y)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hd (by norm_num)]
    linarith [((chart_dens h).2 y hy).1]
  have h1 := chartSource_curlF_bound h hy (fderiv ℝ a y) (a y)
  rw [← chartSource_curl_eq h hy ha] at h1
  have h2 := chartSource_curlF_bound h hy D v
  have h3 := chartSource_gradF_bound (fderiv ℝ a y) (a y) D v
  set c := ‖levelSource_cross‖ with hc
  set k := ‖Flat.heatPot_curlL‖ with hk
  set g := ‖Flat.heatPot_gradL‖ with hg
  have hc0 : 0 ≤ c := norm_nonneg levelSource_cross
  have hk0 : 0 ≤ k := norm_nonneg Flat.heatPot_curlL
  have hg0 : 0 ≤ g := norm_nonneg Flat.heatPot_gradL
  set P := ‖fderiv ℝ a y‖ + A * ℓ * ‖a y‖ with hP
  set Q := ‖D‖ + A * ℓ * ‖v‖ with hQ
  have hP1 : ‖fderiv ℝ a y‖ ≤ P := le_add_of_nonneg_right (by positivity)
  have hQ1 : ‖D‖ ≤ Q := le_add_of_nonneg_right (by positivity)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans hP1
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans hQ1
  have h4 : ‖cross (chartCurl G a y) v‖ ≤ c * (k * (17 * P)) * ‖v‖ :=
    (chartSource_cross_norm _ _).trans (by gcongr)
  have h5 : ‖cross (chartSource_curlF G y D v) (a y)‖ ≤ c * (k * (17 * Q)) * ‖a y‖ :=
    (chartSource_cross_norm _ _).trans (by gcongr)
  have h6 : ‖chartSource_gradF (fderiv ℝ a y) (a y) D v‖ ≤ g * (‖a y‖ * Q + ‖v‖ * P) :=
    h3.trans (by gcongr)
  rw [chartSource_L]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.2 hd).le]
  calc _ ≤ 2 * (c * (k * (17 * P)) * ‖v‖ + c * (k * (17 * Q)) * ‖a y‖)
        + g * (‖a y‖ * Q + ‖v‖ * P) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h4 h5)
    _ = _ := by rw [chartSource_K]; ring

end ClosedNS
