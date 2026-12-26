-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartSource
public import ClosedNS.Flat.ProfileCut
public import ClosedNS.Flat.Pulse.Calc

/-!
# The forms of the equation on a field with support in one chart

The two inner products and the quadratic source, for a field that is moved from the chart to the
manifold, as integrals in the chart.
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

/-- The two-form of a field vanishes where the field vanishes nearby. -/
theorem defect_rot_zero [T2Space M] {u : VF M} (hu : IsSmooth u) {x : M}
    (h : ∀ᶠ y in 𝓝 x, u y = 0) : rot u x = 0 := by
  have h0 : nabla u x = 0 := by
    have h1 := (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv
    have h2 := h1.congr_of_eventuallyEq (x := x) (σ := u) (σ' := 0)
      (hu.mdifferentiableAt (by simp)) (mdifferentiableAt_zeroSection ..) univ_mem h
    rw [nabla, h2]
    exact h1.zero
  have h1 : ContinuousLinearMap.adjoint (0 : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) = 0 :=
    LinearIsometryEquiv.map_zero _
  rw [rot, h0, h1, sub_zero]

theorem defect_cross_eq (v w : E) : cross v w = Flat.cutoff_cross v w := rfl

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem defect_dens_pos (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    0 < dens G y := by
  linarith [((chart_dens h).2 y hy).1]

theorem defect_densInv_smooth (h : IsScaledChart p ℓ ρ A Φ G) :
    ContDiffOn ℝ ∞ (fun y => (dens G y)⁻¹) (ball 0 ρ) :=
  (chart_dens h).1.inv fun _ hy => (defect_dens_pos h hy).ne'

theorem defect_mat_smooth (h : IsScaledChart p ℓ ρ A Φ G) :
    ContDiffOn ℝ ∞ (mat G) (ball 0 ρ) :=
  (defect_densInv_smooth h).smul h.smooth_G

theorem defect_chartCurl_eq (V : E → E) (y : E) :
    chartCurl G V y = Flat.pulse_curlL (fderiv ℝ (fun z => mat G z (V z)) y) := rfl

theorem defect_chartCurl_smooth (h : IsScaledChart p ℓ ρ A Φ G) {V : E → E}
    (hV : ContDiffOn ℝ ∞ V (ball 0 ρ)) : ContDiffOn ℝ ∞ (chartCurl G V) (ball 0 ρ) :=
  Flat.pulse_curlL.contDiff.comp_contDiffOn
    (((defect_mat_smooth h).clm_apply hV).fderiv_of_isOpen isOpen_ball (by simp))

/-- Two fields that agree on the ball have the same curl there. -/
theorem defect_chartCurl_congr {V V' : E → E} (hV : ∀ y ∈ ball (0 : E) ρ, V y = V' y) {y : E}
    (hy : y ∈ ball (0 : E) ρ) : chartCurl G V y = chartCurl G V' y := by
  have : (fun z => mat G z (V z)) =ᶠ[𝓝 y] fun z => mat G z (V' z) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [hV z hz]
  rw [defect_chartCurl_eq, defect_chartCurl_eq, this.fderiv_eq]

theorem defect_chartCurl_zero {V : E → E} {y : E} (hy : y ∉ tsupport V) :
    chartCurl G V y = 0 := by
  have : (fun z => mat G z (V z)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hy] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, map_zero]
  rw [defect_chartCurl_eq, this.fderiv_eq]
  simp

section

variable [T2Space M] {V : E → E}

theorem defect_push_smooth (h : IsScaledChart p ℓ ρ A Φ G) (hV : Flat.IsTestField (ball 0 ρ) V) :
    IsSmooth (push ℓ ρ Φ G V) := (chart_push h hV.smooth hV.compact hV.support).1

theorem defect_push_off (h : IsScaledChart p ℓ ρ A Φ G) (hV : Flat.IsTestField (ball 0 ρ) V)
    {x : M} (hx : x ∉ Φ '' tsupport V) : push ℓ ρ Φ G V x = 0 :=
  (chart_push h hV.smooth hV.compact hV.support).2.1 x hx

theorem defect_hat_push (h : IsScaledChart p ℓ ρ A Φ G) (hV : Flat.IsTestField (ball 0 ρ) V)
    {y : E} (hy : y ∈ ball 0 ρ) : hat ℓ Φ G (push ℓ ρ Φ G V) y = V y :=
  (chart_push h hV.smooth hV.compact hV.support).2.2.1 y hy

theorem defect_rot_push_off (h : IsScaledChart p ℓ ρ A Φ G)
    (hV : Flat.IsTestField (ball 0 ρ) V) {x : M} (hx : x ∉ Φ '' tsupport V) :
    rot (push ℓ ρ Φ G V) x = 0 := by
  have hclosed : IsClosed (Φ '' tsupport V) :=
    (IsCompact.image_of_continuousOn hV.compact (h.smooth.continuousOn.mono hV.support)).isClosed
  refine defect_rot_zero (defect_push_smooth h hV) ?_
  filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with z hz
  exact defect_push_off h hV hz

end

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] {V : E → E}

/-- An integral over the manifold of a function that is known in the chart. -/
theorem defect_integral (h : IsScaledChart p ℓ ρ A Φ G) {f : M → ℝ} {g : E → ℝ}
    (hg : ContinuousOn g (ball 0 ρ)) (hfg : ∀ y ∈ ball (0 : E) ρ, f (Φ y) = g y) {K : Set E}
    (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (h0 : ∀ x, x ∉ Φ '' K → f x = 0) :
    ∫ x, f x ∂(vol M) = ℓ ^ 3 * ∫ y in ball (0 : E) ρ, g y * dens G y := by
  have hclosed : IsClosed (Φ '' K) :=
    (hK.image_of_continuousOn (h.smooth.continuousOn.mono hKρ)).isClosed
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ Φ '' K
    · obtain ⟨y, hy, rfl⟩ := hx
      have hy' := hKρ hy
      intro U hU
      rw [hfg y hy'] at hU
      have h1 := (hg.continuousAt (isOpen_ball.mem_nhds hy')) hU
      obtain ⟨W, hW, hWo, hyW⟩ := _root_.mem_nhds_iff.1 (inter_mem h1 (isOpen_ball.mem_nhds hy'))
      refine mem_map.2 (mem_of_superset ((h.isOpen_image W (fun z hz => (hW hz).2) hWo).mem_nhds
        ⟨y, hyW, rfl⟩) ?_)
      rintro _ ⟨z, hz, rfl⟩
      change f (Φ z) ∈ U
      rw [hfg z (hW hz).2]
      exact (hW hz).1
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with z hz
      exact (h0 z hz).symm
  rw [chart_integral h hcont.measurable fun x hx => h0 x fun hx' => hx (image_mono hKρ hx')]
  congr 1
  exact setIntegral_congr_fun (s := ball (0 : E) ρ) measurableSet_ball fun y hy => by simp only [hfg y hy]

omit [CompactSpace M] in
theorem defect_push_sol (h : IsScaledChart p ℓ ρ A Φ G) (hV : Flat.IsTestField (ball 0 ρ) V) :
    push ℓ ρ Φ G V ∈ Sol M :=
  ⟨defect_push_smooth h hV, (chart_push h hV.smooth hV.compact hV.support).2.2.2 hV.div_free⟩

/-- The inner product of `L²` with a field in the chart. -/
theorem defect_l2In (h : IsScaledChart p ℓ ρ A Φ G) (hV : Flat.IsTestField (ball 0 ρ) V)
    {φ : VF M} (hφ : IsSmooth φ) : l2In (push ℓ ρ Φ G V) φ
      = ℓ ^ 2 * ∫ y in ball (0 : E) ρ, ⟪mat G y (V y), hat ℓ Φ G φ y⟫_ℝ := by
  have hℓ := h.scale_pos
  rw [l2In, defect_integral h
    (g := fun y => ℓ⁻¹ * (dens G y)⁻¹ * ⟪mat G y (V y), hat ℓ Φ G φ y⟫_ℝ) ?_ ?_ hV.compact
    hV.support fun x hx => by rw [defect_push_off h hV hx, inner_zero_left]]
  · rw [show ℓ ^ 2 = ℓ ^ 3 * ℓ⁻¹ by field_simp, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (s := ball (0 : E) ρ) measurableSet_ball fun y hy => ?_
    have := (defect_dens_pos h hy).ne'
    field_simp
  · exact (continuousOn_const.mul (defect_densInv_smooth h).continuousOn).mul
      (ContinuousOn.inner (𝕜 := ℝ)
        ((defect_mat_smooth h).continuousOn.clm_apply hV.smooth.continuous.continuousOn)
        (chart_hat_smooth h hφ).continuousOn)
  · intro y hy
    rw [chart_inner h _ _ hy, defect_hat_push h hV hy]

/-- The form of the two-forms with a field in the chart. -/
theorem defect_rotIn (h : IsScaledChart p ℓ ρ A Φ G) (hV : Flat.IsTestField (ball 0 ρ) V)
    {φ : VF M} (hφ : IsSmooth φ) :
    ∫ x, twoInner (rot (push ℓ ρ Φ G V) x) (rot φ x) ∂(vol M)
      = ∫ y in ball (0 : E) ρ,
          ⟪mat G y (chartCurl G V y), chartCurl G (hat ℓ Φ G φ) y⟫_ℝ := by
  have hℓ := h.scale_pos
  rw [defect_integral h (g := fun y => ℓ⁻¹ ^ 3 * (dens G y)⁻¹ *
    ⟪mat G y (chartCurl G V y), chartCurl G (hat ℓ Φ G φ) y⟫_ℝ) ?_ ?_ hV.compact
    hV.support fun x hx => by simp [twoInner, defect_rot_push_off h hV hx]]
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun (s := ball (0 : E) ρ) measurableSet_ball fun y hy => ?_
    have := (defect_dens_pos h hy).ne'
    field_simp
  · exact (continuousOn_const.mul (defect_densInv_smooth h).continuousOn).mul
      (ContinuousOn.inner (𝕜 := ℝ) ((defect_mat_smooth h).continuousOn.clm_apply
        (defect_chartCurl_smooth h hV.smooth.contDiffOn).continuousOn)
        (defect_chartCurl_smooth h (chart_hat_smooth h hφ)).continuousOn)
  · intro y hy
    rw [chart_twoInner h (defect_push_smooth h hV) hφ hy,
      defect_chartCurl_congr (fun z hz => defect_hat_push h hV hz) hy]

/-- The quadratic source of a field in the chart. -/
theorem defect_sourceIn (h : IsScaledChart p ℓ ρ A Φ G) (hV : Flat.IsTestField (ball 0 ρ) V)
    {φ : VF M} (hφ : IsSmooth φ) :
    ∫ x, ⟪rot (push ℓ ρ Φ G V) x (push ℓ ρ Φ G V x), φ x⟫_ℝ ∂(vol M)
      = ℓ ^ (1 / 2 : ℝ) * ∫ y in ball (0 : E) ρ, (dens G y)⁻¹ *
          ⟪cross (chartCurl G V y) (V y), hat ℓ Φ G φ y⟫_ℝ := by
  have hℓ := h.scale_pos
  rw [defect_integral h (g := fun y => ℓ ^ (-(5 / 2) : ℝ) * (dens G y)⁻¹ ^ 2 *
    ⟪cross (chartCurl G V y) (V y), hat ℓ Φ G φ y⟫_ℝ) ?_ ?_ hV.compact
    hV.support fun x hx => by rw [defect_push_off h hV hx, map_zero, inner_zero_left]]
  · have he : ℓ ^ (1 / 2 : ℝ) = ℓ ^ 3 * ℓ ^ (-(5 / 2) : ℝ) := by
      rw [← Real.rpow_natCast ℓ 3, ← Real.rpow_add hℓ]; norm_num
    rw [he, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (s := ball (0 : E) ρ) measurableSet_ball fun y hy => ?_
    have := (defect_dens_pos h hy).ne'
    field_simp
  · refine (continuousOn_const.mul ((defect_densInv_smooth h).continuousOn.pow 2)).mul
      (ContinuousOn.inner (𝕜 := ℝ) ?_ (chart_hat_smooth h hφ).continuousOn)
    exact (Flat.cutoff_cross.continuous.comp_continuousOn
      (defect_chartCurl_smooth h hV.smooth.contDiffOn).continuousOn).clm_apply
      hV.smooth.continuous.continuousOn
  · intro y hy
    rw [chart_rot h (defect_push_smooth h hV) _ _ hy, defect_hat_push h hV hy,
      defect_chartCurl_congr (fun z hz => defect_hat_push h hV hz) hy]

end ClosedNS
