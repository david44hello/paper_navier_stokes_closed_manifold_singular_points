-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Elliptic.Bound

/-!
# The form of the full Hodge Laplacian in a chart

The form tested with a field that has its support in the chart.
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
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

section Test

variable {ψ : E → E}

theorem elliptic_divg_zero {φ : VF M} (hφ : IsSmooth φ) {x : M} (h : ∀ᶠ z in 𝓝 x, φ z = 0) :
    divg φ x = 0 := by
  have h0 : volume_DiffAt (0 : VF M) x := volume_diffAt_of_smooth (Sol M).zero_mem.1 x
  rw [volume_divg_congr (volume_diffAt_of_smooth hφ x) h0 (h.mono fun z hz => hz),
    volume_divg_zero]

/-- The square integral pairing with a field that has its support in the chart. -/
theorem elliptic_chart_l2 (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} (hu : IsSmooth u)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball 0 ρ) :
    l2In u (push ℓ ρ Φ G ψ) = ∫ y in ball 0 ρ, ℓ ^ 2 * ⟪mat G y (hat ℓ Φ G u y), ψ y⟫_ℝ := by
  obtain ⟨hφ, hφ0, hφh, -⟩ := chart_push h hψ hc hs
  have hℓ := h.scale_pos
  rw [l2In, chart_integral h (model_inner_cont hu hφ).measurable fun x hx => by
    rw [hφ0 x fun h2 => hx (image_mono hs h2), inner_zero_right], ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
  have h1 : dens G y ≠ 0 := by
    have := ((chart_dens h).2 y hy).1
    linarith
  rw [chart_inner h _ _ hy, hφh y hy]
  field_simp

/-- The form tested with a field that has its support in the chart. -/
theorem elliptic_chart_form (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} (hu : IsSmooth u)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball 0 ρ) :
    elliptic_form u (push ℓ ρ Φ G ψ) = ∫ y in ball 0 ρ,
      Flat.elliptic_sys (ℓ ^ 2) (mat G) (fun z => (dens G z)⁻¹) y (Flat.grad (hat ℓ Φ G u) y)
        (hat ℓ Φ G u y) (Flat.grad ψ y) (ψ y) := by
  obtain ⟨hφ, hφ0, hφh, -⟩ := chart_push h hψ hc hs
  have h3 := elliptic_chart_l2 h hu hψ hc hs
  set φ := push ℓ ρ Φ G ψ with hφdef
  have hℓ := h.scale_pos
  have hdens : ∀ y ∈ ball (0 : E) ρ, dens G y ≠ 0 := fun y hy => by
    have := ((chart_dens h).2 y hy).1
    linarith
  have hcl : IsClosed (Φ '' tsupport ψ) :=
    (hc.isCompact.image_of_continuousOn ((levelChart_continuousOn h).mono hs)).isClosed
  have hev : ∀ x, x ∉ Φ '' ball 0 ρ → ∀ᶠ z in 𝓝 x, φ z = 0 := fun x hx => by
    filter_upwards [hcl.isOpen_compl.mem_nhds fun h2 => hx (image_mono hs h2)] with z hz
    exact hφ0 z hz
  have hnear : ∀ y ∈ ball (0 : E) ρ, hat ℓ Φ G φ =ᶠ[𝓝 y] ψ := fun y hy => by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact hφh z hz
  have h1 : ∫ x, twoInner (rot u x) (rot φ x) ∂(vol M)
      = ∫ y in ball 0 ρ, ⟪mat G y (chartCurl G (hat ℓ Φ G u) y), chartCurl G ψ y⟫_ℝ := by
    rw [chart_integral h (levelChart_twoInner_continuous hu hφ).measurable fun x hx => by
      rw [levelChart_rot_zero hφ (hev x hx)]
      simp [twoInner], ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have h4 := hdens y hy
    have h2 : chartCurl G (hat ℓ Φ G φ) y = chartCurl G ψ y := by
      refine Flat.levelChart_curl_congr ?_
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [hφh z hz]
    rw [chart_twoInner h hu hφ hy, h2]
    field_simp
  have h2 : ∫ x, divg u x * divg φ x ∂(vol M) = ∫ y in ball 0 ρ,
      (dens G y)⁻¹ * (Flat.divg (hat ℓ Φ G u) y * Flat.divg ψ y) := by
    have hcd : Continuous fun x => divg u x * divg φ x :=
      (divg_smooth hu).continuous.mul (divg_smooth hφ).continuous
    rw [chart_integral h hcd.measurable
      fun x hx => by rw [elliptic_divg_zero hφ (hev x hx), mul_zero], ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have h4 := hdens y hy
    have h5 : Flat.divg ψ y = Flat.divg (hat ℓ Φ G φ) y := by
      rw [Flat.divg, Flat.divg, (hnear y hy).fderiv_eq]
    have h6 := chartCalc_scale_sq hℓ
    rw [h5, chart_hat_divg h hu hy, chart_hat_divg h hφ hy, ← h6]
    field_simp
  -- the sum of the integrals
  have hB := levelChart_mat_smooth h
  have hv := chart_hat_smooth h hu
  have hψo : ContDiffOn ℝ ∞ ψ (ball 0 ρ) := hψ.contDiffOn
  have hdv : ∀ {f : E → E}, ContDiffOn ℝ ∞ f (ball 0 ρ) → ContinuousOn (Flat.divg f) (ball 0 ρ) :=
    fun {f} hf => by
      have h4 : Flat.divg f = fun y => Flat.heatPot_divL (fderiv ℝ f y) :=
        funext (Flat.heatPot_divg_eq f)
      rw [h4]
      exact (Flat.levelChart_clm_smooth Flat.heatPot_divL
        (Flat.levelChart_fderiv_smooth isOpen_ball hf)).continuousOn
  have hd0 : ∀ y, y ∉ tsupport ψ → Flat.divg ψ y = 0 := fun y hy => by
    simp [Flat.divg, Flat.elliptic_grad_zero hy]
  have hc0 : ∀ y, y ∉ tsupport ψ → chartCurl G ψ y = 0 := fun y hy => by
    have h4 : (fun z => mat G z (ψ z)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      rw [hz, Pi.zero_apply, map_zero]
    rw [chartCurl, Flat.heatPot_curl_eq, h4.fderiv_eq]
    simp
  have i1 : IntegrableOn (fun y => ⟪mat G y (chartCurl G (hat ℓ Φ G u) y), chartCurl G ψ y⟫_ℝ)
      (ball 0 ρ) := Flat.elliptic_int_on isOpen_ball hc.isCompact hs
    ((levelChart_mat_mul_smooth h (levelChart_chartCurl_smooth h hv)).continuousOn.inner
      (levelChart_chartCurl_smooth h hψo).continuousOn)
    fun y _ hy => by rw [hc0 y hy, inner_zero_right]
  have i2 : IntegrableOn (fun y => (dens G y)⁻¹ * (Flat.divg (hat ℓ Φ G u) y * Flat.divg ψ y))
      (ball 0 ρ) := Flat.elliptic_int_on isOpen_ball hc.isCompact hs
    ((levelChart_dens_inv h).continuousOn.mul ((hdv hv).mul (hdv hψo)))
    fun y _ hy => by rw [hd0 y hy, mul_zero, mul_zero]
  have i3 : IntegrableOn (fun y => ℓ ^ 2 * ⟪mat G y (hat ℓ Φ G u y), ψ y⟫_ℝ)
      (ball 0 ρ) := Flat.elliptic_int_on isOpen_ball hc.isCompact hs
    (continuousOn_const.mul ((levelChart_mat_mul_smooth h hv).continuousOn.inner
      hψ.continuous.continuousOn))
    fun y _ hy => by rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_right, mul_zero]
  obtain ⟨m1, m2⟩ := elliptic_hat_memLp h hu
  obtain ⟨i4, h4⟩ := Flat.elliptic_N_integral m1 m2 (Flat.elliptic_weak_smooth isOpen_ball hv)
    hψ hc hs
  have hsum : ∫ y in ball 0 ρ, Flat.elliptic_sys (ℓ ^ 2) (mat G) (fun z => (dens G z)⁻¹) y
        (Flat.grad (hat ℓ Φ G u) y) (hat ℓ Φ G u y) (Flat.grad ψ y) (ψ y)
      = ∫ y in ball 0 ρ, (((⟪mat G y (chartCurl G (hat ℓ Φ G u) y), chartCurl G ψ y⟫_ℝ
        + (dens G y)⁻¹ * (Flat.divg (hat ℓ Φ G u) y * Flat.divg ψ y))
        + ℓ ^ 2 * ⟪mat G y (hat ℓ Φ G u y), ψ y⟫_ℝ)
        + Flat.elliptic_N (Flat.grad (hat ℓ Φ G u) y) (Flat.grad ψ y)) := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have hd : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E → X},
        ContDiffOn ℝ ∞ f (ball 0 ρ) → DifferentiableAt ℝ f y := fun hf =>
      (hf.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    rw [Flat.elliptic_sys_eq, Flat.elliptic_Tr_grad, Flat.elliptic_Tr_grad, chartCurl, chartCurl,
      Flat.elliptic_curl_mul (hd hB) (hd hv), Flat.elliptic_curl_mul (hd hB) (hd hψo)]
  rw [hsum, Flat.elliptic_integral_four i1 i2 i3 i4, h4, elliptic_form, h1In, h1, h2, h3]
  ring

end Test

end ClosedNS
