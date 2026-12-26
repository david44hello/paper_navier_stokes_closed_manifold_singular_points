-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelSource.Calc
public import ClosedNS.Energy

/-!
# The operator `d* d + 1` in a chart

In a chart `d* d` is the square of `chartCurl`, up to the scale. The proof tests with fields that
have compact support in the chart.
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

/-- The two-form of a field is skew. -/
theorem levelSource_rot_skew (u : VF M) (x : M) (v w : TangentSpace (𝓡 3) x) :
    ⟪rot u x v, w⟫_ℝ = - ⟪v, rot u x w⟫_ℝ := by
  simp only [rot, _root_.sub_apply, inner_sub_left, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

variable [CompactSpace M] [T2Space M]

theorem levelSource_twoInner_continuous {F φ : VF M} (hF : IsSmooth F) (hφ : IsSmooth φ) :
    Continuous fun x => twoInner (rot F x) (rot φ x) := by
  have hB := rot_smooth hF
  have h1 : (fun x => twoInner (rot F x) (rot φ x))
      = fun x => ⟪codiff (rot F) x, φ x⟫_ℝ - divg (fun y => rot F y (φ y)) x := by
    funext x
    rw [volume_divg_endo hB (levelSource_rot_skew F) hφ x, twoInner]
    ring
  have hc : Continuous fun x => ⟪codiff (rot F) x, φ x⟫_ℝ :=
    (ContMDiff.inner_bundle (E := fun x : M => TangentSpace (𝓡 3) x)
      (codiff_smooth hB) hφ).continuous
  rw [h1]
  exact hc.sub (divg_smooth (hB φ hφ)).continuous

theorem levelSource_inner_continuous {F φ : VF M} (hF : IsSmooth F) (hφ : IsSmooth φ) :
    Continuous fun x => ⟪F x, φ x⟫_ℝ :=
  (ContMDiff.inner_bundle (E := fun x : M => TangentSpace (𝓡 3) x) hF hφ).continuous

theorem levelSource_chartCurl_smooth (h : IsScaledChart p ℓ ρ A Φ G) {v : E → E}
    (hv : ContDiffOn ℝ ∞ v (ball 0 ρ)) : ContDiffOn ℝ ∞ (chartCurl G v) (ball 0 ρ) :=
  levelSource_curl_smoothOn isOpen_ball ((levelSource_mat_smooth h).clm_apply hv)

variable [MeasurableSpace M] [BorelSpace M]

/-- The weak form of the operator in a chart. -/
theorem levelSource_weak (h : IsScaledChart p ℓ ρ A Φ G) {F : VF M} (hF : IsSmooth F) {V : E → E}
    (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) (hs : tsupport V ⊆ ball 0 ρ) :
    ∫ y, ⟪mat G y (hat ℓ Φ G (codiff (rot F)) y), V y⟫_ℝ
      = ℓ⁻¹ ^ 2 * ∫ y, ⟪mat G y (chartCurl G (chartCurl G (hat ℓ Φ G F)) y), V y⟫_ℝ := by
  have hl := h.scale_pos
  obtain ⟨hφ, hφ0, hφh, -⟩ := chart_push h hV hc hs
  set φ := push ℓ ρ Φ G V with hφd
  have hB := rot_smooth hF
  have hsub : Φ '' tsupport V ⊆ Φ '' ball 0 ρ := image_mono hs
  have h1 := integral_codiff hB (levelSource_rot_skew F) hφ
  rw [chart_integral h (levelSource_inner_continuous (codiff_smooth hB) hφ).measurable
      (fun x hx => by rw [hφ0 x fun h' => hx (hsub h'), inner_zero_right]),
    chart_integral h (levelSource_twoInner_continuous hF hφ).measurable (fun x hx => ?_)] at h1
  swap
  · have hcl : IsClosed (Φ '' tsupport V) :=
      (hc.isCompact.image_of_continuousOn (h.smooth.continuousOn.mono hs)).isClosed
    have hev : ∀ᶠ z in 𝓝 x, φ z = (fun _ => 0 : VF M) z := by
      filter_upwards [hcl.isOpen_compl.mem_nhds fun h' => hx (hsub h')] with z hz using hφ0 z hz
    have h2 : nabla φ x = 0 := by
      rw [smooth_nabla_congr (hφ x) hev]
      exact volume_nabla_zero x
    simp [twoInner, rot, h2]
  have h2 := mul_left_cancel₀ (pow_pos hl 3).ne' h1
  have e1 : ∀ y ∈ ball (0 : E) ρ, ⟪codiff (rot F) (Φ y), φ (Φ y)⟫_ℝ * dens G y
      = ℓ⁻¹ * ⟪mat G y (hat ℓ Φ G (codiff (rot F)) y), V y⟫_ℝ := by
    intro y hy
    have hd := levelSource_dens_pos h hy
    rw [chart_inner h _ _ hy, hφh y hy]
    field_simp
  have hYs : ∀ y, y ∉ tsupport V → mat G y (V y) = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, map_zero]
  have hY : ContDiff ℝ ∞ fun y => mat G y (V y) :=
    levelSource_contDiff_of isOpen_ball (isClosed_tsupport V) hs
      ((levelSource_mat_smooth h).clm_apply hV.contDiffOn) hYs
  have hYt : tsupport (fun y => mat G y (V y)) ⊆ tsupport V :=
    closure_minimal (fun y hy => by_contra fun h' => hy (hYs y h')) (isClosed_tsupport V)
  have hYc : HasCompactSupport fun y => mat G y (V y) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hYt
  have e2 : ∀ y ∈ ball (0 : E) ρ, twoInner (rot F (Φ y)) (rot φ (Φ y)) * dens G y
      = ℓ⁻¹ ^ 3 * ⟪mat G y (chartCurl G (hat ℓ Φ G F) y), Flat.curl (fun z => mat G z (V z)) y⟫_ℝ := by
    intro y hy
    have hd := levelSource_dens_pos h hy
    have h3 : chartCurl G (hat ℓ Φ G φ) y = Flat.curl (fun z => mat G z (V z)) y := by
      refine levelSource_curl_congr ?_
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [hφh z hz]
    rw [chart_twoInner h hF hφ hy, h3]
    field_simp
  rw [setIntegral_congr_fun measurableSet_ball e1, setIntegral_congr_fun measurableSet_ball e2,
    integral_const_mul, integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
    at h2
  rotate_left
  · intro y hy
    rw [levelSource_curl_zero fun h' => hy (hs (hYt h')), inner_zero_right]
  · intro y hy
    rw [image_eq_zero_of_notMem_tsupport fun h' => hy (hs h'), inner_zero_right]
  have hcF := levelSource_chartCurl_smooth h (chart_hat_smooth h hF)
  rw [← levelSource_curl_parts_on isOpen_ball ((levelSource_mat_smooth h).clm_apply hcF) hY hYc
    (hYt.trans hs)] at h2
  have e3 : ∀ y, ⟪Flat.curl (fun z => mat G z (chartCurl G (hat ℓ Φ G F) z)) y, mat G y (V y)⟫_ℝ
      = ⟪mat G y (chartCurl G (chartCurl G (hat ℓ Φ G F)) y), V y⟫_ℝ := by
    intro y
    by_cases hy : y ∈ ball (0 : E) ρ
    · exact (levelSource_mat_symm h hy _ _).symm
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hy (hs h'), map_zero, inner_zero_right,
        inner_zero_right]
  simp only [e3] at h2
  have h4 : ℓ⁻¹ ≠ 0 := inv_ne_zero hl.ne'
  refine mul_left_cancel₀ h4 (h2.trans ?_)
  ring

/-- The operator `d* d` in a chart. -/
theorem levelSource_hat_codiff (h : IsScaledChart p ℓ ρ A Φ G) {F : VF M} (hF : IsSmooth F)
    {y : E} (hy : y ∈ ball 0 ρ) : hat ℓ Φ G (codiff (rot F)) y
      = ℓ⁻¹ ^ 2 • chartCurl G (chartCurl G (hat ℓ Φ G F)) y := by
  have s1 : ContDiffOn ℝ ∞ (hat ℓ Φ G (codiff (rot F))) (ball 0 ρ) :=
    chart_hat_smooth h (codiff_smooth (rot_smooth hF))
  have s2 : ContDiffOn ℝ ∞ (chartCurl G (chartCurl G (hat ℓ Φ G F))) (ball 0 ρ) :=
    levelSource_chartCurl_smooth h (levelSource_chartCurl_smooth h (chart_hat_smooth h hF))
  have s3 := (levelSource_mat_smooth h).clm_apply s1
  have s4 := (levelSource_mat_smooth h).clm_apply s2
  have h1 := levelSource_eq_zero isOpen_ball (s3.sub (s4.const_smul (ℓ⁻¹ ^ 2)))
    (fun V hV hc hs => by
      have hint : ∀ {g : E → E}, ContDiffOn ℝ ∞ g (ball 0 ρ) →
          Integrable (fun y => ⟪g y, V y⟫_ℝ) (volume : Measure E) := by
        intro g hg
        obtain ⟨g', hg', hgg⟩ := levelSource_extend isOpen_ball hc.isCompact hs hg
        have h2 : (fun y => ⟪g y, V y⟫_ℝ) = fun y => ⟪g' y, V y⟫_ℝ := by
          funext y
          by_cases hy : y ∈ tsupport V
          · rw [(hgg y hy).self_of_nhds]
          · rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_right, inner_zero_right]
        rw [h2]
        exact (hg'.continuous.inner hV.continuous).integrable_of_hasCompactSupport
          (hc.mono fun x hx h => hx (by simp only [h, inner_zero_right]))
      simp only [inner_sub_left, real_inner_smul_left]
      rw [integral_sub (hint s3) ((hint s4).const_mul _), integral_const_mul,
        levelSource_weak h hF hV hc hs, sub_self]) y hy
  obtain ⟨T, hT⟩ := levelSource_mat_inv h hy
  have h2 : mat G y (hat ℓ Φ G (codiff (rot F)) y)
      = mat G y (ℓ⁻¹ ^ 2 • chartCurl G (chartCurl G (hat ℓ Φ G F)) y) := by
    rw [map_smul]
    exact sub_eq_zero.1 h1
  rw [← hT] at h2
  exact T.injective h2

end ClosedNS
