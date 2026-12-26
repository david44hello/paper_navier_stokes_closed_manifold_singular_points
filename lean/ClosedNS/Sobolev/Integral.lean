-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Sobolev.Flat
public import ClosedNS.Sobolev.Chart
public import ClosedNS.LevelChart.ChartOp

/-!
# The estimates in one chart

In one chart that is close enough to flat space, the square integral of the covariant derivative
and the integral of the sixth power of a field over the image of the unit ball are controlled by
the integral of the two-form, the divergence and the field over the manifold.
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

theorem sobolev_normSq_continuous {u : VF M} (hu : IsSmooth u) :
    Continuous fun x => ‖u x‖ ^ 2 := by
  have h1 : (fun x => ‖u x‖ ^ 2) = fun x => ⟪u x, u x⟫_ℝ :=
    funext fun x => (real_inner_self_eq_norm_sq _).symm
  rw [h1]
  exact (ContMDiff.inner_bundle (E := fun x : M => TangentSpace (𝓡 3) x) hu hu).continuous

theorem sobolev_enorm_continuous {u : VF M} (hu : IsSmooth u) : Continuous fun x => ‖u x‖ₑ := by
  have h1 : (fun x => ‖u x‖ₑ) = fun x => ENNReal.ofReal √(‖u x‖ ^ 2) := by
    funext x
    rw [Real.sqrt_sq (norm_nonneg _), ofReal_norm]
  rw [h1]
  exact ENNReal.continuous_ofReal.comp (sobolev_normSq_continuous hu).sqrt

theorem sobolev_F_continuous {u : VF M} (hu : IsSmooth u) : Continuous (sobolev_F u) :=
  ((levelChart_twoInner_continuous hu hu).add ((divg_smooth hu).continuous.pow 2)).add
    (sobolev_normSq_continuous hu)

/-- The square of the norm of the covariant derivative is a continuous function. -/
theorem sobolev_nablaSq_continuous {u : VF M} (hu : IsSmooth u) : Continuous (nablaSq u) := by
  have h0 : nablaSq u = fun x =>
      ENNReal.ofReal (∑ i, ⟪nabla u x (frame x i), nabla u x (frame x i)⟫_ℝ) := by
    funext x
    rw [chartCalc_nablaSq_eq]
    simp only [real_inner_self_eq_norm_sq]
  rw [h0]
  refine ENNReal.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun x₀ => ?_)
  obtain ⟨e, he, hb⟩ := smooth_exists_global_frame x₀
  have h2 : smooth_FunAt (fun y => ∑ i, ⟪nabla u y (e i y), nabla u y (e i y)⟫_ℝ) x₀ :=
    contMDiffAt_finsetSum fun i _ => smooth_at_inner (smooth_nabla_at (hu x₀) (he i x₀))
      (smooth_nabla_at (hu x₀) (he i x₀))
  refine ContinuousAt.congr h2.continuousAt ?_
  filter_upwards [hb] with y hy
  obtain ⟨b, hb⟩ := hy
  have h3 := smooth_sum_basis (frame y) b (fun v w => ⟪nabla u y v, nabla u y w⟫_ℝ)
    (fun w => ⟨(innerₛₗ ℝ (nabla u y w)).comp (nabla u y).toLinearMap, fun v => by
      simp [real_inner_comm]⟩)
    (fun v => ⟨(innerₛₗ ℝ (nabla u y v)).comp (nabla u y).toLinearMap, fun _ => rfl⟩)
  simp only [hb] at h3
  exact h3.symm

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E} {s : Set E}

/-- The integral in the chart without the density. -/
theorem sobolev_lintegral_le (h : IsScaledChart p ℓ ρ A Φ G) (hs : MeasurableSet s)
    (hsρ : s ⊆ ball 0 ρ) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in s, f (Φ y) ≤ ENNReal.ofReal (2 * ℓ⁻¹ ^ 3) * ∫⁻ x, f x ∂(vol M) := by
  have hℓ := h.scale_pos
  have h3 : ∫⁻ y in s, f (Φ y)
      ≤ ENNReal.ofReal 2 * ∫⁻ y in s, f (Φ y) * ENNReal.ofReal (dens G y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hs fun y hy => ?_
    have h4 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 * ENNReal.ofReal (dens G y) := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [((chart_dens h).2 y (hsρ hy)).1]
    calc f (Φ y) = f (Φ y) * 1 := (mul_one _).symm
      _ ≤ f (Φ y) * (ENNReal.ofReal 2 * ENNReal.ofReal (dens G y)) := by gcongr
      _ = _ := by ring
  refine h3.trans ?_
  have h5 : ENNReal.ofReal (2 * ℓ⁻¹ ^ 3) * ENNReal.ofReal (ℓ ^ 3) = ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [← h5, mul_assoc, ← chart_lintegral h hs hsρ hf]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- A function in the chart that is bounded by an integrable function on three-space and a
function on the manifold. -/
theorem sobolev_split (h : IsScaledChart p ℓ ρ A Φ G) (hs : MeasurableSet s)
    (hsρ : s ⊆ ball 0 ρ) {f : M → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {g : E → ℝ}
    (hg : Continuous g) (hgi : Integrable g (volume : Measure E)) (hg0 : ∀ y, 0 ≤ g y) {c : ℝ}
    (hc : 0 ≤ c) {H : E → ℝ≥0∞} (hH : ∀ y ∈ s, H y ≤ ENNReal.ofReal (g y + c * f (Φ y))) :
    ∫⁻ y in s, H y
      ≤ ENNReal.ofReal ((∫ y, g y) + c * (2 * ℓ⁻¹ ^ 3) * ∫ x, f x ∂(vol M)) := by
  have hℓ := h.scale_pos
  have hI : 0 ≤ ∫ x, f x ∂(vol M) := integral_nonneg hf0
  have hJ : 0 ≤ ∫ y, g y := integral_nonneg hg0
  have hfm : Measurable fun x => ENNReal.ofReal (f x) := hf.measurable.ennreal_ofReal
  calc ∫⁻ y in s, H y
      ≤ ∫⁻ y in s, (ENNReal.ofReal (g y) + ENNReal.ofReal c * ENNReal.ofReal (f (Φ y))) := by
        refine setLIntegral_mono' hs fun y hy => (hH y hy).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (hg0 y) (mul_nonneg hc (hf0 _)), ENNReal.ofReal_mul hc]
    _ = (∫⁻ y in s, ENNReal.ofReal (g y))
          + ENNReal.ofReal c * ∫⁻ y in s, ENNReal.ofReal (f (Φ y)) := by
        rw [lintegral_add_left hg.measurable.ennreal_ofReal,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (∫⁻ y, ENNReal.ofReal (g y)) + ENNReal.ofReal c *
          (ENNReal.ofReal (2 * ℓ⁻¹ ^ 3) * ∫⁻ x, ENNReal.ofReal (f x) ∂(vol M)) := by
        gcongr
        · exact Measure.restrict_le_self
        · exact sobolev_lintegral_le h hs hsρ hfm
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0),
          ← ofReal_integral_eq_lintegral_ofReal (volume_integrable hf) (ae_of_all _ hf0),
          ENNReal.ofReal_add hJ (by positivity),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ℓ⁻¹ ^ 3), ← ENNReal.ofReal_mul hc, mul_assoc c]

variable {χ : M → ℝ}

/-- The derivative of the cut off field is controlled on the manifold. -/
theorem sobolev_chart_grad (h : IsScaledChart p ℓ ρ A Φ G)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ)
    (hm : ∀ y ∈ ball (0 : E) ρ, ‖mat G y - 1‖ ≤ 1 ∧
      ‖Flat.heatPot_curlL‖ * (‖mat G y - 1‖ * 3) ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
      ∫ y, ‖Flat.grad (levelChart_cut ℓ ρ Φ G χ u) y‖ ^ 2 ≤ C * ∫ x, sobolev_F u x ∂(vol M) := by
  obtain ⟨C₁, hC₁, h1⟩ := sobolev_cut_system h hχ hs hm
  have hℓ := h.scale_pos
  refine ⟨2 * (C₁ * (6 * ℓ + 6 * ℓ ^ 3) * (2 * ℓ⁻¹ ^ 3)), by positivity, fun u hu => ?_⟩
  obtain ⟨hws, hwK⟩ := levelChart_cut_mem h hχ hs hu
  set w := levelChart_cut ℓ ρ Φ G χ u with hw
  have hwc : HasCompactSupport w :=
    (levelChart_K_compact h hs).of_isClosed_subset (isClosed_tsupport _) hwK
  obtain ⟨hqi, hq⟩ := sobolev_flat_gaffney hws hwc
  have hgi := sobolev_grad_sq_integrable hws hwc
  have hX : 0 ≤ ∫ y, ‖Flat.grad w y‖ ^ 2 := integral_nonneg fun y => by positivity
  have hI : 0 ≤ ∫ x, sobolev_F u x ∂(vol M) := integral_nonneg (sobolev_F_nonneg u)
  have hout : ∀ y ∉ ball (0 : E) ρ, ‖Flat.curl w y‖ ^ 2 + Flat.divg w y ^ 2 = 0 := by
    intro y hy
    have h2 : w =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h3 =>
      hy (levelChart_K_subset (hwK h3))
    rw [Flat.heatPot_curl_eq, Flat.heatPot_divg_eq, h2.fderiv_eq]
    simp
  have h2 : ENNReal.ofReal (∫ y, ‖Flat.grad w y‖ ^ 2)
      = ∫⁻ y in ball 0 ρ, ENNReal.ofReal (‖Flat.curl w y‖ ^ 2 + Flat.divg w y ^ 2) := by
    rw [← hq, ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ fun y => by positivity),
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ ball (0 : E) ρ
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hout y hy, ENNReal.ofReal_zero]
  have h3 := sobolev_split h measurableSet_ball subset_rfl (sobolev_F_continuous hu)
    (sobolev_F_nonneg u) (g := fun y => 1 / 8 * ‖Flat.grad w y‖ ^ 2)
    (((Flat.flow_continuous_grad hws).norm.pow 2).const_mul _) (hgi.const_mul _)
    (fun y => by positivity) (c := C₁ * (6 * ℓ + 6 * ℓ ^ 3)) (by positivity)
    (H := fun y => ENNReal.ofReal (‖Flat.curl w y‖ ^ 2 + Flat.divg w y ^ 2)) fun y hy => by
      refine ENNReal.ofReal_le_ofReal ((h1 u hu y hy).trans ?_)
      rw [mul_assoc C₁]
      gcongr
      exact sobolev_F_lower h hu hy
  rw [← h2, integral_const_mul] at h3
  have h4 : 0 ≤ C₁ * (6 * ℓ + 6 * ℓ ^ 3) * (2 * ℓ⁻¹ ^ 3) * ∫ x, sobolev_F u x ∂(vol M) := by
    positivity
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  linarith

/-- Both estimates over the image of the unit ball. -/
theorem sobolev_chart_bounds (h : IsScaledChart p ℓ ρ A Φ G) (hρ : 1 ≤ ρ)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ)
    (hone : ∀ x ∈ Φ '' ball 0 1, ∀ᶠ z in 𝓝 x, χ z = 1)
    (hm : ∀ y ∈ ball (0 : E) ρ, ‖mat G y - 1‖ ≤ 1 ∧
      ‖Flat.heatPot_curlL‖ * (‖mat G y - 1‖ * 3) ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
      ∫⁻ x in Φ '' ball 0 1, nablaSq u x ∂(vol M)
        ≤ ENNReal.ofReal (C * ∫ x, sobolev_F u x ∂(vol M)) ∧
      ∫⁻ x in Φ '' ball 0 1, ‖u x‖ₑ ^ 6 ∂(vol M)
        ≤ ENNReal.ofReal (C * (∫ x, sobolev_F u x ∂(vol M)) ^ 3) := by
  obtain ⟨C₀, hC₀, h0⟩ := chart_nablaSq (M := M)
  obtain ⟨C₂, hC₂, h2⟩ := sobolev_chart_grad h hχ hs hm
  obtain ⟨C₃, hC₃, h3⟩ := sobolev_flat_six
  have hℓ := h.scale_pos
  have hA := h.const_pos
  have hb : ball (0 : E) 1 ⊆ ball 0 ρ := ball_subset_ball hρ
  set a := 2 * (C₀ * ℓ⁻¹ ^ 3) with ha
  set c := a * ((A * ℓ) ^ 2 * (6 * ℓ + 6 * ℓ ^ 3)) with hc
  set K₁ := ℓ ^ 3 * (a * C₂ + c * (2 * ℓ⁻¹ ^ 3)) with hK₁
  set K₂ := ℓ ^ 3 * (2 * (5 * ℓ⁻¹) ^ 3 * (C₃ * C₂ ^ 3)) with hK₂
  have ha0 : 0 < a := by positivity
  have hc0 : 0 < c := by positivity
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨K₁ + K₂, by positivity, fun u hu => ?_⟩
  obtain ⟨hws, hwK⟩ := levelChart_cut_mem h hχ hs hu
  have hX := h2 u hu
  set w := levelChart_cut ℓ ρ Φ G χ u with hw
  have hwc : HasCompactSupport w :=
    (levelChart_K_compact h hs).of_isClosed_subset (isClosed_tsupport _) hwK
  have hgi := sobolev_grad_sq_integrable hws hwc
  have hX0 : 0 ≤ ∫ y, ‖Flat.grad w y‖ ^ 2 := integral_nonneg fun y => by positivity
  set I := ∫ x, sobolev_F u x ∂(vol M) with hIdef
  have hI : 0 ≤ I := integral_nonneg (sobolev_F_nonneg u)
  have hwe : ∀ y ∈ ball (0 : E) 1, w =ᶠ[𝓝 y] hat ℓ Φ G u := by
    intro y hy
    filter_upwards [isOpen_ball.mem_nhds (hb hy),
      (levelChart_continuousAt h (hb hy)).eventually (hone (Φ y) ⟨y, hy, rfl⟩)] with z hz hz1
    rw [hw, levelChart_cut_apply hz, levelChart_rest, indicator_of_mem hz, hz1, one_smul]
  constructor
  · rw [chart_lintegral h measurableSet_ball hb (sobolev_nablaSq_continuous hu).measurable]
    have h4 := sobolev_split h measurableSet_ball hb (sobolev_F_continuous hu)
      (sobolev_F_nonneg u) (g := fun y => a * ‖Flat.grad w y‖ ^ 2)
      (((Flat.flow_continuous_grad hws).norm.pow 2).const_mul _) (hgi.const_mul _)
      (fun y => by positivity) hc0.le
      (H := fun y => nablaSq u (Φ y) * ENNReal.ofReal (dens G y)) fun y hy => by
        have h5 := (h0 p ℓ ρ A Φ G h u hu y (hb hy)).1
        have h6 : Flat.grad (hat ℓ Φ G u) y = Flat.grad w y := by
          rw [Flat.grad, Flat.grad, (hwe y hy).fderiv_eq]
        have h7 : ‖hat ℓ Φ G u y‖ ^ 2 ≤ (6 * ℓ + 6 * ℓ ^ 3) * sobolev_F u (Φ y) := by
          refine le_trans ?_ (sobolev_F_lower h hu (hb hy))
          linarith [sq_nonneg ‖chartCurl G (hat ℓ Φ G u) y‖,
            sq_nonneg (Flat.divg (hat ℓ Φ G u) y)]
        have hd := (chart_dens h).2 y (hb hy)
        rw [h6] at h5
        refine (mul_le_mul' h5 (ENNReal.ofReal_le_ofReal hd.2)).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ = a * (‖Flat.grad w y‖ ^ 2 + (A * ℓ) ^ 2 * ‖hat ℓ Φ G u y‖ ^ 2) := by
              rw [ha]; ring
          _ ≤ a * (‖Flat.grad w y‖ ^ 2
              + (A * ℓ) ^ 2 * ((6 * ℓ + 6 * ℓ ^ 3) * sobolev_F u (Φ y))) := by gcongr
          _ = _ := by rw [hc]; ring
    refine (mul_le_mul_right h4 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ ℓ ^ 3 * (a * (C₂ * I) + c * (2 * ℓ⁻¹ ^ 3) * I) := by gcongr
      _ = K₁ * I := by rw [hK₁]; ring
      _ ≤ _ := by gcongr; linarith
  · rw [chart_lintegral h measurableSet_ball hb
      ((sobolev_enorm_continuous hu).measurable.pow_const 6)]
    have h4 : ∫⁻ y in ball 0 1, ‖u (Φ y)‖ₑ ^ 6 * ENNReal.ofReal (dens G y)
        ≤ ENNReal.ofReal (2 * (5 * ℓ⁻¹) ^ 3) * ∫⁻ y, ‖w y‖ₑ ^ 6 := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' measurableSet_ball fun y hy => ?_).trans
        (setLIntegral_le_lintegral (ball 0 1) _)
      have hd := (chart_dens h).2 y (hb hy)
      have hd0 : 0 ≤ dens G y := by linarith [hd.1]
      have h5 := (sobolev_hat_le h u (hb hy)).2
      rw [← (hwe y hy).eq_of_nhds] at h5
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖u (Φ y)‖ ^ 6 * dens G y = (‖u (Φ y)‖ ^ 2) ^ 3 * dens G y := by ring
        _ ≤ (5 * ℓ⁻¹ * ‖w y‖ ^ 2) ^ 3 * 2 := by gcongr; exact hd.2
        _ = _ := by ring
    refine (mul_le_mul_right (h4.trans (mul_le_mul_right (h3 w hws hwc) _)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ ℓ ^ 3 * (2 * (5 * ℓ⁻¹) ^ 3 * (C₃ * (C₂ * I) ^ 3)) := by gcongr
      _ = K₂ * I ^ 3 := by rw [hK₂]; ring
      _ ≤ _ := by gcongr; linarith

end ClosedNS
