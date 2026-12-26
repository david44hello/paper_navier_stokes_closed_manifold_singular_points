-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Sobolev
public import ClosedNS.LevelChart.Powers
public import ClosedNS.LevelChart.Cut
public import ClosedNS.LevelChart.SobCalc
public import ClosedNS.Flat.Flow.Sobolev

/-!
# The bounds of order zero and one in a chart

The square integrals of a field in a chart and of its derivative are bounded by the norms in the
two Hilbert spaces, by the inequality of Gaffney.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The square of the norm of the covariant derivative is a continuous function. -/
theorem levelChart_nablaSq_continuous {u : VF M} (hu : IsSmooth u) :
    Continuous (nablaSq u) := by
  have h0 : ∀ x, nablaSq u x
      = ENNReal.ofReal (∑ i, ⟪nabla u x (frame x i), nabla u x (frame x i)⟫_ℝ) := by
    intro x
    rw [nablaSq, ENNReal.ofReal_sum_of_nonneg fun i _ => real_inner_self_nonneg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_self_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h1 : Continuous fun x => ∑ i, ⟪nabla u x (frame x i), nabla u x (frame x i)⟫_ℝ := by
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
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
  simp_rw [funext h0]
  exact ENNReal.continuous_ofReal.comp h1

theorem levelChart_normSq_continuous {u : VF M} (hu : IsSmooth u) :
    Continuous fun x => ‖u x‖ ^ 2 := by
  have h1 : (fun x => ‖u x‖ ^ 2) = fun x => ⟪u x, u x⟫_ℝ :=
    funext fun x => (real_inner_self_eq_norm_sq _).symm
  rw [h1]
  exact (ContMDiff.inner_bundle (E := fun x : M => TangentSpace (𝓡 3) x) hu hu).continuous

theorem levelChart_enormSq (u : VF M) (x : M) : ‖u x‖ₑ ^ 2 = ENNReal.ofReal (‖u x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem levelChart_l2Sq {u : VF M} (hu : IsSmooth u) : l2Sq u = ENNReal.ofReal (l2In u u) := by
  rw [l2Sq, l2In]
  simp_rw [levelChart_enormSq, real_inner_self_eq_norm_sq]
  exact (ofReal_integral_eq_lintegral_ofReal (volume_integrable (levelChart_normSq_continuous hu))
    (ae_of_all _ fun x => by positivity)).symm

theorem levelChart_twoInner_nonneg (u : VF M) (x : M) : 0 ≤ twoInner (rot u x) (rot u x) :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)

theorem levelChart_fullEnergy (u : Sol M) (hc : Continuous fun x => twoInner (rot u.1 x)
    (rot u.1 x)) : fullEnergy u.1 = h1In u.1 u.1 := by
  rw [fullEnergy, h1In, l2In, ← integral_add (volume_integrable hc)]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [u.2.2 x, real_inner_self_eq_norm_sq]
    ring
  · simp_rw [real_inner_self_eq_norm_sq]
    exact volume_integrable (levelChart_normSq_continuous u.2.1)

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- The integral in the chart without the density. -/
theorem levelChart_lintegral_le (h : IsScaledChart p ℓ ρ A Φ G) {f : M → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ y in ball 0 ρ, f (Φ y)
      ≤ ENNReal.ofReal (2 * ℓ⁻¹ ^ 3) * ∫⁻ x, f x ∂(vol M) := by
  have hℓ := h.scale_pos
  have h1 := chart_lintegral h measurableSet_ball subset_rfl hf
  have h2 : ∫⁻ x in Φ '' ball 0 ρ, f x ∂(vol M) ≤ ∫⁻ x, f x ∂(vol M) :=
    setLIntegral_le_lintegral _ _
  have h3 : ∫⁻ y in ball 0 ρ, f (Φ y)
      ≤ ENNReal.ofReal 2 * ∫⁻ y in ball 0 ρ, f (Φ y) * ENNReal.ofReal (dens G y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
    have h4 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 * ENNReal.ofReal (dens G y) := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [((chart_dens h).2 y hy).1]
    calc f (Φ y) = f (Φ y) * 1 := (mul_one _).symm
      _ ≤ f (Φ y) * (ENNReal.ofReal 2 * ENNReal.ofReal (dens G y)) := by gcongr
      _ = _ := by ring
  refine h3.trans ?_
  have h5 : ENNReal.ofReal (2 * ℓ⁻¹ ^ 3) * ENNReal.ofReal (ℓ ^ 3) = ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [← h5, mul_assoc, ← h1]
  gcongr

theorem levelChart_hat_le (h : IsScaledChart p ℓ ρ A Φ G) (u : VF M) {y : E}
    (hy : y ∈ ball 0 ρ) : ‖hat ℓ Φ G u y‖ ^ 2 ≤ 6 * ℓ * ‖u (Φ y)‖ ^ 2 := by
  have hℓ := h.scale_pos
  have hd := (chart_dens h).2 y hy
  set w := hat ℓ Φ G u y with hw
  have h1 : 3 / 4 * ‖w‖ ^ 2 ≤ ⟪G y w, w⟫_ℝ := by
    have h2 : ⟪G y w, w⟫_ℝ = ‖w‖ ^ 2 + ⟪(G y - 1) w, w⟫_ℝ := by
      rw [show (G y - 1) w = G y w - w from rfl, inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have h3 : |⟪(G y - 1) w, w⟫_ℝ| ≤ 1 / 4 * ‖w‖ * ‖w‖ :=
      (abs_real_inner_le_norm _ _).trans (by
        gcongr
        exact ((G y - 1).le_opNorm w).trans (by gcongr; exact h.small y hy))
    rw [h2]
    nlinarith [(abs_le.1 h3).1]
  have h4 := chart_norm_sq h u hy
  rw [← hw] at h4
  have hd0 : 0 < dens G y := by linarith
  have h5 : ⟪G y w, w⟫_ℝ = ℓ * dens G y ^ 2 * ‖u (Φ y)‖ ^ 2 := by
    rw [h4]
    field_simp
  have h6 : dens G y ^ 2 ≤ 4 := by nlinarith
  have h7 : ℓ * dens G y ^ 2 * ‖u (Φ y)‖ ^ 2 ≤ ℓ * 4 * ‖u (Φ y)‖ ^ 2 := by gcongr
  nlinarith [mul_nonneg hℓ.le (sq_nonneg ‖u (Φ y)‖)]

/-- A bound of the square integral gives a bound of the norm. -/
theorem levelChart_eLpNorm_le {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : AEStronglyMeasurable f (volume : Measure E)) {C : ℝ≥0} {N : ℝ≥0∞}
    (h : ∫⁻ y, ‖f y‖ₑ ^ 2 ≤ (C : ℝ≥0∞) ^ 2 * N ^ 2) : eLpNorm f 2 volume ≤ C * N := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  have h1 : ∀ y, ‖f y‖ₑ ^ (2 : ℝ≥0∞).toReal = ‖f y‖ₑ ^ 2 := fun y => by
    rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast]
    norm_num
  simp_rw [h1]
  calc _ ≤ ((C : ℝ≥0∞) ^ 2 * N ^ 2) ^ (1 / (2 : ℝ≥0∞).toReal) := by gcongr
    _ = _ := by
      rw [← mul_pow, ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

variable {χ : M → ℝ}

/-- The cut off field and its derivative, pointwise. -/
theorem levelChart_cut_bound (h : IsScaledChart p ℓ ρ A Φ G)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : VF M), IsSmooth u → ∀ y ∈ ball (0 : E) ρ,
      ‖levelChart_cut ℓ ρ Φ G χ u y‖ ^ 2 ≤ C * ‖hat ℓ Φ G u y‖ ^ 2 ∧
      ‖fderiv ℝ (levelChart_cut ℓ ρ Φ G χ u) y‖ ^ 2
        ≤ C * (‖Flat.grad (hat ℓ Φ G u) y‖ ^ 2 + ‖hat ℓ Φ G u y‖ ^ 2) := by
  obtain ⟨hrs, hrK⟩ := levelChart_rest_mem h hχ hs
  have hK := levelChart_K_compact h hs
  have hrc : HasCompactSupport (levelChart_rest ρ Φ χ) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hrK
  obtain ⟨C₁, hC₁⟩ := hrs.continuous.bounded_above_of_compact_support hrc
  obtain ⟨C₂, hC₂⟩ := (hrs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hrc.fderiv (𝕜 := ℝ))
  have h1 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have h2 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  refine ⟨18 * C₁ ^ 2 + 2 * C₂ ^ 2 + 1, by positivity, fun u hu y hy => ⟨?_, ?_⟩⟩
  · rw [levelChart_cut_apply hy, norm_smul, mul_pow]
    have h3 : ‖levelChart_rest ρ Φ χ y‖ ^ 2 ≤ C₁ ^ 2 := by gcongr; exact hC₁ y
    have h4 := sq_nonneg ‖hat ℓ Φ G u y‖
    nlinarith [mul_le_mul_of_nonneg_right h3 h4, mul_nonneg (sq_nonneg C₂) h4,
      mul_nonneg (sq_nonneg C₁) h4]
  · have hd : HasFDerivAt (hat ℓ Φ G u) (fderiv ℝ (hat ℓ Φ G u) y) y :=
      (((chart_hat_smooth h hu).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt
    have he : levelChart_cut ℓ ρ Φ G χ u =ᶠ[𝓝 y]
        fun z => levelChart_rest ρ Φ χ z • hat ℓ Φ G u z := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact levelChart_cut_apply hz
    rw [he.fderiv_eq,
      ((((hrs.differentiable (by simp)) y).hasFDerivAt).fun_smul hd).fderiv]
    set a := ‖Flat.grad (hat ℓ Φ G u) y‖
    set b := ‖hat ℓ Φ G u y‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have h3 : ‖levelChart_rest ρ Φ χ y • fderiv ℝ (hat ℓ Φ G u) y
        + (fderiv ℝ (levelChart_rest ρ Φ χ) y).smulRight (hat ℓ Φ G u y)‖
        ≤ C₁ * (3 * a) + C₂ * b := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_mul (hC₁ y) (Flat.flow_norm_fderiv_le _ y) (norm_nonneg _) h1
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right (hC₂ y) hb
    calc _ ≤ (C₁ * (3 * a) + C₂ * b) ^ 2 := by gcongr
      _ ≤ 18 * C₁ ^ 2 * a ^ 2 + 2 * C₂ ^ 2 * b ^ 2 := by
        nlinarith [sq_nonneg (C₁ * (3 * a) - C₂ * b)]
      _ ≤ _ := by
        nlinarith [mul_nonneg (sq_nonneg C₁) (sq_nonneg b), mul_nonneg (sq_nonneg C₂) (sq_nonneg a),
          sq_nonneg a, sq_nonneg b]

/-- The square integral of the cut off field. -/
theorem levelChart_base_zero (h : IsScaledChart p ℓ ρ A Φ G) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ Φ '' ball 0 ρ) : ∃ C : ℝ, 0 < C ∧ ∀ (u : VF M), IsSmooth u →
      ∫⁻ y, ‖levelChart_cut ℓ ρ Φ G χ u y‖ₑ ^ 2 ≤ ENNReal.ofReal C * l2Sq u ∧
      ∫⁻ y, ‖fderiv ℝ (levelChart_cut ℓ ρ Φ G χ u) y‖ₑ ^ 2
        ≤ ENNReal.ofReal C * (gradSq u + l2Sq u) := by
  have hℓ := h.scale_pos
  obtain ⟨C₁, hC₁, hb⟩ := levelChart_cut_bound h hχ hs
  obtain ⟨C₂, hC₂, hn⟩ := chart_nablaSq (M := M)
  set c₁ := C₁ * (6 * ℓ) with hc₁
  set c₂ := C₁ * (C₂ * ℓ ^ 3) with hc₂
  set c₃ := C₁ * (C₂ * (A * ℓ) ^ 2 + 1) * (6 * ℓ) with hc₃
  have p₁ : 0 < c₁ := by positivity
  have p₂ : 0 < c₂ := by positivity
  have p₃ : 0 < c₃ := by positivity
  set c := 2 * ℓ⁻¹ ^ 3 with hc
  have p : 0 < c := by positivity
  refine ⟨c * (c₁ + c₂ + c₃), by positivity, fun u hu => ?_⟩
  have hsup : ∀ y, y ∉ ball (0 : E) ρ → y ∉ tsupport (levelChart_cut ℓ ρ Φ G χ u) :=
    fun y hy h1 => hy ((levelChart_cut_mem h hχ hs hu).2 h1).1
  have hm1 : Measurable fun x => ‖u x‖ₑ ^ 2 := by
    simp_rw [levelChart_enormSq]
    exact (ENNReal.continuous_ofReal.comp (levelChart_normSq_continuous hu)).measurable
  have hm2 := (levelChart_nablaSq_continuous hu).measurable
  have hl2 := levelChart_lintegral_le h hm1
  have hgr := levelChart_lintegral_le h hm2
  have hsq : ∀ {X : Type} [NormedAddCommGroup X] (v : X), ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) :=
    fun v => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  constructor
  · rw [← setLIntegral_eq_of_support_subset (s := ball (0 : E) ρ) fun y hy => by
      by_contra h1
      exact hy (by
        change ‖levelChart_cut ℓ ρ Φ G χ u y‖ₑ ^ 2 = 0
        rw [image_eq_zero_of_notMem_tsupport (hsup y h1)]
        simp)]
    calc _ ≤ ∫⁻ y in ball 0 ρ, ENNReal.ofReal c₁ * ‖u (Φ y)‖ₑ ^ 2 := by
          refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
          rw [levelChart_enormSq, hsq, ← ENNReal.ofReal_mul p₁.le]
          refine ENNReal.ofReal_le_ofReal ((hb u hu y hy).1.trans ?_)
          rw [hc₁, mul_assoc]
          gcongr
          exact levelChart_hat_le h u hy
      _ = ENNReal.ofReal c₁ * ∫⁻ y in ball 0 ρ, ‖u (Φ y)‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal c * l2Sq u) := by
          gcongr
          exact hl2
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul p₁.le]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          nlinarith [mul_pos p p₂, mul_pos p p₃]
  · rw [← setLIntegral_eq_of_support_subset (s := ball (0 : E) ρ) fun y hy => by
      by_contra h1
      exact hy (by
        change ‖fderiv ℝ (levelChart_cut ℓ ρ Φ G χ u) y‖ₑ ^ 2 = 0
        rw [image_eq_zero_of_notMem_tsupport fun h2 => hsup y h1 (tsupport_fderiv_subset ℝ h2),
          hsq, norm_zero]
        norm_num)]
    calc _ ≤ ∫⁻ y in ball 0 ρ, (ENNReal.ofReal c₂ * nablaSq u (Φ y)
            + ENNReal.ofReal c₃ * ‖u (Φ y)‖ₑ ^ 2) := by
          refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
          have h1 := (hn _ ℓ ρ A Φ G h u hu y hy).2
          have h2 := levelChart_hat_le h u hy
          have q₁ : 0 ≤ C₁ * (C₂ * (A * ℓ) ^ 2 + 1) := by positivity
          calc ‖fderiv ℝ (levelChart_cut ℓ ρ Φ G χ u) y‖ₑ ^ 2
              ≤ ENNReal.ofReal (C₁ * (‖Flat.grad (hat ℓ Φ G u) y‖ ^ 2
                + ‖hat ℓ Φ G u y‖ ^ 2)) := by
                rw [hsq]
                exact ENNReal.ofReal_le_ofReal (hb u hu y hy).2
            _ = ENNReal.ofReal C₁ * (ENNReal.ofReal (‖Flat.grad (hat ℓ Φ G u) y‖ ^ 2)
                + ENNReal.ofReal (‖hat ℓ Φ G u y‖ ^ 2)) := by
                rw [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_add (by positivity) (by positivity)]
            _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (C₂ * ℓ ^ 3) * nablaSq u (Φ y)
                + ENNReal.ofReal (C₂ * (A * ℓ) ^ 2 * ‖hat ℓ Φ G u y‖ ^ 2)
                + ENNReal.ofReal (‖hat ℓ Φ G u y‖ ^ 2)) :=
                mul_le_mul' le_rfl (add_le_add h1 le_rfl)
            _ = ENNReal.ofReal c₂ * nablaSq u (Φ y)
                + ENNReal.ofReal (C₁ * (C₂ * (A * ℓ) ^ 2 + 1) * ‖hat ℓ Φ G u y‖ ^ 2) := by
                rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), mul_add,
                  ← mul_assoc, ← ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_mul hC₁.le]
                congr 2
                ring
            _ ≤ ENNReal.ofReal c₂ * nablaSq u (Φ y) + ENNReal.ofReal c₃ * ‖u (Φ y)‖ₑ ^ 2 := by
                rw [levelChart_enormSq, ← ENNReal.ofReal_mul p₃.le]
                refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
                rw [hc₃, mul_assoc (C₁ * (C₂ * (A * ℓ) ^ 2 + 1))]
                exact mul_le_mul_of_nonneg_left h2 q₁
      _ = ENNReal.ofReal c₂ * (∫⁻ y in ball 0 ρ, nablaSq u (Φ y))
            + ENNReal.ofReal c₃ * ∫⁻ y in ball 0 ρ, ‖u (Φ y)‖ₑ ^ 2 := by
          have h1 : ContinuousOn (fun y => nablaSq u (Φ y)) (ball 0 ρ) :=
            (levelChart_nablaSq_continuous hu).comp_continuousOn (levelChart_continuousOn h)
          rw [lintegral_add_left' ((h1.aemeasurable measurableSet_ball).const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal c₂ * (ENNReal.ofReal c * gradSq u)
            + ENNReal.ofReal c₃ * (ENNReal.ofReal c * l2Sq u) :=
          add_le_add (mul_le_mul' le_rfl hgr) (mul_le_mul' le_rfl hl2)
      _ ≤ _ := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul p₂.le,
            ← ENNReal.ofReal_mul p₃.le]
          refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
            (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
          · nlinarith [mul_pos p p₁, mul_pos p p₃]
          · nlinarith [mul_pos p p₁, mul_pos p p₂]

end ClosedNS
