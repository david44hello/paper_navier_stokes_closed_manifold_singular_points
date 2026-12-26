-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.Path
public import ClosedNS.Defect.Weak

/-!
# The weak form of the scaled heat equation in a chart

The weak form with the metric is the pairing with the flat residual plus the metric error. The
metric error is a pairing of first derivatives, and after one integration by parts a pairing of
second derivatives of the field with the test field.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

theorem pulse_int_pair {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {r ρ : ℝ}
    {f g : E → F} (hf : ContinuousOn f (closedBall 0 r))
    (hg : ContinuousOn g (closedBall 0 r)) (h0 : ∀ y ∉ ball (0 : E) r, f y = 0) :
    IntegrableOn (fun y => ⟪f y, g y⟫_ℝ) (ball (0 : E) ρ) :=
  ((ContinuousOn.inner (𝕜 := ℝ) hf hg).integrableOn_compact
    (isCompact_closedBall _ _)).of_forall_sdiff_eq_zero measurableSet_ball fun y hy => by
      rw [h0 y fun h' => hy.2 (ball_subset_closedBall h'), inner_zero_left]

variable {ℓ ρ κ R B : ℝ} {W : E → E →L[ℝ] E} {m : E → ℝ} {V V' ph : E → E}

theorem pulse_curl_smoothOn {f : E → E} (hf : ContDiffOn ℝ ∞ f (ball 0 ρ)) :
    ContDiffOn ℝ ∞ (Flat.curl f) (ball 0 ρ) :=
  Flat.pulse_curlL.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen isOpen_ball (by simp))

theorem pulse_Wph_smooth (hs : pulse_Size ℓ ρ κ R B W m) (hph : ContDiffOn ℝ ∞ ph (ball 0 ρ)) :
    ContDiffOn ℝ ∞ (fun x => W x (ph x)) (ball 0 ρ) := hs.hW.smooth_W.clm_apply hph

theorem pulse_Y_zero {x : E} (hx : x ∉ tsupport V) : pulse_Y W V x = 0 := by
  have h1 : (fun z => W z (V z)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hx] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, map_zero]
  have h2 : Flat.curl (fun z => W z (V z)) x = 0 := by
    rw [Flat.pulse_curl_eq, h1.fderiv_eq]; simp
  rw [pulse_Y, h2, defect_curl_zero hx, map_zero, sub_zero]

/-- The metric error is smooth on the whole space, with support in the smaller ball. -/
theorem pulse_Y_global (hs : pulse_Size ℓ ρ κ R B W m) (hV : pulse_In R V) :
    ContDiff ℝ ∞ (pulse_Y W V) ∧ tsupport (pulse_Y W V) ⊆ closedBall 0 (5 / 2 * R) := by
  have hR := hs.hR0
  have hsub : tsupport V ⊆ ball 0 ρ :=
    hV.sub.trans (closedBall_subset_ball (by linarith [hs.hρ]))
  refine ⟨defect_smooth_of_supp isOpen_ball (isClosed_tsupport V) hsub
    (pulse_Y_smooth hs.hW hV.test.smooth.contDiffOn) fun x hx => pulse_Y_zero hx, ?_⟩
  exact (defect_tsupport_le (isClosed_tsupport V) fun x hx => pulse_Y_zero hx).trans hV.sub

theorem pulse_off_ball {F : Type*} [Zero F] {f : E → F} (hR : 0 < R)
    (hf : tsupport f ⊆ closedBall 0 (5 / 2 * R)) {y : E} (hy : y ∉ ball (0 : E) (3 * R)) :
    f y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hy (closedBall_subset_ball (by linarith) (hf h'))

/-- The weak form is the pairing with the flat residual and the metric error of first order. -/
theorem pulse_weak_id (hs : pulse_Size ℓ ρ κ R B W m) (hph : ContDiffOn ℝ ∞ ph (ball 0 ρ))
    (hV : pulse_In R V) (hc : Continuous V') (h0 : ∀ y ∉ ball (0 : E) (3 * R), V' y = 0) :
    (∫ y in ball (0 : E) ρ, ⟪W y (V' y), ph y⟫_ℝ)
      + ∫ y in ball (0 : E) ρ, ⟪W y (Flat.curl (fun x => W x (V x)) y),
          Flat.curl (fun x => W x (ph x)) y⟫_ℝ
      = (∫ y in ball (0 : E) ρ, ⟪W y (V' y - Flat.lap V y), ph y⟫_ℝ)
        + ∫ y in ball (0 : E) ρ, ⟪pulse_Y W V y, Flat.curl (fun x => W x (ph x)) y⟫_ℝ := by
  have hR := hs.hR0
  have hVs := hV.test.smooth
  have hWph := pulse_Wph_smooth hs hph
  have hWc := hs.hW.smooth_W.continuousOn.mono hs.closed
  have hphc := hph.continuousOn.mono hs.closed
  have hcc := (pulse_curl_smoothOn hWph).continuousOn.mono hs.closed
  have hY := pulse_Y_global hs hV
  have hcV := Flat.pulse_contDiff_curl hVs
  have hcVs : tsupport (Flat.curl V) ⊆ closedBall 0 (5 / 2 * R) :=
    (Flat.pulse_curl_support V).trans hV.sub
  have hlc := (Flat.pulse_contDiff_lap hVs).continuous
  have hl0 : ∀ y ∉ ball (0 : E) (3 * R), Flat.lap V y = 0 := fun y hy =>
    Flat.pulse_lap_off hVs fun h' => hy (closedBall_subset_ball (by linarith) (hV.sub h'))
  -- the flat part of the double curl
  have e1 : ∫ y in ball (0 : E) ρ, ⟪W y (Flat.curl (fun x => W x (V x)) y),
        Flat.curl (fun x => W x (ph x)) y⟫_ℝ
      = (∫ y in ball (0 : E) ρ, ⟪pulse_Y W V y, Flat.curl (fun x => W x (ph x)) y⟫_ℝ)
        + ∫ y in ball (0 : E) ρ, ⟪Flat.curl V y, Flat.curl (fun x => W x (ph x)) y⟫_ℝ := by
    have h1 := integral_add (pulse_int_pair (ρ := ρ) hY.1.continuous.continuousOn hcc
      fun y hy => pulse_off_ball hR hY.2 hy) (pulse_int_pair (ρ := ρ) hcV.continuous.continuousOn hcc
      fun y hy => pulse_off_ball hR hcVs hy)
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [← inner_add_left, pulse_Y, sub_add_cancel]
  have e2 : ∫ y in ball (0 : E) ρ, ⟪Flat.curl V y, Flat.curl (fun x => W x (ph x)) y⟫_ℝ
      = - ∫ y in ball (0 : E) ρ, ⟪W y (Flat.lap V y), ph y⟫_ℝ := by
    rw [defect_curl_ball hcV ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      hcVs) (hcVs.trans (closedBall_subset_ball (by linarith [hs.hρ]))) hWph, ← integral_neg]
    refine setIntegral_congr_fun (s := ball (0 : E) ρ) measurableSet_ball fun y hy => ?_
    simp only [defect_curl_curl hVs hV.test.compact hV.test.div_free, inner_neg_left,
      hs.hW.symm y hy]
  have e3 : ∫ y in ball (0 : E) ρ, ⟪W y (V' y - Flat.lap V y), ph y⟫_ℝ
      = (∫ y in ball (0 : E) ρ, ⟪W y (V' y), ph y⟫_ℝ)
        - ∫ y in ball (0 : E) ρ, ⟪W y (Flat.lap V y), ph y⟫_ℝ := by
    have h1 := integral_sub (pulse_int_pair (ρ := ρ) (hWc.clm_apply hc.continuousOn) hphc
      fun y hy => by rw [h0 y hy, map_zero]) (pulse_int_pair (ρ := ρ)
        (hWc.clm_apply hlc.continuousOn) hphc fun y hy => by rw [hl0 y hy, map_zero])
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [← inner_sub_left, map_sub]
  rw [e1, e2, e3]
  ring

/-- One integration by parts in the metric error. -/
theorem pulse_weak_curl (hs : pulse_Size ℓ ρ κ R B W m) (hph : ContDiffOn ℝ ∞ ph (ball 0 ρ))
    (hV : pulse_In R V) :
    ∫ y in ball (0 : E) ρ, ⟪pulse_Y W V y, Flat.curl (fun x => W x (ph x)) y⟫_ℝ
      = ∫ y in ball (0 : E) ρ, ⟪W y (Flat.curl (pulse_Y W V) y), ph y⟫_ℝ := by
  obtain ⟨hY, hYs⟩ := pulse_Y_global hs hV
  rw [defect_curl_ball hY ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hYs)
    (hYs.trans (closedBall_subset_ball (by linarith [hs.hρ, hs.hR0]))) (pulse_Wph_smooth hs hph)]
  refine setIntegral_congr_fun (s := ball (0 : E) ρ) measurableSet_ball fun y hy => ?_
  simp only [hs.hW.symm y hy]

/-- A pairing with the metric matrix. -/
theorem pulse_pair_W (hs : pulse_Size ℓ ρ κ R B W m) (hph : ContDiffOn ℝ ∞ ph (ball 0 ρ))
    {f : E → E} (hf : ContinuousOn f (closedBall 0 (3 * R)))
    (h0 : ∀ y ∉ ball (0 : E) (3 * R), f y = 0) :
    |∫ y in ball (0 : E) ρ, ⟪W y (f y), ph y⟫_ℝ|
      ≤ (1 + B) * pulse_n (3 * R) f * pulse_n (3 * R) ph := by
  have hWf := (hs.hW.smooth_W.continuousOn.mono hs.closed).clm_apply hf
  refine (pulse_n_pair hs.h3 hWf (hph.continuousOn.mono hs.closed) fun y hy => by
    rw [h0 y hy, map_zero]).trans (mul_le_mul_of_nonneg_right ?_ (pulse_n_nonneg _))
  exact pulse_n_mono hWf hf (by linarith [hs.hB0]) fun y hy =>
    (pulse_W_point hs.hW hs.hκ (hs.mem hy) (hs.le hy) hs.hB (f y)).2

/-- The two bounds of the weak form. -/
theorem pulse_weak_bound (hs : pulse_Size ℓ ρ κ R B W m) (hph : ContDiffOn ℝ ∞ ph (ball 0 ρ))
    (hV : pulse_In R V) (hc : Continuous V') (h0 : ∀ y ∉ ball (0 : E) (3 * R), V' y = 0) :
    |(∫ y in ball (0 : E) ρ, ⟪W y (V' y), ph y⟫_ℝ)
      + ∫ y in ball (0 : E) ρ, ⟪W y (Flat.curl (fun x => W x (V x)) y),
          Flat.curl (fun x => W x (ph x)) y⟫_ℝ|
      ≤ (1 + B) * pulse_n (3 * R) (fun y => V' y - Flat.lap V y) * pulse_n (3 * R) ph
        + 3 * pulse_K B * (κ * (3 * R)) * (pulse_n (3 * R) V + pulse_n (3 * R) (Flat.grad V))
          * pulse_n (3 * R) (Flat.curl fun x => W x (ph x)) ∧
    |(∫ y in ball (0 : E) ρ, ⟪W y (V' y), ph y⟫_ℝ)
      + ∫ y in ball (0 : E) ρ, ⟪W y (Flat.curl (fun x => W x (V x)) y),
          Flat.curl (fun x => W x (ph x)) y⟫_ℝ|
      ≤ (1 + B) * pulse_n (3 * R) (fun y => V' y - Flat.lap V y) * pulse_n (3 * R) ph
        + (1 + B) * (3 * ‖Flat.pulse_curlL‖ * pulse_K B * (κ * (3 * R)) * (pulse_n (3 * R) V
          + pulse_n (3 * R) (Flat.grad V) + pulse_n (3 * R) (iteratedFDeriv ℝ 2 V)))
          * pulse_n (3 * R) ph := by
  have hR := hs.hR0
  have hB0 := hs.hB0
  have hVs := hV.test.smooth
  have hκR : 0 ≤ κ * (3 * R) := mul_nonneg hs.hκ (by linarith)
  have hK0 := pulse_K_nonneg hB0
  have hL0 := norm_nonneg Flat.pulse_curlL
  obtain ⟨hY, hYs⟩ := pulse_Y_global hs hV
  have hYc := Flat.pulse_contDiff_curl hY
  have hcc := (pulse_curl_smoothOn (pulse_Wph_smooth hs hph)).continuousOn.mono hs.closed
  have hVc : ContinuousOn V (closedBall 0 (3 * R)) := hVs.continuous.continuousOn
  have hgc : ContinuousOn (Flat.grad V) (closedBall 0 (3 * R)) :=
    (Flat.pulse_contDiff_grad hVs).continuous.continuousOn
  have hlc := (Flat.pulse_contDiff_lap hVs).continuous
  have hpt := fun y (hy : y ∈ ball (0 : E) (3 * R)) =>
    pulse_metric_point hs.hW hs.hκ (hs.mem hy) (hs.le hy) hs.hD hs.hB hVs.contDiffOn
  have e1 := pulse_pair_W hs hph (f := fun y => V' y - Flat.lap V y) (hc.sub hlc).continuousOn
    fun y hy => by
      rw [h0 y hy, Flat.pulse_lap_off hVs fun h' =>
        hy (closedBall_subset_ball (by linarith) (hV.sub h')), sub_zero]
  have n1 : pulse_n (3 * R) (pulse_Y W V) ≤ 3 * pulse_K B * (κ * (3 * R))
      * (pulse_n (3 * R) V + pulse_n (3 * R) (Flat.grad V)) :=
    pulse_n_le₂ hY.continuous.continuousOn hVc hgc (by positivity) fun y hy => (hpt y hy).1
  have n2 : pulse_n (3 * R) (Flat.curl (pulse_Y W V)) ≤ 3 * ‖Flat.pulse_curlL‖ * pulse_K B
      * (κ * (3 * R)) * (pulse_n (3 * R) V + pulse_n (3 * R) (Flat.grad V)
        + pulse_n (3 * R) (iteratedFDeriv ℝ 2 V)) :=
    pulse_n_le₃ hYc.continuous.continuousOn hVc hgc (Flat.pulse_cont_iter hVs 2).continuousOn
      (by positivity) fun y hy => (hpt y hy).2.1
  rw [pulse_weak_id hs hph hV hc h0]
  constructor
  · refine (abs_add_le _ _).trans (add_le_add e1 ?_)
    exact (pulse_n_pair hs.h3 hY.continuous.continuousOn hcc fun y hy =>
      pulse_off_ball hR hYs hy).trans (mul_le_mul_of_nonneg_right n1 (pulse_n_nonneg _))
  · rw [pulse_weak_curl hs hph hV]
    refine (abs_add_le _ _).trans (add_le_add e1 ?_)
    refine (pulse_pair_W hs hph hYc.continuous.continuousOn fun y hy =>
      pulse_off_ball hR ((Flat.pulse_curl_support _).trans hYs) hy).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pulse_n_nonneg _)
    exact mul_le_mul_of_nonneg_left n2 (by linarith)

end ClosedNS
