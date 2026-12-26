-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelSource.Reverse

/-!
# Bounds of the source in charts

The source `(d w)(u, ·)` and a term of order zero in the unit ball of a chart, bounded by the
Sobolev norms of the two fields cut off in a larger ball.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

open Flat (sobE)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- A smooth function that is one on the unit ball of a chart and has its support in the ball of
radius two. -/
structure levelSource_IsCut (Φ : E → M) (χ : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ
  one : ∀ y ∈ ball (0 : E) 1, χ (Φ y) = 1
  support : tsupport χ ⊆ Φ '' ball 0 2

theorem levelSource_exists_cut [T2Space M] [CompactSpace M] {p : M} {ℓ A : ℝ} {Φ : E → M}
    {G : E → E →L[ℝ] E} (h : IsScaledChart p ℓ 8 A Φ G) : ∃ χ : M → ℝ, levelSource_IsCut Φ χ := by
  have hc : ∀ r : ℝ, r < 8 → IsClosed (Φ '' closedBall 0 r) := fun r hr =>
    ((isCompact_closedBall 0 r).image_of_continuousOn
      (h.smooth.continuousOn.mono (closedBall_subset_ball hr))).isClosed
  have h1 : Φ '' closedBall 0 1 ⊆ interior (Φ '' closedBall 0 (3 / 2)) := by
    have h2 : Φ '' ball 0 (3 / 2) ⊆ interior (Φ '' closedBall 0 (3 / 2)) :=
      interior_maximal (image_mono ball_subset_closedBall)
        (h.isOpen_image _ (ball_subset_ball (by norm_num)) isOpen_ball)
    exact (image_mono (closedBall_subset_ball (by norm_num))).trans h2
  obtain ⟨χ, h2, h3, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡 3)
    (hc 1 (by norm_num)) h1
  refine ⟨χ, χ.contMDiff, fun y hy => ?_, ?_⟩
  · exact h2.self_of_nhdsSet _ (mem_image_of_mem _ (ball_subset_closedBall hy))
  · have h4 : tsupport (fun x => χ x) ⊆ Φ '' closedBall 0 (3 / 2) :=
      closure_minimal (fun x hx => by_contra fun h' => hx (h3 x h')) (hc (3 / 2) (by norm_num))
    exact h4.trans (image_mono (closedBall_subset_ball (by norm_num)))

variable [T2Space M] {p : M} {ℓ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E} {χ : M → ℝ}

/-- The field `hat u` cut off. -/
def levelSource_cut (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (χ : M → ℝ) (u : VF M) : E → E :=
  (ball (0 : E) 8).indicator (hat ℓ Φ G fun z => χ z • u z)

theorem levelSource_ball_sub : closedBall (0 : E) 2 ⊆ ball 0 8 :=
  closedBall_subset_ball (by norm_num)

theorem levelSource_cut_eq (hχ : levelSource_IsCut Φ χ) (u : VF M) {y : E}
    (hy : y ∈ ball (0 : E) 1) : levelSource_cut ℓ Φ G χ u y = hat ℓ Φ G u y := by
  rw [levelSource_cut, indicator_of_mem (ball_subset_ball (by norm_num) hy), levelSource_hat_smul,
    hχ.one y hy, one_smul]

theorem levelSource_cut_zero (h : IsScaledChart p ℓ 8 A Φ G) (hχ : levelSource_IsCut Φ χ)
    (u : VF M) {y : E} (hy : y ∉ closedBall (0 : E) 2) : levelSource_cut ℓ Φ G χ u y = 0 := by
  by_cases hy8 : y ∈ ball (0 : E) 8
  · have h1 : χ (Φ y) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h2 => ?_
      obtain ⟨z, hz, hzy⟩ := hχ.support h2
      have := h.injOn (ball_subset_ball (by norm_num) hz) hy8 hzy
      exact hy (this ▸ ball_subset_closedBall hz)
    rw [levelSource_cut, indicator_of_mem hy8, levelSource_hat_smul, h1, zero_smul]
  · exact indicator_of_notMem hy8 _

theorem levelSource_cut_smooth (h : IsScaledChart p ℓ 8 A Φ G) (hχ : levelSource_IsCut Φ χ)
    {u : VF M} (hu : IsSmooth u) : ContDiff ℝ ∞ (levelSource_cut ℓ Φ G χ u) := by
  refine levelSource_contDiff_of isOpen_ball isClosed_closedBall levelSource_ball_sub ?_
    fun y hy => levelSource_cut_zero h hχ u hy
  have h1 : IsSmooth fun z => χ z • u z := fun x => smooth_at_smul (hχ.smooth x) (hu x)
  exact (chart_hat_smooth h h1).congr fun y hy => indicator_of_mem hy _

theorem levelSource_cut_support (h : IsScaledChart p ℓ 8 A Φ G) (hχ : levelSource_IsCut Φ χ)
    (u : VF M) : tsupport (levelSource_cut ℓ Φ G χ u) ⊆ closedBall 0 2 :=
  closure_minimal (fun _ hy => by_contra fun h' => hy (levelSource_cut_zero h hχ u h'))
    isClosed_closedBall

/-- The curl of the one-form of the field cut off. -/
def levelSource_curlCut (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (χ : M → ℝ) (w : VF M) : E → E :=
  Flat.curl fun z => mat G z (levelSource_cut ℓ Φ G χ w z)

theorem levelSource_matCut (h : IsScaledChart p ℓ 8 A Φ G) (hχ : levelSource_IsCut Φ χ)
    {w : VF M} (hw : IsSmooth w) :
    ContDiff ℝ ∞ (fun z => mat G z (levelSource_cut ℓ Φ G χ w z)) ∧
      tsupport (fun z => mat G z (levelSource_cut ℓ Φ G χ w z)) ⊆ closedBall 0 2 := by
  have h0 : ∀ y, y ∉ closedBall (0 : E) 2 → mat G y (levelSource_cut ℓ Φ G χ w y) = 0 :=
    fun y hy => by rw [levelSource_cut_zero h hχ w hy, map_zero]
  exact ⟨levelSource_contDiff_of isOpen_ball isClosed_closedBall levelSource_ball_sub
    ((levelSource_mat_smooth h).clm_apply (levelSource_cut_smooth h hχ hw).contDiffOn) h0,
    closure_minimal (fun y hy => by_contra fun h' => hy (h0 y h')) isClosed_closedBall⟩

theorem levelSource_curlCut_smooth (h : IsScaledChart p ℓ 8 A Φ G) (hχ : levelSource_IsCut Φ χ)
    {w : VF M} (hw : IsSmooth w) : ContDiff ℝ ∞ (levelSource_curlCut ℓ Φ G χ w) ∧
      HasCompactSupport (levelSource_curlCut ℓ Φ G χ w) := by
  obtain ⟨h1, h2⟩ := levelSource_matCut (ℓ := ℓ) h hχ hw
  refine ⟨Flat.heatPot_curlL.contDiff.comp (h1.fderiv_right (by simp)), ?_⟩
  refine (isCompact_closedBall (0 : E) 2).of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun y hy => by_contra fun h' => hy ?_) isClosed_closedBall
  exact levelSource_curl_zero fun h3 => h' (h2 h3)

theorem levelSource_curlCut_bound (h : IsScaledChart p ℓ 8 A Φ G) (hχ : levelSource_IsCut Φ χ)
    (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ w : VF M, IsSmooth w →
      sobE m (levelSource_curlCut ℓ Φ G χ w)
        ≤ ENNReal.ofReal C * sobE (m + 1) (levelSource_cut ℓ Φ G χ w) := by
  obtain ⟨C₁, h1, H1⟩ := Flat.sobE_fderiv (F := E) m
  obtain ⟨C₂, h2, H2⟩ := Flat.sobE_smooth_mul (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (m + 1)
    isOpen_ball (isCompact_closedBall (0 : E) 2) levelSource_ball_sub (levelSource_mat_smooth h)
  refine ⟨(‖Flat.heatPot_curlL‖ + 1) * (C₁ * C₂), by positivity, fun w hw => ?_⟩
  obtain ⟨s1, -⟩ := levelSource_matCut (ℓ := ℓ) h hχ hw
  have e1 := levelSource_sobE_clm Flat.heatPot_curlL m (s1.fderiv_right (m := ∞) (by simp))
  have e2 := H1 _ s1
  have e3 := H2 _ (levelSource_cut_smooth h hχ hw) (levelSource_cut_support h hχ w)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h1.le]
  calc _ ≤ _ := e1
    _ ≤ ENNReal.ofReal (‖Flat.heatPot_curlL‖ + 1) * (ENNReal.ofReal C₁ * (ENNReal.ofReal C₂
        * sobE (m + 1) (levelSource_cut ℓ Φ G χ w))) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (e2.trans ?_)
        exact mul_le_mul' le_rfl e3
    _ = _ := by ring

/-- The source in the unit ball of a chart. -/
theorem levelSource_source_loc (h : IsScaledChart p ℓ 8 A Φ G) (hχ : levelSource_IsCut Φ χ)
    (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u w : VF M, IsSmooth u → IsSmooth w →
      levelSource_loc m (hat ℓ Φ G fun x => rot w x (u x)) ≤ ENNReal.ofReal C *
        sobE m (fun y => levelSource_cross (levelSource_curlCut ℓ Φ G χ w y)
          (levelSource_cut ℓ Φ G χ u y)) := by
  have ha : ContDiffOn ℝ ∞ (fun y => (ℓ ^ (-(3 / 2) : ℝ) * (dens G y)⁻¹) • (mat G y).inverse)
      (ball (0 : E) 8) :=
    (contDiffOn_const.mul ((chart_dens h).1.inv fun _ hy =>
      (levelSource_dens_pos h hy).ne')).smul (levelSource_mat_inverse_smooth h)
  obtain ⟨C, hC, H⟩ := levelSource_loc_mul (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) m isOpen_ball
    levelSource_closedBall_sub ha
  refine ⟨C, hC, fun u w hu hw => ?_⟩
  have s : ContDiff ℝ ∞ fun y => levelSource_cross (levelSource_curlCut ℓ Φ G χ w y)
      (levelSource_cut ℓ Φ G χ u y) :=
    levelSource_cross.isBoundedBilinearMap.contDiff.comp
      ((levelSource_curlCut_smooth h hχ hw).1.prodMk (levelSource_cut_smooth h hχ hu))
  refine le_trans (le_of_eq (levelSource_loc_congr fun y hy => ?_))
    ((H _ s.contDiffOn).trans (mul_le_mul' le_rfl (levelSource_loc_le_sobE m _)))
  rw [levelSource_hat_rot h hw u (ball_subset_ball (by norm_num) hy), levelSource_cross_apply,
    levelSource_cut_eq hχ u hy]
  have h1 : chartCurl G (hat ℓ Φ G w) y = levelSource_curlCut ℓ Φ G χ w y := by
    refine levelSource_curl_congr ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [levelSource_cut_eq hχ w hz]
  rw [h1]
  rfl

/-- The source for the order `m ≥ 2`. -/
theorem levelSource_source_high (h : IsScaledChart p ℓ 8 A Φ G) (hχ : levelSource_IsCut Φ χ)
    {m : ℕ} (hm : 2 ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ u w : VF M, IsSmooth u → IsSmooth w →
      levelSource_loc m (hat ℓ Φ G fun x => rot w x (u x)) ≤ ENNReal.ofReal C *
        (sobE m (levelSource_cut ℓ Φ G χ u) * sobE (m + 1) (levelSource_cut ℓ Φ G χ w)) := by
  obtain ⟨C₁, h1, H1⟩ := levelSource_source_loc h hχ m
  obtain ⟨C₂, h2, H2⟩ := Flat.sobE_mul levelSource_cross (m := m) (by lia)
  obtain ⟨C₃, h3, H3⟩ := levelSource_curlCut_bound h hχ m
  refine ⟨C₁ * (C₂ * C₃), by positivity, fun u w hu hw => ?_⟩
  obtain ⟨s1, s2⟩ := levelSource_curlCut_smooth h hχ hw
  have s3 := levelSource_cut_smooth h hχ hu
  have s4 : HasCompactSupport (levelSource_cut ℓ Φ G χ u) :=
    (isCompact_closedBall (0 : E) 2).of_isClosed_subset (isClosed_tsupport _)
      (levelSource_cut_support h hχ u)
  refine (H1 u w hu hw).trans ?_
  rw [ENNReal.ofReal_mul h1.le, ENNReal.ofReal_mul h2.le]
  calc _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * (ENNReal.ofReal C₃
        * sobE (m + 1) (levelSource_cut ℓ Φ G χ w)) * sobE m (levelSource_cut ℓ Φ G χ u)) := by
        refine mul_le_mul' le_rfl (((H2 _ _ s1 s2 s3 s4).2 hm).trans ?_)
        exact mul_le_mul' (mul_le_mul' le_rfl (H3 w hw)) le_rfl
    _ = _ := by ring

/-- The source in `L²`. -/
theorem levelSource_source_low (h : IsScaledChart p ℓ 8 A Φ G) (hχ : levelSource_IsCut Φ χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u w : VF M, IsSmooth u → IsSmooth w →
      levelSource_loc 0 (hat ℓ Φ G fun x => rot w x (u x)) ≤ ENNReal.ofReal C *
        (sobE 1 (levelSource_cut ℓ Φ G χ u) * (sobE 1 (levelSource_cut ℓ Φ G χ w) ^ (1 / 2 : ℝ)
          * sobE 2 (levelSource_cut ℓ Φ G χ w) ^ (1 / 2 : ℝ))) := by
  obtain ⟨C₁, h1, H1⟩ := levelSource_source_loc h hχ 0
  obtain ⟨C₂, h2, H2⟩ := levelSource_product levelSource_cross
  obtain ⟨C₃, h3, H3⟩ := levelSource_curlCut_bound h hχ 0
  obtain ⟨C₄, h4, H4⟩ := levelSource_curlCut_bound h hχ 1
  refine ⟨C₁ * (C₂ * (C₃ ^ (1 / 2 : ℝ) * C₄ ^ (1 / 2 : ℝ))), by positivity, fun u w hu hw => ?_⟩
  obtain ⟨s1, s2⟩ := levelSource_curlCut_smooth h hχ hw
  have s3 := levelSource_cut_smooth h hχ hu
  have s4 : HasCompactSupport (levelSource_cut ℓ Φ G χ u) :=
    (isCompact_closedBall (0 : E) 2).of_isClosed_subset (isClosed_tsupport _)
      (levelSource_cut_support h hχ u)
  have s5 : Continuous fun y => levelSource_cross (levelSource_curlCut ℓ Φ G χ w y)
      (levelSource_cut ℓ Φ G χ u y) :=
    (levelSource_cross.isBoundedBilinearMap.contDiff (n := 0)).continuous.comp
      (s1.continuous.prodMk s3.continuous)
  have e0 : sobE 0 (fun y => levelSource_cross (levelSource_curlCut ℓ Φ G χ w y)
      (levelSource_cut ℓ Φ G χ u y)) = eLpNorm (fun y => levelSource_cross
        (levelSource_curlCut ℓ Φ G χ w y) (levelSource_cut ℓ Φ G χ u y)) 2 volume := by
    rw [sobE, Finset.sum_range_one]
    refine eLpNorm_congr_norm_ae ?_ s5.aestronglyMeasurable
      (Eventually.of_forall fun y => norm_iteratedFDeriv_zero)
    rw [iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp s5).aestronglyMeasurable
  have r3 := ENNReal.rpow_le_rpow (H3 w hw) (z := 1 / 2) (by norm_num)
  have r4 := ENNReal.rpow_le_rpow (H4 w hw) (z := 1 / 2) (by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_pos h3] at r3
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_pos h4] at r4
  refine (H1 u w hu hw).trans ?_
  rw [e0, ENNReal.ofReal_mul h1.le, ENNReal.ofReal_mul h2.le, ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul' le_rfl ((H2 _ _ s1 s2 s3 s4).trans (mul_le_mul' (mul_le_mul' le_rfl
    (mul_le_mul' r3 r4)) le_rfl))).trans (le_of_eq ?_)
  ring

/-- A term of order zero in the unit ball of a chart. -/
theorem levelSource_endo_loc (h : IsScaledChart p ℓ 8 A Φ G) (hχ : levelSource_IsCut Φ χ)
    {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hc : SmoothEndo c) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
      levelSource_loc m (hat ℓ Φ G fun x => c x (u x))
        ≤ ENNReal.ofReal C * sobE m (levelSource_cut ℓ Φ G χ u) := by
  obtain ⟨a, ha, Ha⟩ := levelSource_hat_endo h hc
  obtain ⟨C, hC, H⟩ := levelSource_loc_mul (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) m isOpen_ball
    (closedBall_subset_ball (by norm_num)) ha
  refine ⟨C, hC, fun u hu => ?_⟩
  refine le_trans (le_of_eq (levelSource_loc_congr fun y hy => ?_))
    ((H _ (levelSource_cut_smooth h hχ hu).contDiffOn).trans
      (mul_le_mul' le_rfl (levelSource_loc_le_sobE m _)))
  rw [Ha u y (ball_subset_ball (by norm_num) hy), levelSource_cut_eq hχ u hy]
  rfl

end ClosedNS
