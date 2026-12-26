-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelSource.Lift

/-!
# The lift bounded by derivatives in charts

The preimage of the projection of a smooth field `F` under `J^m` is bounded by the sum over an
atlas of the norms in `L²` of the derivatives of `hat F` up to order `m` in the unit balls.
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

theorem levelSource_closedBall_sub : closedBall (0 : E) 1 ⊆ ball 0 8 :=
  closedBall_subset_ball (by norm_num)

theorem levelSource_lintegral_le {W : Set E} (hW : IsOpen W) (hK : closedBall (0 : E) 1 ⊆ W)
    {g : E → E} (hg : ContDiffOn ℝ ∞ g W) :
    ∫⁻ y in ball (0 : E) 1, ‖g y‖ₑ ^ 2 ≤ levelSource_loc 0 g ^ 2 := by
  have hm : AEStronglyMeasurable g levelSource_mu :=
    (hg.continuousOn.mono (ball_subset_closedBall.trans hK)).aestronglyMeasurable measurableSet_ball
  have h1 : levelSource_loc 0 g = eLpNorm g 2 levelSource_mu := by
    rw [levelSource_loc, Finset.sum_range_one]
    exact eLpNorm_congr_norm_ae (levelSource_aesm hW hK hg 0) hm
      (Eventually.of_forall fun y => norm_iteratedFDeriv_zero)
  rw [h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

section Operator

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {p : M} {ℓ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- The derivatives of `L F` in a chart. -/
theorem levelSource_loc_op (h : IsScaledChart p ℓ 8 A Φ G) (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ F : VF M, IsSmooth F → levelSource_loc m (hat ℓ Φ G (levelSource_op F))
      ≤ ENNReal.ofReal C * levelSource_loc (m + 2) (hat ℓ Φ G F) := by
  have hK := levelSource_closedBall_sub
  have hG := levelSource_mat_smooth h
  obtain ⟨C₁, h1, H1⟩ := levelSource_loc_curl m isOpen_ball hK hG
  obtain ⟨C₂, h2, H2⟩ := levelSource_loc_curl (m + 1) isOpen_ball hK hG
  obtain ⟨C₃, h3, H3⟩ := levelSource_loc_clm (ℓ⁻¹ ^ 2 • ContinuousLinearMap.id ℝ E) m
    isOpen_ball hK
  refine ⟨C₃ * (C₁ * C₂) + 1, by positivity, fun F hF => ?_⟩
  have s0 := chart_hat_smooth h hF
  have s1 := levelSource_chartCurl_smooth h s0
  have s2 := levelSource_chartCurl_smooth h s1
  have e1 : levelSource_loc m (hat ℓ Φ G (levelSource_op F)) = levelSource_loc m
      (fun y => (ℓ⁻¹ ^ 2 • ContinuousLinearMap.id ℝ E) (chartCurl G (chartCurl G (hat ℓ Φ G F)) y)
        + hat ℓ Φ G F y) := by
    refine levelSource_loc_congr fun y hy => ?_
    have hy' := hK (ball_subset_closedBall hy)
    rw [show levelSource_op F = fun x => codiff (rot F) x + F x from rfl, levelSource_hat_add,
      levelSource_hat_codiff h hF hy']
    rfl
  rw [e1]
  refine (levelSource_loc_add isOpen_ball hK
    ((ℓ⁻¹ ^ 2 • ContinuousLinearMap.id ℝ E).contDiff.comp_contDiffOn s2) s0).trans ?_
  have e2 := H3 _ s2
  have e3 := H1 _ s1
  have e4 := H2 _ s0
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, add_mul, ENNReal.ofReal_one, one_mul,
    ENNReal.ofReal_mul h3.le, ENNReal.ofReal_mul h1.le]
  refine add_le_add ?_ (levelSource_loc_mono (by lia) _)
  calc _ ≤ _ := e2
    _ ≤ ENNReal.ofReal C₃ * (ENNReal.ofReal C₁ * (ENNReal.ofReal C₂
        * levelSource_loc (m + 2) (hat ℓ Φ G F))) := by
        gcongr
        exact e3.trans (by gcongr; exact e4)
    _ = _ := by ring

theorem levelSource_loc_op_iter (h : IsScaledChart p ℓ 8 A Φ G) (k : ℕ) : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ F : VF M, IsSmooth F → levelSource_loc m (hat ℓ Φ G (levelSource_op^[k] F))
      ≤ ENNReal.ofReal C * levelSource_loc (m + 2 * k) (hat ℓ Φ G F) := by
  induction k with
  | zero => exact fun m => ⟨1, one_pos, fun F _ => by simp⟩
  | succ k ih =>
    intro m
    obtain ⟨C₁, h1, H1⟩ := levelSource_loc_op h m
    obtain ⟨C₂, h2, H2⟩ := ih (m + 2)
    refine ⟨C₁ * C₂, by positivity, fun F hF => ?_⟩
    rw [Function.iterate_succ_apply', ENNReal.ofReal_mul h1.le, mul_assoc]
    refine (H1 _ (levelSource_op_iter hF k)).trans ?_
    gcongr
    have := H2 F hF
    rwa [show m + 2 + 2 * k = m + 2 * (k + 1) by ring] at this

/-- An integral over the unit ball of a chart. -/
theorem levelSource_chart_int (h : IsScaledChart p ℓ 8 A Φ G) {q : M → ℝ} (hq : Continuous q)
    {g : E → E} (hg : ContDiffOn ℝ ∞ g (ball 0 8)) {C : ℝ} (hC : 0 ≤ C)
    (hqg : ∀ y ∈ ball (0 : E) 1, q (Φ y) * dens G y ≤ C * ‖g y‖ ^ 2) :
    ∫⁻ x in Φ '' ball 0 1, ENNReal.ofReal (q x) ∂(vol M)
      ≤ ENNReal.ofReal (ℓ ^ 3 * C) * levelSource_loc 0 g ^ 2 := by
  have hl := h.scale_pos
  have h18 : ball (0 : E) 1 ⊆ ball 0 8 := ball_subset_ball (by norm_num)
  rw [chart_lintegral h measurableSet_ball h18 hq.measurable.ennreal_ofReal,
    ENNReal.ofReal_mul (by positivity), mul_assoc]
  gcongr
  calc _ ≤ ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal C * ‖g y‖ₑ ^ 2 := by
        refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
        rw [← ENNReal.ofReal_mul' (levelSource_dens_pos h (h18 hy)).le, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (hqg y hy)
    _ = ENNReal.ofReal C * ∫⁻ y in ball (0 : E) 1, ‖g y‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        exact levelSource_lintegral_le isOpen_ball levelSource_closedBall_sub hg

theorem levelSource_chart_l2 (h : IsScaledChart p ℓ 8 A Φ G) : ∃ C : ℝ, 0 < C ∧
    ∀ F : VF M, IsSmooth F → ∫⁻ x in Φ '' ball 0 1, ENNReal.ofReal ⟪F x, F x⟫_ℝ ∂(vol M)
      ≤ ENNReal.ofReal C * levelSource_loc 0 (hat ℓ Φ G F) ^ 2 := by
  have hl := h.scale_pos
  refine ⟨ℓ ^ 3 * (ℓ⁻¹ * 4), by positivity, fun F hF => ?_⟩
  refine levelSource_chart_int h (levelSource_inner_continuous hF hF) (chart_hat_smooth h hF)
    (by positivity) fun y hy => ?_
  have hy' : y ∈ ball (0 : E) 8 := ball_subset_ball (by norm_num) hy
  have hd := levelSource_dens_pos h hy'
  rw [chart_inner h F F hy']
  calc _ = ℓ⁻¹ * ⟪mat G y (hat ℓ Φ G F y), hat ℓ Φ G F y⟫_ℝ := by field_simp
    _ ≤ ℓ⁻¹ * (4 * ‖hat ℓ Φ G F y‖ ^ 2) := by
        gcongr
        exact levelSource_mat_bound h hy' _
    _ = _ := by ring

theorem levelSource_chart_rot (h : IsScaledChart p ℓ 8 A Φ G) : ∃ C : ℝ, 0 < C ∧
    ∀ F : VF M, IsSmooth F →
      ∫⁻ x in Φ '' ball 0 1, ENNReal.ofReal (twoInner (rot F x) (rot F x)) ∂(vol M)
        ≤ ENNReal.ofReal C * levelSource_loc 1 (hat ℓ Φ G F) ^ 2 := by
  have hl := h.scale_pos
  obtain ⟨C₁, h1, H1⟩ := levelSource_loc_curl 0 isOpen_ball levelSource_closedBall_sub
    (levelSource_mat_smooth h)
  refine ⟨ℓ ^ 3 * (ℓ⁻¹ ^ 3 * 4) * C₁ ^ 2, by positivity, fun F hF => ?_⟩
  have s0 := chart_hat_smooth h hF
  have h2 := levelSource_chart_int h (levelSource_twoInner_continuous hF hF)
    (levelSource_chartCurl_smooth h s0) (C := ℓ⁻¹ ^ 3 * 4) (by positivity) fun y hy => by
      have hy' : y ∈ ball (0 : E) 8 := ball_subset_ball (by norm_num) hy
      have hd := levelSource_dens_pos h hy'
      rw [chart_twoInner h hF hF hy']
      calc _ = ℓ⁻¹ ^ 3 * ⟪mat G y (chartCurl G (hat ℓ Φ G F) y), chartCurl G (hat ℓ Φ G F) y⟫_ℝ := by
            field_simp
        _ ≤ ℓ⁻¹ ^ 3 * (4 * ‖chartCurl G (hat ℓ Φ G F) y‖ ^ 2) := by
            gcongr
            exact levelSource_mat_bound h hy' _
        _ = _ := by ring
  refine h2.trans ?_
  rw [ENNReal.ofReal_mul (p := ℓ ^ 3 * (ℓ⁻¹ ^ 3 * 4)) (by positivity), mul_assoc,
    ENNReal.ofReal_pow h1.le, ← mul_pow]
  gcongr
  exact H1 _ s0

end Operator

section Atlas

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {n : ℕ} {p : Fin n → M} {ℓ A : ℝ} {Φ : Fin n → E → M} {G : Fin n → E → E →L[ℝ] E}

/-- The square root of an integral over the manifold, from bounds in the charts. -/
theorem levelSource_sum_charts (hcov : ⋃ i, Φ i '' ball 0 1 = univ) {q : M → ℝ}
    (hq : Continuous q) (hq0 : ∀ x, 0 ≤ q x) {C : ℝ} (hC : 0 ≤ C) {S : Fin n → ℝ≥0∞}
    (h : ∀ i, ∫⁻ x in Φ i '' ball 0 1, ENNReal.ofReal (q x) ∂(vol M) ≤ ENNReal.ofReal C * S i ^ 2) :
    ENNReal.ofReal √(∫ x, q x ∂(vol M)) ≤ ENNReal.ofReal √C * ∑ i, S i := by
  have h1 : ENNReal.ofReal (∫ x, q x ∂(vol M)) ≤ ENNReal.ofReal C * (∑ i, S i) ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal (volume_integrable hq) (Eventually.of_forall hq0)]
    calc _ = ∫⁻ x in ⋃ i, Φ i '' ball 0 1, ENNReal.ofReal (q x) ∂(vol M) := by
          rw [hcov, Measure.restrict_univ]
      _ ≤ ∑' i, ∫⁻ x in Φ i '' ball 0 1, ENNReal.ofReal (q x) ∂(vol M) := lintegral_iUnion_le _ _
      _ = ∑ i, ∫⁻ x in Φ i '' ball 0 1, ENNReal.ofReal (q x) ∂(vol M) := tsum_fintype _
      _ ≤ ∑ i, ENNReal.ofReal C * S i ^ 2 := Finset.sum_le_sum fun i _ => h i
      _ = ENNReal.ofReal C * ∑ i, S i ^ 2 := by rw [Finset.mul_sum]
      _ ≤ _ := by
          gcongr
          rw [pow_two, Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi => ?_
          rw [pow_two]
          gcongr
          exact Finset.single_le_sum (f := S) (fun _ _ => zero_le) hi
  have h2 := ENNReal.rpow_le_rpow h1 (z := 1 / 2) (by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hq0) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h2
  norm_num at h2
  exact h2

theorem levelSource_l2_charts (ha : ∀ i, IsScaledChart (p i) ℓ 8 A (Φ i) (G i))
    (hcov : ⋃ i, Φ i '' ball 0 1 = univ) : ∃ C : ℝ, 0 < C ∧ ∀ F : VF M, IsSmooth F →
      ENNReal.ofReal √(l2In F F)
        ≤ ENNReal.ofReal C * ∑ i, levelSource_loc 0 (hat ℓ (Φ i) (G i) F) := by
  choose C hC H using fun i => levelSource_chart_l2 (ha i)
  have hs : ∀ i, C i ≤ ∑ j, C j + 1 := fun i =>
    (Finset.single_le_sum (f := C) (fun j _ => (hC j).le) (Finset.mem_univ i)).trans (by linarith)
  have h0 : 0 < ∑ j, C j + 1 := by
    have := Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => (hC j).le
    linarith
  refine ⟨√(∑ j, C j + 1), Real.sqrt_pos.2 h0, fun F hF => ?_⟩
  refine levelSource_sum_charts hcov (levelSource_inner_continuous hF hF)
    (fun x => real_inner_self_nonneg) h0.le fun i => (H i F hF).trans ?_
  gcongr
  exact hs i

theorem levelSource_h1_charts (ha : ∀ i, IsScaledChart (p i) ℓ 8 A (Φ i) (G i))
    (hcov : ⋃ i, Φ i '' ball 0 1 = univ) : ∃ C : ℝ, 0 < C ∧ ∀ F : VF M, IsSmooth F →
      ENNReal.ofReal √(h1In F F)
        ≤ ENNReal.ofReal C * ∑ i, levelSource_loc 1 (hat ℓ (Φ i) (G i) F) := by
  choose C hC H using fun i => levelSource_chart_l2 (ha i)
  choose C' hC' H' using fun i => levelSource_chart_rot (ha i)
  have hs : ∀ i, C' i + C i ≤ ∑ j, (C' j + C j) + 1 := fun i =>
    (Finset.single_le_sum (f := fun j => C' j + C j) (fun j _ => (add_pos (hC' j) (hC j)).le)
      (Finset.mem_univ i)).trans (by linarith)
  have h0 : 0 < ∑ j, (C' j + C j) + 1 := by
    have := Finset.sum_nonneg (s := Finset.univ)
      fun j (_ : j ∈ Finset.univ) => (add_pos (hC' j) (hC j)).le
    linarith
  refine ⟨√(∑ j, (C' j + C j) + 1), Real.sqrt_pos.2 h0, fun F hF => ?_⟩
  have c1 := levelSource_twoInner_continuous hF hF
  have c2 := levelSource_inner_continuous hF hF
  have h1 : h1In F F = ∫ x, (twoInner (rot F x) (rot F x) + ⟪F x, F x⟫_ℝ) ∂(vol M) := by
    rw [integral_add (volume_integrable c1) (volume_integrable c2)]
    rfl
  rw [h1]
  refine levelSource_sum_charts hcov (c1.add c2)
    (fun x => add_nonneg (levelSource_twoInner_nonneg _) real_inner_self_nonneg) h0.le fun i => ?_
  calc _ = ∫⁻ x in Φ i '' ball 0 1, ENNReal.ofReal (twoInner (rot F x) (rot F x)) ∂(vol M)
        + ∫⁻ x in Φ i '' ball 0 1, ENNReal.ofReal ⟪F x, F x⟫_ℝ ∂(vol M) := by
        rw [← lintegral_add_left c1.measurable.ennreal_ofReal]
        refine lintegral_congr fun x => ?_
        exact ENNReal.ofReal_add (levelSource_twoInner_nonneg _) real_inner_self_nonneg
    _ ≤ ENNReal.ofReal (C' i) * levelSource_loc 1 (hat ℓ (Φ i) (G i) F) ^ 2
        + ENNReal.ofReal (C i) * levelSource_loc 1 (hat ℓ (Φ i) (G i) F) ^ 2 := by
        refine add_le_add (H' i F hF) ((H i F hF).trans ?_)
        gcongr
        exact levelSource_loc_mono (by norm_num) _
    _ = ENNReal.ofReal (C' i + C i) * levelSource_loc 1 (hat ℓ (Φ i) (G i) F) ^ 2 := by
        rw [ENNReal.ofReal_add (hC' i).le (hC i).le, add_mul]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (hs i)) le_rfl

variable {𝓜 : EnergyModel M} {J : 𝓜.H →L[ℝ] 𝓜.H} {T N D' : ℝ → 𝓜.H →L[ℝ] 𝓜.H}
  {U : 𝓜.V ≃ₗᵢ[ℝ] 𝓜.H}

/-- The iterated operator in all charts of an atlas. -/
theorem levelSource_sum_op (ha : ∀ i, IsScaledChart (p i) ℓ 8 A (Φ i) (G i)) (k m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : VF M, IsSmooth F →
      ∑ i, levelSource_loc m (hat ℓ (Φ i) (G i) (levelSource_op^[k] F))
        ≤ ENNReal.ofReal C * ∑ i, levelSource_loc (m + 2 * k) (hat ℓ (Φ i) (G i) F) := by
  choose C hC H using fun i => levelSource_loc_op_iter (ha i) k m
  have hs : ∀ i, C i ≤ ∑ j, C j + 1 := fun i =>
    (Finset.single_le_sum (f := C) (fun j _ => (hC j).le) (Finset.mem_univ i)).trans (by linarith)
  have h0 : 0 < ∑ j, C j + 1 := by
    have := Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => (hC j).le
    linarith
  refine ⟨∑ j, C j + 1, h0, fun F hF => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (H i F hF).trans ?_
  gcongr
  exact hs i

/-- The preimage of the projection under `J^m` is bounded by derivatives in the charts. -/
theorem levelSource_reverse (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v))
    (ha : ∀ i, IsScaledChart (p i) ℓ 8 A (Φ i) (G i)) (hcov : ⋃ i, Φ i '' ball 0 1 = univ)
    (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ F : VF M, IsSmooth F → ∃ z : 𝓜.H,
      levelSource_Rep 𝓜 F ((J ^ m) z) ∧ ENNReal.ofReal ‖z‖
        ≤ ENNReal.ofReal C * ∑ i, levelSource_loc m (hat ℓ (Φ i) (G i) F) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨C₁, h1, H1⟩ := levelSource_l2_charts ha hcov
    obtain ⟨C₂, h2, H2⟩ := levelSource_sum_op ha k 0
    refine ⟨C₁ * C₂, by positivity, fun F hFs => ?_⟩
    obtain ⟨z, hz, hn⟩ := (levelSource_lift hF hU k hFs).1
    refine ⟨z, hz, (ENNReal.ofReal_le_ofReal hn).trans ((H1 _ (levelSource_op_iter hFs k)).trans ?_)⟩
    rw [ENNReal.ofReal_mul h1.le, mul_assoc]
    gcongr
    simpa using H2 F hFs
  · obtain ⟨C₁, h1, H1⟩ := levelSource_h1_charts ha hcov
    obtain ⟨C₂, h2, H2⟩ := levelSource_sum_op ha k 1
    refine ⟨C₁ * C₂, by positivity, fun F hFs => ?_⟩
    obtain ⟨z, hz, hn⟩ := (levelSource_lift hF hU k hFs).2
    refine ⟨z, hz, (ENNReal.ofReal_le_ofReal hn).trans ((H1 _ (levelSource_op_iter hFs k)).trans ?_)⟩
    rw [ENNReal.ofReal_mul h1.le, mul_assoc]
    gcongr
    simpa only [add_comm 1 (2 * k)] using H2 F hFs

end Atlas

end ClosedNS
