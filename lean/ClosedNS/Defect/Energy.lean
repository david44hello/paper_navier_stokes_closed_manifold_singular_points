-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Form

/-!
# Fields in charts as elements of the energy space

The inner products, the norm and the quadratic source for the elements of `V` that come from
fields with support in one chart, and the size of a test field seen in the chart.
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
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

variable (𝓜 : EnergyModel M) {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V}

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E} {V V' : E → E}

theorem defect_ofField (h : IsScaledChart p ℓ ρ A Φ G) (hV : Flat.IsTestField (ball 0 ρ) V) :
    𝓜.ofField (push ℓ ρ Φ G V) = 𝓜.toV ⟨push ℓ ρ Φ G V, defect_push_sol h hV⟩ :=
  dif_pos (defect_push_sol h hV)

theorem defect_push_sub (y : M) :
    push ℓ ρ Φ G (fun z => V z - V' z) y = push ℓ ρ Φ G V y - push ℓ ρ Φ G V' y := by
  by_cases hy : y ∈ Φ '' ball 0 ρ
  · set z := Function.invFunOn Φ (ball 0 ρ) y with hz
    set c : ℝ := ℓ ^ (-(3 / 2) : ℝ) * (dens G z)⁻¹ with hc
    let L : E →L[ℝ] E := mfderiv (𝓡 3) (𝓡 3) Φ z
    have e : ∀ U : E → E, push ℓ ρ Φ G U y = (c • L (U z) : E) := fun U => if_pos hy
    have h1 : c • L (V z - V' z) = c • L (V z) - c • L (V' z) := by rw [map_sub, smul_sub]
    exact (e _).trans (h1.trans (congrArg₂ (fun v w : E => v - w) (e V).symm (e V').symm))
  · have e : ∀ U : E → E, push ℓ ρ Φ G U y = (0 : E) := fun U => if_neg hy
    exact (e _).trans ((sub_zero (0 : E)).symm.trans
      (congrArg₂ (fun v w : E => v - w) (e V).symm (e V').symm))

theorem defect_test_sub {ρ : ℝ} (hV : Flat.IsTestField (ball 0 ρ) V)
    (hV' : Flat.IsTestField (ball 0 ρ) V') : Flat.IsTestField (ball 0 ρ) fun z => V z - V' z := by
  refine ⟨hV.smooth.sub hV'.smooth, hV.compact.sub hV'.compact, ?_, fun x => ?_⟩
  · exact (tsupport_sub V V').trans (union_subset hV.support hV'.support)
  · have h1 := hV.smooth.differentiable (by simp) x
    have h2 := hV'.smooth.differentiable (by simp) x
    rw [Flat.heatPot_divg_eq, show fderiv ℝ (fun z => V z - V' z) x = fderiv ℝ V x - fderiv ℝ V' x
      from fderiv_sub h1 h2, map_sub, ← Flat.heatPot_divg_eq, ← Flat.heatPot_divg_eq,
      hV.div_free, hV'.div_free, sub_zero]

theorem defect_ofField_sub (h : IsScaledChart p ℓ ρ A Φ G)
    (hV : Flat.IsTestField (ball 0 ρ) V) (hV' : Flat.IsTestField (ball 0 ρ) V') :
    𝓜.ofField (push ℓ ρ Φ G V) - 𝓜.ofField (push ℓ ρ Φ G V')
      = 𝓜.ofField (push ℓ ρ Φ G fun z => V z - V' z) := by
  rw [defect_ofField 𝓜 h hV, defect_ofField 𝓜 h hV', defect_ofField 𝓜 h (defect_test_sub hV hV'),
    ← map_sub]
  congr 1
  exact Subtype.ext (funext fun y => (defect_push_sub y).symm)

variable [CompactSpace M]

theorem defect_ofField_l2 (h : IsScaledChart p ℓ ρ A Φ G) (hV : Flat.IsTestField (ball 0 ρ) V)
    (φ : Sol M) : ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G V)), 𝓜.toH φ⟫_ℝ
      = ℓ ^ 2 * ∫ y in ball (0 : E) ρ, ⟪mat G y (V y), hat ℓ Φ G φ.1 y⟫_ℝ := by
  rw [defect_ofField 𝓜 h hV, 𝓜.j_toV, 𝓜.inner_toH]
  exact defect_l2In h hV φ.2.1

theorem defect_ofField_h1 (h : IsScaledChart p ℓ ρ A Φ G) (hV : Flat.IsTestField (ball 0 ρ) V)
    (φ : Sol M) : ⟪𝓜.ofField (push ℓ ρ Φ G V), 𝓜.toV φ⟫_ℝ
      = (∫ y in ball (0 : E) ρ, ⟪mat G y (chartCurl G V y), chartCurl G (hat ℓ Φ G φ.1) y⟫_ℝ)
        + ℓ ^ 2 * ∫ y in ball (0 : E) ρ, ⟪mat G y (V y), hat ℓ Φ G φ.1 y⟫_ℝ := by
  rw [defect_ofField 𝓜 h hV, 𝓜.inner_toV, h1In, defect_l2In h hV φ.2.1]
  congr 1
  exact defect_rotIn h hV φ.2.1

theorem defect_ofField_norm (h : IsScaledChart p ℓ ρ A Φ G)
    (hV : Flat.IsTestField (ball 0 ρ) V) : ‖𝓜.ofField (push ℓ ρ Φ G V)‖ ^ 2
      = (∫ y in ball (0 : E) ρ, ⟪mat G y (chartCurl G V y), chartCurl G V y⟫_ℝ)
        + ℓ ^ 2 * ∫ y in ball (0 : E) ρ, ⟪mat G y (V y), V y⟫_ℝ := by
  have he := defect_ofField_h1 𝓜 h hV ⟨push ℓ ρ Φ G V, defect_push_sol h hV⟩
  rw [← defect_ofField 𝓜 h hV, real_inner_self_eq_norm_sq] at he
  rw [he]
  congr 1
  · refine setIntegral_congr_fun (s := ball (0 : E) ρ) measurableSet_ball fun y hy => ?_
    simp only [defect_chartCurl_congr (fun z hz => defect_hat_push h hV hz) hy]
  · congr 1
    refine setIntegral_congr_fun (s := ball (0 : E) ρ) measurableSet_ball fun y hy => ?_
    simp only [defect_hat_push h hV hy]

theorem defect_source_same (hQ : IsSource 𝓜 Q) (h : IsScaledChart p ℓ ρ A Φ G)
    (hV : Flat.IsTestField (ball 0 ρ) V) (φ : Sol M) :
    ⟪Q (𝓜.ofField (push ℓ ρ Φ G V)) (𝓜.ofField (push ℓ ρ Φ G V)), 𝓜.toV φ⟫_ℝ
      = - (ℓ ^ (1 / 2 : ℝ) * ∫ y in ball (0 : E) ρ, (dens G y)⁻¹ *
          ⟪cross (chartCurl G V y) (V y), hat ℓ Φ G φ.1 y⟫_ℝ) := by
  rw [defect_ofField 𝓜 h hV, hQ, ← defect_sourceIn h hV φ.2.1]

omit [CompactSpace M] in
/-- Fields with disjoint supports do not interact. -/
theorem defect_source_cross (hQ : IsSource 𝓜 Q) {p' : M} {Φ' : E → M} {G' : E → E →L[ℝ] E}
    (h : IsScaledChart p ℓ ρ A Φ G) (h' : IsScaledChart p' ℓ ρ A Φ' G')
    (hV : Flat.IsTestField (ball 0 ρ) V) (hV' : Flat.IsTestField (ball 0 ρ) V')
    (hd : Disjoint (Φ '' tsupport V) (Φ' '' tsupport V')) :
    Q (𝓜.ofField (push ℓ ρ Φ G V)) (𝓜.ofField (push ℓ ρ Φ' G' V')) = 0 := by
  refine 𝓜.dense_toV.eq_zero_of_inner_right ℝ fun φ => ?_
  rw [real_inner_comm, defect_ofField 𝓜 h hV, defect_ofField 𝓜 h' hV', hQ, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Φ '' tsupport V
  · simp only [defect_rot_push_off h' hV' (disjoint_left.1 hd hx)]
    exact inner_zero_left _
  · simp only [defect_push_off h hV hx, map_zero]
    exact inner_zero_left _

theorem defect_G_lower (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (v : E) :
    3 / 4 * ‖v‖ ^ 2 ≤ ⟪G y v, v⟫_ℝ := by
  have h1 : G y v = v + (G y - 1) v := by simp
  have h2 : |⟪(G y - 1) v, v⟫_ℝ| ≤ 1 / 4 * ‖v‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (by
      gcongr; exact ((G y - 1).le_opNorm v).trans (by gcongr; exact h.small y hy))
  rw [h1, inner_add_left, real_inner_self_eq_norm_sq]
  nlinarith [(abs_le.1 h2).1]

theorem defect_mat_upper (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (v : E) :
    ⟪mat G y v, v⟫_ℝ ≤ 5 / 2 * ‖v‖ ^ 2 := by
  have hd := (chart_dens h).2 y hy
  have hd0 : 0 < dens G y := by linarith [hd.1]
  have h1 : G y v = v + (G y - 1) v := by simp
  have h2 : ⟪(G y - 1) v, v⟫_ℝ ≤ 1 / 4 * ‖v‖ * ‖v‖ :=
    (real_inner_le_norm _ _).trans (by
      gcongr; exact ((G y - 1).le_opNorm v).trans (by gcongr; exact h.small y hy))
  have h3 : ⟪G y v, v⟫_ℝ ≤ 5 / 4 * ‖v‖ ^ 2 := by
    rw [h1, inner_add_left, real_inner_self_eq_norm_sq]; nlinarith
  have h4 : (dens G y)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hd0 (by norm_num)]; linarith [hd.1]
  have h5 : ⟪mat G y v, v⟫_ℝ = (dens G y)⁻¹ * ⟪G y v, v⟫_ℝ := by
    simp [mat, real_inner_smul_left]
  rw [h5]
  calc _ ≤ (dens G y)⁻¹ * (5 / 4 * ‖v‖ ^ 2) := by gcongr
    _ ≤ 2 * (5 / 4 * ‖v‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- The square integral over a ball of a test field seen in the chart. -/
theorem defect_dual (h : IsScaledChart p ℓ ρ A Φ G) {R : ℝ} (hR : R < ρ) (φ : Sol M) :
    √(∫ y in ball (0 : E) R, ‖hat ℓ Φ G φ.1 y‖ ^ 2) ≤ 2 * ℓ⁻¹ * ‖𝓜.toH φ‖ := by
  classical
  have hℓ := h.scale_pos
  have hfin : IsFiniteMeasure (vol M) := vol_finite
  have hφc : Continuous fun x : M => ⟪φ.1 x, φ.1 x⟫_ℝ := by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : M => ⟪φ.1 x, φ.1 x⟫_ℝ :=
      φ.2.1.inner_bundle φ.2.1
    exact h1.continuous
  have hφi : Integrable (fun x : M => ⟪φ.1 x, φ.1 x⟫_ℝ) (vol M) :=
    hφc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set U : Set M := Φ '' ball 0 R with hU
  have hUo : IsOpen U := h.isOpen_image _ (ball_subset_ball hR.le) isOpen_ball
  set f : M → ℝ := U.indicator fun x => ⟪φ.1 x, φ.1 x⟫_ℝ with hf
  have hle : ∫ x, f x ∂(vol M) ≤ ‖𝓜.toH φ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, 𝓜.inner_toH]
    exact integral_mono (hφi.indicator hUo.measurableSet) hφi fun x =>
      indicator_le_self' (fun _ _ => real_inner_self_nonneg) x
  rw [chart_integral h (hφc.measurable.indicator hUo.measurableSet) fun x hx =>
    indicator_of_notMem (fun hx' => hx (image_mono (ball_subset_ball hR.le) hx')) _] at hle
  have hsub : closedBall (0 : E) R ⊆ ball 0 ρ := closedBall_subset_ball hR
  have hphc : ContinuousOn (fun y => ‖hat ℓ Φ G φ.1 y‖ ^ 2) (closedBall 0 R) :=
    ((chart_hat_smooth h φ.2.1).continuousOn.mono hsub).norm.pow 2
  have hphi : IntegrableOn (fun y => ‖hat ℓ Φ G φ.1 y‖ ^ 2) (ball (0 : E) R) :=
    (hphc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hval : ∀ y ∈ ball (0 : E) R, f (Φ y) * dens G y
      = ℓ⁻¹ * (dens G y)⁻¹ * ⟪G y (hat ℓ Φ G φ.1 y), hat ℓ Φ G φ.1 y⟫_ℝ := fun y hy => by
    have hy' := ball_subset_ball hR.le hy
    have h1 : f (Φ y) = ⟪φ.1 (Φ y), φ.1 (Φ y)⟫_ℝ := indicator_of_mem (mem_image_of_mem _ hy) _
    have h2 := chart_norm_sq h φ.1 hy'
    have h3 := (defect_dens_pos h hy').ne'
    rw [h1, real_inner_self_eq_norm_sq, h2]
    field_simp
  have hoff : ∀ y ∈ ball (0 : E) ρ \ ball 0 R, f (Φ y) * dens G y = 0 := fun y hy => by
    have h0 : Φ y ∉ U := fun hx => by
      obtain ⟨z, hz, hzy⟩ := hx
      exact hy.2 (h.injOn (ball_subset_ball hR.le hz) hy.1 hzy ▸ hz)
    have h1 : f (Φ y) = 0 := indicator_of_notMem h0 _
    rw [h1, zero_mul]
  have hint : ∫ y in ball (0 : E) ρ, f (Φ y) * dens G y
      = ∫ y in ball (0 : E) R, ℓ⁻¹ * (dens G y)⁻¹
        * ⟪G y (hat ℓ Φ G φ.1 y), hat ℓ Φ G φ.1 y⟫_ℝ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
      (ball_subset_ball hR.le) hoff]
    exact setIntegral_congr_fun (s := ball (0 : E) R) measurableSet_ball hval
  have hci : IntegrableOn (fun y => ℓ⁻¹ * (dens G y)⁻¹
      * ⟪G y (hat ℓ Φ G φ.1 y), hat ℓ Φ G φ.1 y⟫_ℝ) (ball (0 : E) R) := by
    have hc1 := (chart_hat_smooth h φ.2.1).continuousOn
    have hc : ContinuousOn (fun y => ℓ⁻¹ * (dens G y)⁻¹
        * ⟪G y (hat ℓ Φ G φ.1 y), hat ℓ Φ G φ.1 y⟫_ℝ) (ball 0 ρ) :=
      (continuousOn_const.mul (defect_densInv_smooth h).continuousOn).mul
        (ContinuousOn.inner (𝕜 := ℝ) (h.smooth_G.continuousOn.clm_apply hc1) hc1)
    exact ((hc.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hlow : ∫ y in ball (0 : E) R, ℓ⁻¹ * (3 / 8) * ‖hat ℓ Φ G φ.1 y‖ ^ 2
      ≤ ∫ y in ball (0 : E) ρ, f (Φ y) * dens G y := by
    rw [hint]
    refine setIntegral_mono_on (hphi.const_mul _) hci measurableSet_ball fun y hy => ?_
    have hy' := ball_subset_ball hR.le hy
    have h1 := defect_G_lower h hy' (hat ℓ Φ G φ.1 y)
    have h2 : 1 / 2 ≤ (dens G y)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (defect_dens_pos h hy')]
      linarith [((chart_dens h).2 y hy').2]
    calc _ = ℓ⁻¹ * (1 / 2) * (3 / 4 * ‖hat ℓ Φ G φ.1 y‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  rw [integral_const_mul] at hlow
  set P2 := ∫ y in ball (0 : E) R, ‖hat ℓ Φ G φ.1 y‖ ^ 2 with hP2
  have h1 : ℓ ^ 3 * (ℓ⁻¹ * (3 / 8) * P2) ≤ ‖𝓜.toH φ‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hlow (by positivity)).trans hle
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h2 : ℓ ^ 3 * (ℓ⁻¹ * (3 / 8) * P2) = ℓ ^ 2 * (3 / 8) * P2 := by field_simp
  rw [h2] at h1
  have h3 : P2 ≤ (ℓ ^ 2 * (3 / 8))⁻¹ * ‖𝓜.toH φ‖ ^ 2 := by
    rw [le_inv_mul_iff₀ (by positivity)]; exact h1
  refine h3.trans ?_
  rw [mul_pow, mul_pow, mul_inv, inv_pow]
  have : 0 ≤ (ℓ ^ 2)⁻¹ * ‖𝓜.toH φ‖ ^ 2 := by positivity
  nlinarith

end ClosedNS
