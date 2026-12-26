-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Interior.Pair

/-!
# Estimates in one chart at a fixed time

Weighted square integrals on the manifold against Sobolev norms of the field cut off in a chart,
and the local elliptic estimate for solenoidal fields.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

open Flat (levelChart_Dom levelChart_T sobE)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {p : M} {ℓ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E} {V : Set M} {η χ : M → ℝ}

theorem interior_ball_le : ball (0 : E) 1 ⊆ ball 0 8 := ball_subset_ball (by norm_num)

theorem interior_supp (hV : V ⊆ Φ '' ball 0 1) (h : interior_Cut V χ) :
    tsupport χ ⊆ Φ '' ball 0 8 :=
  h.supp.trans (hV.trans (image_mono interior_ball_le))

/-- The norm of order `m` of the field `χ X` in the chart. -/
def interior_N (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (m : ℕ) (χ : M → ℝ) (X : VF M) : ℝ :=
  (sobE m (levelChart_cut ℓ 8 Φ G χ X)).toReal

theorem interior_N_nonneg (m : ℕ) (χ : M → ℝ) (X : VF M) : 0 ≤ interior_N ℓ Φ G m χ X :=
  ENNReal.toReal_nonneg

theorem interior_cut_mem (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hχ : interior_Cut V χ) {X : VF M} (hX : IsSmooth X) :
    levelChart_cut ℓ 8 Φ G χ X ∈ levelChart_T (levelChart_K 8 Φ χ) E :=
  levelChart_cut_mem h hχ.smooth (interior_supp hV hχ) hX

theorem interior_K_compact (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hχ : interior_Cut V χ) : IsCompact (levelChart_K 8 Φ χ) :=
  levelChart_K_compact h (interior_supp hV hχ)

theorem interior_fin (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hχ : interior_Cut V χ) (m : ℕ) {X : VF M} (hX : IsSmooth X) :
    sobE m (levelChart_cut ℓ 8 Φ G χ X) ≠ ⊤ :=
  interior_sobE_fin (interior_K_compact h hV hχ) m (interior_cut_mem h hV hχ hX)

theorem interior_N_mono (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hχ : interior_Cut V χ) {m n : ℕ} (hmn : m ≤ n) {X : VF M} (hX : IsSmooth X) :
    interior_N ℓ Φ G m χ X ≤ interior_N ℓ Φ G n χ X :=
  ENNReal.toReal_mono (interior_fin h hV hχ n hX) (Flat.levelChart_sobE_mono hmn _)

theorem interior_cut_cut (hp : interior_Pair V η χ) (X : VF M) :
    levelChart_cut ℓ 8 Φ G η (fun x => χ x • X x) = levelChart_cut ℓ 8 Φ G χ X := by
  rw [levelChart_cut, levelChart_cut, hp.mul_eq]

theorem interior_l2Sq (hχ : interior_Cut V χ) {X : VF M} (hX : IsSmooth X) :
    l2Sq (fun x => χ x • X x) = ENNReal.ofReal (interior_L χ X) := by
  rw [levelChart_l2Sq (interior_smul_smooth hχ.smooth hX), interior_L_eq]

/-- The norm of order zero is bounded by the weighted square integral. -/
theorem interior_N_zero_le (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) : ∃ C : ℝ, 0 < C ∧ ∀ X : VF M, IsSmooth X →
      interior_N ℓ Φ G 0 χ X ≤ C * √(interior_L χ X) := by
  obtain ⟨C, hC, hb⟩ := levelChart_base_zero h hp.outer.smooth (interior_supp hV hp.outer)
  refine ⟨√C, Real.sqrt_pos.2 hC, fun X hX => ?_⟩
  have hs := interior_smul_smooth hp.inner.smooth hX
  have h1 := (hb _ hs).1
  have h2 := interior_cut_mem h hV hp.inner hX
  rw [interior_cut_cut hp, interior_l2Sq hp.inner hX, ← ENNReal.ofReal_mul hC.le] at h1
  rw [interior_N, Flat.levelChart_sobE_zero h2.1, ← Real.sqrt_mul hC.le]
  exact interior_eLp_le h2.1.continuous h1

/-- The norm of order one of a solenoidal field that is cut off. -/
theorem interior_N_one_le (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) : ∃ C : ℝ, 0 < C ∧ ∀ X : Sol M,
      interior_N ℓ Φ G 1 χ X.1 ≤ C * √(interior_R χ X.1 + interior_L η X.1) := by
  obtain ⟨C, hC, hb⟩ := levelChart_base_zero h hp.outer.smooth (interior_supp hV hp.outer)
  obtain ⟨C₁, hC₁, hg⟩ := gaffney (M := M)
  obtain ⟨C₂, hC₂, he⟩ := hp.energy_le
  set B := C * (C₁ + 1) * C₂ with hB
  have hB0 : 0 < B := by positivity
  refine ⟨2 * √B, by positivity, fun X => ?_⟩
  have hX := X.2.1
  have hs := interior_smul_smooth hp.inner.smooth hX
  have h2 := interior_cut_mem h hV hp.inner hX
  have hK := interior_K_compact h hV hp.inner
  set Z : VF M := fun x => χ x • X.1 x with hZ
  have e0 := he X
  have hF : 0 ≤ interior_R χ X.1 + interior_L η X.1 :=
    add_nonneg (interior_R_nonneg _ _) (interior_L_nonneg _ _)
  have e1 : l2Sq Z ≤ ENNReal.ofReal (fullEnergy Z) := by
    rw [levelChart_l2Sq hs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc : Continuous fun x => twoInner (rot Z x) (rot Z x) + divg Z x ^ 2 + ‖Z x‖ ^ 2 :=
      ((levelChart_twoInner_continuous hs hs).add ((divg_smooth hs).continuous.pow 2)).add
        (levelChart_normSq_continuous hs)
    refine integral_mono (regular_inner_int hs hs) (volume_integrable hc) fun x => ?_
    simp only [real_inner_self_eq_norm_sq]
    have := regular_two_nonneg (rot Z x)
    nlinarith [sq_nonneg (divg Z x)]
  have e2 : ENNReal.ofReal C * (gradSq Z + l2Sq Z)
      ≤ ENNReal.ofReal (B * (interior_R χ X.1 + interior_L η X.1)) := by
    have hE : 0 ≤ fullEnergy Z := integral_nonneg fun x => by
      have := regular_two_nonneg (rot Z x)
      positivity
    calc _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (C₁ * fullEnergy Z)
          + ENNReal.ofReal (fullEnergy Z)) := by gcongr; exact hg Z hs
      _ = ENNReal.ofReal (C * (C₁ + 1) * fullEnergy Z) := by
          rw [← ENNReal.ofReal_add (by positivity) hE, ← ENNReal.ofReal_mul hC.le]
          congr 1
          ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hB, mul_assoc (C * (C₁ + 1))]
          exact mul_le_mul_of_nonneg_left e0 (by positivity)
  obtain ⟨b1, b2⟩ := hb Z hs
  rw [interior_cut_cut hp] at b1 b2
  have c1 := interior_eLp_le h2.1.continuous (b1.trans ((mul_le_mul' le_rfl le_add_self).trans e2))
  have c2 := interior_eLp_le (h2.1.continuous_fderiv (by simp)) (b2.trans e2)
  have hf : fderiv ℝ (levelChart_cut ℓ 8 Φ G χ X.1) ∈ levelChart_T (levelChart_K 8 Φ χ) _ :=
    Flat.levelChart_fderiv_mem h2
  rw [interior_N, Flat.levelChart_sobE_succ 0 h2.1, Flat.levelChart_sobE_zero hf.1,
    ENNReal.toReal_add (interior_eLp_fin hK 2 h2) (interior_eLp_fin hK 2 hf)]
  rw [Real.sqrt_mul hB0.le] at c1 c2
  linarith

/-- An integral over the manifold in terms of a function in the chart. -/
theorem interior_push_le (h : IsScaledChart p ℓ 8 A Φ G) {f : M → ℝ} (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x) (hs : ∀ x, x ∉ Φ '' ball 0 8 → f x = 0) {g : E → E} (hg : Continuous g)
    (hc : HasCompactSupport g) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ y ∈ ball (0 : E) 8, f (Φ y) ≤ C * ‖g y‖ ^ 2) :
    ∫ x, f x ∂(vol M) ≤ 2 * ℓ ^ 3 * C * (eLpNorm g 2 volume).toReal ^ 2 := by
  have hℓ := h.scale_pos
  have hi : Integrable (fun y => ‖g y‖ ^ 2) (volume : Measure E) :=
    Flat.levelChart_integrable_sq hg hc
  rw [chart_integral h hf.measurable hs, ← interior_sq_eq hg hc]
  have h1 : ∫ y in ball (0 : E) 8, f (Φ y) * dens G y
      ≤ ∫ y in ball (0 : E) 8, 2 * C * ‖g y‖ ^ 2 := by
    refine integral_mono_of_nonneg ?_ (hi.integrableOn.const_mul _) ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact mul_nonneg (h0 _) (levelSource_dens_pos h hy).le
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have h2 := ((chart_dens h).2 y hy).2
      have h3 := levelSource_dens_pos h hy
      calc f (Φ y) * dens G y ≤ (C * ‖g y‖ ^ 2) * 2 :=
            mul_le_mul (hle y hy) h2 h3.le (by positivity)
        _ = _ := by ring
  have h2 : ∫ y in ball (0 : E) 8, 2 * C * ‖g y‖ ^ 2 ≤ 2 * C * ∫ y, ‖g y‖ ^ 2 := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hi (ae_of_all _ fun y => by positivity)) (by positivity)
  calc _ ≤ ℓ ^ 3 * (2 * C * ∫ y, ‖g y‖ ^ 2) := by
        gcongr
        exact h1.trans h2
    _ = _ := by ring

theorem interior_hat_ge (h : IsScaledChart p ℓ 8 A Φ G) (X : VF M) {y : E} (hy : y ∈ ball 0 8) :
    ‖X (Φ y)‖ ^ 2 ≤ 5 * ℓ⁻¹ * ‖hat ℓ Φ G X y‖ ^ 2 := by
  have hℓ := h.scale_pos
  have hd := levelSource_dens_pos h hy
  have h1 : (dens G y)⁻¹ ^ 2 ≤ 4 := by
    have h2 : (dens G y)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hd two_pos]
      linarith [((chart_dens h).2 y hy).1]
    nlinarith [inv_nonneg.2 hd.le]
  have h2 := (chartCalc_inner_G_ge h hy (hat ℓ Φ G X y))
  have h3 : 0 ≤ ⟪G y (hat ℓ Φ G X y), hat ℓ Φ G X y⟫_ℝ := le_trans (by positivity) h2.1
  rw [chart_norm_sq h X hy]
  calc _ ≤ ℓ⁻¹ * 4 * (5 / 4 * ‖hat ℓ Φ G X y‖ ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2.2 h3 (by positivity)
    _ = _ := by ring

theorem interior_off (hχ : interior_Cut V χ) (hV : V ⊆ Φ '' ball 0 1) {x : M}
    (hx : x ∉ Φ '' ball 0 8) : x ∉ tsupport χ := fun h1 => hx (interior_supp hV hχ h1)

/-- The weighted square integral is bounded by the norm of order zero. -/
theorem interior_L_le (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hχ : interior_Cut V χ) : ∃ C : ℝ, 0 < C ∧ ∀ X : VF M, IsSmooth X →
      interior_L χ X ≤ C * interior_N ℓ Φ G 0 χ X ^ 2 := by
  have hℓ := h.scale_pos
  refine ⟨2 * ℓ ^ 3 * (5 * ℓ⁻¹), by positivity, fun X hX => ?_⟩
  have h2 := interior_cut_mem h hV hχ hX
  rw [interior_N, Flat.levelChart_sobE_zero h2.1]
  refine interior_push_le h (interior_L_cont hχ.smooth hX) (fun x => by positivity) (fun x hx => ?_)
    h2.1.continuous (interior_compact (interior_K_compact h hV hχ) h2) (by positivity)
    fun y hy => ?_
  · rw [image_eq_zero_of_notMem_tsupport (interior_off hχ hV hx)]
    ring
  · rw [levelChart_cut_apply hy, levelChart_rest, indicator_of_mem hy, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    calc _ ≤ χ (Φ y) ^ 2 * (5 * ℓ⁻¹ * ‖hat ℓ Φ G X y‖ ^ 2) := by
          gcongr
          exact interior_hat_ge h X hy
      _ = _ := by ring

/-! ### The curl in the chart -/

theorem interior_curl_mem (h : IsScaledChart p ℓ 8 A Φ G) {K : Set E} (hK : K ⊆ ball 0 8)
    {v : E → E} (hv : v ∈ levelChart_T K E) : chartCurl G v ∈ levelChart_T K E := by
  obtain ⟨h1, h2⟩ := Flat.levelChart_clm_mem isOpen_ball hK (levelChart_mat_smooth h) hv
  refine ⟨Flat.heatPot_curlL.contDiff.comp (h1.fderiv_right (m := ∞) (by simp)), ?_⟩
  refine (closure_minimal (fun y hy => ?_) (isClosed_tsupport _)).trans h2
  by_contra h3
  exact hy (levelSource_curl_zero h3)

theorem interior_curl_dom (h : IsScaledChart p ℓ 8 A Φ G) {K : Set E} (hKc : IsCompact K)
    (hK : K ⊆ ball 0 8) (m : ℕ) : levelChart_Dom (levelChart_T K E)
      (fun v => sobE m (chartCurl G v)) (sobE (m + 1)) := by
  have hmem := fun v (hv : v ∈ levelChart_T K E) =>
    Flat.levelChart_clm_mem isOpen_ball hK (levelChart_mat_smooth h) hv
  refine Flat.levelChart_dom_trans (Flat.levelChart_dom_const (C := ‖Flat.heatPot_curlL‖ₑ)
    (Y := fun v => sobE (m + 1) fun y => mat G y (v y)) eNorm_ne_top fun v hv => ?_)
    (Flat.levelChart_dom_clm (m + 1) isOpen_ball hKc hK (levelChart_mat_smooth h))
  have h1 := (hmem v hv).1
  refine (Flat.levelChart_sobE_clm m Flat.heatPot_curlL
    (h1.fderiv_right (m := ∞) (by simp))).trans ?_
  gcongr
  rw [Flat.levelChart_sobE_succ m h1]
  exact le_add_self

/-- The weighted square integral of the two-form is bounded by the norm of order one. -/
theorem interior_R_le (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) : ∃ C : ℝ, 0 < C ∧ ∀ X : VF M, IsSmooth X →
      interior_R χ X ≤ C * (interior_N ℓ Φ G 1 χ X ^ 2 + interior_L η X) := by
  have hℓ := h.scale_pos
  have hχ := hp.inner
  have hK := interior_K_compact h hV hχ
  obtain ⟨C₁, hC₁, h1⟩ := hp.rot_le
  obtain ⟨C₂, hC₂, h2⟩ := interior_dom_real (interior_curl_dom h hK levelChart_K_subset 0)
    fun v hv => interior_sobE_fin hK 1 hv
  set B := 2 * ℓ ^ 3 * (8 * ℓ⁻¹ ^ 3) * C₂ ^ 2 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨C₁ * (B + 1), by positivity, fun X hX => (h1 X hX).trans ?_⟩
  have hs := interior_smul_smooth hχ.smooth hX
  have hm := interior_cut_mem h hV hχ hX
  have hcm := interior_curl_mem h levelChart_K_subset hm
  have h3 := h2 _ hm
  rw [Flat.levelChart_sobE_zero hcm.1] at h3
  have h4 := interior_push_le h (levelChart_twoInner_continuous hs hs)
    (fun x => regular_two_nonneg _) (fun x hx => ?_) hcm.1.continuous (interior_compact hK hcm)
    (C := 8 * ℓ⁻¹ ^ 3) (by positivity) fun y hy => ?_
  · have h5 := pow_le_pow_left₀ ENNReal.toReal_nonneg h3 2
    have h6 := interior_L_nonneg η X
    have h7 : 0 ≤ interior_N ℓ Φ G 1 χ X ^ 2 := sq_nonneg _
    have h8 : ∫ x, twoInner (rot (fun x => χ x • X x) x) (rot (fun x => χ x • X x) x) ∂(vol M)
        ≤ B * interior_N ℓ Φ G 1 χ X ^ 2 := by
      refine h4.trans ?_
      rw [hB, mul_assoc _ (C₂ ^ 2), ← mul_pow]
      gcongr
      exact h3
    rw [mul_assoc]
    gcongr
    nlinarith
  · rw [levelChart_rot_zero hs]
    · simp [twoInner]
    · filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds (interior_off hχ hV hx)]
        with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  · have h5 : chartCurl G (hat ℓ Φ G fun x => χ x • X x) y
        = chartCurl G (levelChart_cut ℓ 8 Φ G χ X) y := by
      refine levelSource_curl_congr ?_
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [levelChart_cut, indicator_of_mem hz]
    have h6 : (dens G y)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (levelSource_dens_pos h hy) two_pos]
      linarith [((chart_dens h).2 y hy).1]
    rw [chart_twoInner h hs hs hy, h5]
    calc _ ≤ ℓ⁻¹ ^ 3 * (dens G y)⁻¹ * (4 * ‖chartCurl G (levelChart_cut ℓ 8 Φ G χ X) y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (levelSource_mat_bound h hy _)
            (mul_nonneg (by positivity) (inv_nonneg.2 (levelSource_dens_pos h hy).le))
      _ ≤ ℓ⁻¹ ^ 3 * 2 * (4 * ‖chartCurl G (levelChart_cut ℓ 8 Φ G χ X) y‖ ^ 2) := by gcongr
      _ = _ := by ring

/-- The cutoff of the smaller weight is a product with that of the larger weight. -/
theorem interior_cut_rest (hp : interior_Pair V η χ) (X : VF M) (y : E) :
    levelChart_cut ℓ 8 Φ G χ X y
      = levelChart_rest 8 Φ χ y • levelChart_cut ℓ 8 Φ G η X y := by
  by_cases hy : y ∈ ball (0 : E) 8
  · rw [levelChart_cut_apply hy, levelChart_cut_apply hy, smul_smul]
    congr 1
    rw [levelChart_rest, levelChart_rest, indicator_of_mem hy, indicator_of_mem hy]
    by_cases h1 : Φ y ∈ tsupport χ
    · rw [hp.one_at h1, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
  · simp only [levelChart_cut, levelChart_rest, indicator_of_notMem hy, smul_zero]

theorem interior_smaller_dom (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) (m : ℕ) : levelChart_Dom {X : VF M | IsSmooth X}
      (fun X => sobE m (levelChart_cut ℓ 8 Φ G χ X))
      (fun X => sobE m (levelChart_cut ℓ 8 Φ G η X)) := by
  obtain ⟨hr, -⟩ := levelChart_rest_mem h hp.inner.smooth (interior_supp hV hp.inner)
  refine Flat.levelChart_dom_trans (Flat.levelChart_dom_of_le
    (Y := fun X : VF M => sobE m fun y => levelChart_rest 8 Φ χ y
      • levelChart_cut ℓ 8 Φ G η X y) fun X _ =>
        le_of_eq (congrArg _ (funext fun y => interior_cut_rest hp X y)))
    (Flat.levelChart_dom_comp (Flat.levelChart_dom_fun (F := E) m isOpen_ball
      (interior_K_compact h hV hp.outer) levelChart_K_subset hr.contDiffOn)
      (φ := fun X : VF M => levelChart_cut ℓ 8 Φ G η X) (s := {X : VF M | IsSmooth X})
      fun X hX => interior_cut_mem h hV hp.outer hX)

/-- The local elliptic estimate for solenoidal fields. -/
theorem interior_N_two_le (h : IsScaledChart p ℓ 8 A Φ G) (hsmall : A * ℓ * 8 ≤ 1 / 100)
    (hV : V ⊆ Φ '' ball 0 1) (hp : interior_Pair V η χ) : ∃ C : ℝ, 0 < C ∧ ∀ u : Sol M,
      interior_N ℓ Φ G 2 χ u.1 ≤ C * (√(interior_L χ (codiff (rot u.1))) + √(interior_L χ u.1)
        + interior_N ℓ Φ G 1 η u.1) := by
  obtain ⟨a, c₂, c₁, c₀, ha, hclose, hc₂, hc₁, hc₀, hform⟩ :=
    levelChart_formula h hsmall hp.inner.smooth (interior_supp hV hp.inner) hp.outer.smooth
      (interior_supp hV hp.outer) hp.one hp.outer.range
  have hKχ := interior_K_compact h hV hp.inner
  have hKη := interior_K_compact h hV hp.outer
  have hmχ := fun u : Sol M => interior_cut_mem h hV hp.inner u.2.1
  have hmη := fun u : Sol M => interior_cut_mem h hV hp.outer u.2.1
  obtain ⟨C₀, hC₀, hz⟩ := interior_N_zero_le h hV hp
  set n : Sol M → ℝ≥0∞ := fun u => sobE 0 (levelChart_cut ℓ 8 Φ G χ (levelChart_op u).1)
    + sobE 1 (levelChart_cut ℓ 8 Φ G η u.1) with hn
  have t₂ : levelChart_Dom (univ : Set (Sol M)) (fun u => sobE 0 fun y =>
      c₂ y • levelChart_cut ℓ 8 Φ G χ (levelChart_op u).1 y) n := by
    refine Flat.levelChart_dom_trans (Flat.levelChart_dom_comp
      (Flat.levelChart_dom_fun (F := E) 0 isOpen_ball hKχ levelChart_K_subset hc₂)
      (φ := fun u : Sol M => levelChart_cut ℓ 8 Φ G χ (levelChart_op u).1)
      (s := univ) fun u _ => hmχ _) ?_
    exact Flat.levelChart_dom_of_le fun u _ => le_self_add
  have t₁ : levelChart_Dom (univ : Set (Sol M)) (fun u => sobE 0 fun y =>
      c₁ y (fderiv ℝ (levelChart_cut ℓ 8 Φ G η u.1) y)) n := by
    refine Flat.levelChart_dom_trans (Flat.levelChart_dom_comp
      (Flat.levelChart_dom_clm (F := E →L[ℝ] E) (F' := E) 0 isOpen_ball hKη levelChart_K_subset hc₁)
      (φ := fun u : Sol M => fderiv ℝ (levelChart_cut ℓ 8 Φ G η u.1))
      (s := univ) fun u _ => Flat.levelChart_fderiv_mem (hmη _)) ?_
    refine Flat.levelChart_dom_of_le fun u _ => ?_
    rw [hn]
    simp only
    rw [Flat.levelChart_sobE_succ 0 (hmη u).1]
    exact le_add_self.trans le_add_self
  have t₀ : levelChart_Dom (univ : Set (Sol M)) (fun u => sobE 0 fun y =>
      c₀ y (levelChart_cut ℓ 8 Φ G η u.1 y)) n := by
    refine Flat.levelChart_dom_trans (Flat.levelChart_dom_comp
      (Flat.levelChart_dom_clm (F := E) (F' := E) 0 isOpen_ball hKη levelChart_K_subset hc₀)
      (φ := fun u : Sol M => levelChart_cut ℓ 8 Φ G η u.1) (s := univ) fun u _ => hmη _) ?_
    exact Flat.levelChart_dom_of_le fun u _ =>
      (Flat.levelChart_sobE_mono zero_le_one _).trans le_add_self
  have tQ : levelChart_Dom (univ : Set (Sol M)) (fun u => sobE 0
      (Flat.levelChart_Q a (levelChart_cut ℓ 8 Φ G χ u.1))) n :=
    Flat.levelChart_dom_three 0 (fun u _ => funext (hform u))
      (fun u _ => (Flat.levelChart_fun_mem isOpen_ball levelChart_K_subset hc₂
        (hmχ (levelChart_op u))).1)
      (fun u _ => (Flat.levelChart_clm_mem isOpen_ball levelChart_K_subset hc₁
        (Flat.levelChart_fderiv_mem (hmη u))).1)
      (fun u _ => (Flat.levelChart_clm_mem isOpen_ball levelChart_K_subset hc₀ (hmη u)).1)
      t₂ t₁ t₀
  have tl : levelChart_Dom (univ : Set (Sol M))
      (fun u => sobE 1 (levelChart_cut ℓ 8 Φ G χ u.1)) n :=
    Flat.levelChart_dom_trans (Flat.levelChart_dom_comp (interior_smaller_dom h hV hp 1)
      (φ := fun u : Sol M => u.1) (s := univ) fun u _ => u.2.1)
      (Flat.levelChart_dom_of_le fun u _ => le_add_self)
  have tot : levelChart_Dom (univ : Set (Sol M))
      (fun u => sobE 2 (levelChart_cut ℓ 8 Φ G χ u.1)) n :=
    Flat.levelChart_dom_trans (Flat.levelChart_dom_comp
      (Flat.levelChart_elliptic ha hclose hKχ 0)
      (φ := fun u : Sol M => levelChart_cut ℓ 8 Φ G χ u.1) (s := univ) fun u _ => hmχ _)
      (Flat.levelChart_dom_add tQ tl)
  have fin0 := fun u : Sol M => interior_fin h hV hp.inner 0 (levelChart_op u).2.1
  have fin1 := fun u : Sol M => interior_fin h hV hp.outer 1 u.2.1
  obtain ⟨C, hC, H⟩ := interior_dom_real tot fun u _ => ENNReal.add_ne_top.2 ⟨fin0 u, fin1 u⟩
  refine ⟨C * (2 * C₀ + 1), by positivity, fun u => (H u (mem_univ u)).trans ?_⟩
  rw [hn]
  simp only
  rw [ENNReal.toReal_add (fin0 u) (fin1 u)]
  have h1 := hz _ (levelChart_op u).2.1
  have hj : IsSmooth (codiff (rot u.1)) := codiff_smooth (rot_smooth u.2.1)
  have h2 : √(interior_L χ (levelChart_op u).1)
      ≤ 2 * (√(interior_L χ (codiff (rot u.1))) + √(interior_L χ u.1)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (interior_L_add hp.inner.smooth hj u.2.1).trans ?_⟩
    have e1 := Real.sq_sqrt (interior_L_nonneg χ (codiff (rot u.1)))
    have e2 := Real.sq_sqrt (interior_L_nonneg χ u.1)
    have e3 := mul_nonneg (Real.sqrt_nonneg (interior_L χ (codiff (rot u.1))))
      (Real.sqrt_nonneg (interior_L χ u.1))
    nlinarith
  have h3 := interior_N_nonneg (ℓ := ℓ) (Φ := Φ) (G := G) 1 η u.1
  have e1 := Real.sqrt_nonneg (interior_L χ (codiff (rot u.1)))
  have e2 := Real.sqrt_nonneg (interior_L χ u.1)
  change C * (interior_N ℓ Φ G 0 χ (levelChart_op u).1 + interior_N ℓ Φ G 1 η u.1) ≤ _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 hC₀.le)
  nlinarith [mul_nonneg hC₀.le h3]

end ClosedNS
