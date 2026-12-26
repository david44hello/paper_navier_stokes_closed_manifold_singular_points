-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Interior.Static

/-!
# The transport term in a chart at a fixed time

The field `(rot u) u`, cut off in a chart, is a product of first derivatives of `u` and `u`. Its
norms of order zero and one are bounded by products of the norms of `u`.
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

/-- The derivative of the cutoff function falls on the curl. -/
def interior_S (Φ : E → M) (G : E → E →L[ℝ] E) (χ : M → ℝ) (y : E) : E →L[ℝ] E :=
  -(Flat.heatPot_curlL ∘L
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (fderiv ℝ (levelChart_rest 8 Φ χ) y)) ∘L mat G y)

theorem interior_S_apply (y e : E) : interior_S Φ G χ y e
    = -Flat.heatPot_curlL ((fderiv ℝ (levelChart_rest 8 Φ χ) y).smulRight (mat G y e)) := rfl

theorem interior_S_smooth (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hχ : interior_Cut V χ) : ContDiffOn ℝ ∞ (interior_S Φ G χ) (ball 0 8) := by
  have h1 := (levelChart_rest_mem h hχ.smooth (interior_supp hV hχ)).1
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (levelChart_rest 8 Φ χ)) := h1.fderiv_right (m := ∞) (by simp)
  refine contDiffOn_clm_apply.2 fun e => ?_
  simp only [interior_S_apply]
  exact (Flat.heatPot_curlL.contDiff.comp_contDiffOn (h2.contDiffOn.smulRight
    ((levelChart_mat_smooth h).clm_apply contDiffOn_const))).neg

/-- The first factor of the transport term. -/
def interior_q (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (η χ : M → ℝ) (u : VF M) (y : E) : E :=
  chartCurl G (levelChart_cut ℓ 8 Φ G χ u) y
    + interior_S Φ G χ y (levelChart_cut ℓ 8 Φ G η u y)

theorem interior_K_mono (hp : interior_Pair V η χ) : levelChart_K 8 Φ χ ⊆ levelChart_K 8 Φ η :=
  fun _ hy => ⟨hy.1, hp.supp_le hy.2⟩

theorem interior_T_mono {K K' : Set E} (h : K ⊆ K') {f : E → E} (hf : f ∈ levelChart_T K E) :
    f ∈ levelChart_T K' E := ⟨hf.1, hf.2.trans h⟩

theorem interior_T_add {K : Set E} (hK : IsClosed K) {f g : E → E} (hf : f ∈ levelChart_T K E)
    (hg : g ∈ levelChart_T K E) : (fun y => f y + g y) ∈ levelChart_T K E := by
  refine ⟨hf.1.add hg.1, closure_minimal (fun y hy => ?_) hK⟩
  by_contra h1
  refine hy ?_
  simp only
  rw [image_eq_zero_of_notMem_tsupport fun h2 => h1 (hf.2 h2),
    image_eq_zero_of_notMem_tsupport fun h2 => h1 (hg.2 h2), add_zero]

theorem interior_q_parts (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) {u : VF M} (hu : IsSmooth u) :
    chartCurl G (levelChart_cut ℓ 8 Φ G χ u) ∈ levelChart_T (levelChart_K 8 Φ η) E ∧
      (fun y => interior_S Φ G χ y (levelChart_cut ℓ 8 Φ G η u y))
        ∈ levelChart_T (levelChart_K 8 Φ η) E :=
  ⟨interior_T_mono (interior_K_mono hp)
      (interior_curl_mem h levelChart_K_subset (interior_cut_mem h hV hp.inner hu)),
    Flat.levelChart_clm_mem isOpen_ball levelChart_K_subset (interior_S_smooth h hV hp.inner)
      (interior_cut_mem h hV hp.outer hu)⟩

theorem interior_q_mem (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) {u : VF M} (hu : IsSmooth u) :
    interior_q ℓ Φ G η χ u ∈ levelChart_T (levelChart_K 8 Φ η) E := by
  obtain ⟨h1, h2⟩ := interior_q_parts h hV hp hu
  exact interior_T_add (interior_K_compact h hV hp.outer).isClosed h1 h2

theorem interior_q_le (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
      (sobE m (interior_q ℓ Φ G η χ u)).toReal
        ≤ C * (interior_N ℓ Φ G (m + 1) χ u + interior_N ℓ Φ G m η u) := by
  have hKχ := interior_K_compact h hV hp.inner
  have hKη := interior_K_compact h hV hp.outer
  set n : VF M → ℝ≥0∞ := fun u => sobE (m + 1) (levelChart_cut ℓ 8 Φ G χ u)
    + sobE m (levelChart_cut ℓ 8 Φ G η u) with hn
  have d1 : levelChart_Dom {u : VF M | IsSmooth u}
      (fun u => sobE m (chartCurl G (levelChart_cut ℓ 8 Φ G χ u))) n :=
    Flat.levelChart_dom_trans (Flat.levelChart_dom_comp
      (interior_curl_dom h hKχ levelChart_K_subset m)
      (φ := fun u : VF M => levelChart_cut ℓ 8 Φ G χ u) (s := {u : VF M | IsSmooth u})
      fun u hu => interior_cut_mem h hV hp.inner hu)
      (Flat.levelChart_dom_of_le fun u _ => le_self_add)
  have d2 : levelChart_Dom {u : VF M | IsSmooth u}
      (fun u => sobE m fun y => interior_S Φ G χ y (levelChart_cut ℓ 8 Φ G η u y)) n :=
    Flat.levelChart_dom_trans (Flat.levelChart_dom_comp
      (Flat.levelChart_dom_clm (F := E) (F' := E) m isOpen_ball hKη levelChart_K_subset
        (interior_S_smooth h hV hp.inner))
      (φ := fun u : VF M => levelChart_cut ℓ 8 Φ G η u) (s := {u : VF M | IsSmooth u})
      fun u hu => interior_cut_mem h hV hp.outer hu)
      (Flat.levelChart_dom_of_le fun u _ => le_add_self)
  have d3 : levelChart_Dom {u : VF M | IsSmooth u}
      (fun u => sobE m (interior_q ℓ Φ G η χ u)) n :=
    Flat.levelChart_dom_trans (Flat.levelChart_dom_of_le fun u hu => by
      obtain ⟨h1, h2⟩ := interior_q_parts h hV hp hu
      exact Flat.levelChart_sobE_add m h1.1 h2.1) (Flat.levelChart_dom_add d1 d2)
  have f1 := fun (u : VF M) (hu : IsSmooth u) => interior_fin h hV hp.inner (m + 1) hu
  have f2 := fun (u : VF M) (hu : IsSmooth u) => interior_fin h hV hp.outer m hu
  obtain ⟨C, hC, H⟩ := interior_dom_real d3 fun u hu => ENNReal.add_ne_top.2 ⟨f1 u hu, f2 u hu⟩
  refine ⟨C, hC, fun u hu => (H u hu).trans (le_of_eq ?_)⟩
  rw [hn]
  simp only
  rw [ENNReal.toReal_add (f1 u hu) (f2 u hu)]
  rfl

/-- The product rule for the curl. -/
theorem interior_q_eq (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) {u : VF M} (hu : IsSmooth u) {y : E} (hy : y ∈ ball (0 : E) 8) :
    interior_q ℓ Φ G η χ u y = levelChart_rest 8 Φ χ y • chartCurl G (hat ℓ Φ G u) y := by
  obtain ⟨hr, hrK⟩ := levelChart_rest_mem h hp.inner.smooth (interior_supp hV hp.inner)
  set r := levelChart_rest 8 Φ χ with hrdef
  set g : E → E := fun z => mat G z (hat ℓ Φ G u z) with hg
  have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
    (((levelChart_mat_mul_smooth h (chart_hat_smooth h hu)).contDiffAt
      (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hrd : HasFDerivAt r (fderiv ℝ r y) y := ((hr.differentiable (by simp)) y).hasFDerivAt
  have h1 : (fun z => mat G z (levelChart_cut ℓ 8 Φ G χ u z)) =ᶠ[𝓝 y] fun z => r z • g z := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [levelChart_cut_apply hz, map_smul]
  have h2 : chartCurl G (levelChart_cut ℓ 8 Φ G χ u) y = r y • chartCurl G (hat ℓ Φ G u) y
      + Flat.heatPot_curlL ((fderiv ℝ r y).smulRight (g y)) := by
    rw [chartCurl, Flat.heatPot_curl_eq, h1.fderiv_eq, (hrd.fun_smul hgd).fderiv, map_add, map_smul]
    rfl
  have h3 : (fderiv ℝ r y).smulRight (mat G y (levelChart_cut ℓ 8 Φ G η u y))
      = (fderiv ℝ r y).smulRight (g y) := by
    by_cases h4 : Φ y ∈ tsupport χ
    · rw [levelChart_cut_apply hy, levelChart_rest, indicator_of_mem hy, hp.one_at h4, one_smul]
    · have h5 : fderiv ℝ r y = 0 := fderiv_of_notMem_tsupport ℝ fun h6 => h4 (hrK h6).2
      rw [h5]
      ext v
      simp
  rw [interior_q, interior_S_apply, h2, ← hrdef, h3, add_neg_cancel_right]

/-- The matrix that turns the cross product in the chart into the transport term. -/
def interior_a (ℓ : ℝ) (G : E → E →L[ℝ] E) (y : E) : E →L[ℝ] E :=
  (ℓ ^ (-(3 / 2) : ℝ) * (dens G y)⁻¹) • (mat G y).inverse

theorem interior_a_smooth (h : IsScaledChart p ℓ 8 A Φ G) :
    ContDiffOn ℝ ∞ (interior_a ℓ G) (ball 0 8) :=
  (contDiffOn_const.mul ((chart_dens h).1.inv fun _ hy =>
    (levelSource_dens_pos h hy).ne')).smul (levelSource_mat_inverse_smooth h)

/-- The product in the transport term. -/
def interior_g (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (η χ : M → ℝ) (u : VF M) (y : E) : E :=
  levelSource_cross (interior_q ℓ Φ G η χ u y) (levelChart_cut ℓ 8 Φ G η u y)

theorem interior_g_mem (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) {u : VF M} (hu : IsSmooth u) :
    interior_g ℓ Φ G η χ u ∈ levelChart_T (levelChart_K 8 Φ η) E := by
  have h1 := interior_q_mem h hV hp hu
  have h2 := interior_cut_mem h hV hp.outer hu
  refine ⟨levelSource_cross.isBoundedBilinearMap.contDiff.comp (h1.1.prodMk h2.1),
    closure_minimal (fun y hy => ?_) (interior_K_compact h hV hp.outer).isClosed⟩
  by_contra h3
  refine hy ?_
  rw [interior_g, image_eq_zero_of_notMem_tsupport fun h4 => h3 (h2.2 h4), map_zero]

/-- The transport term in the chart. -/
theorem interior_transport_eq (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) {u : VF M} (hu : IsSmooth u) (y : E) :
    levelChart_cut ℓ 8 Φ G χ (fun x => rot u x (u x)) y
      = interior_a ℓ G y (interior_g ℓ Φ G η χ u y) := by
  by_cases hy : y ∈ ball (0 : E) 8
  · have h1 := levelSource_hat_rot h hu u hy
    have h2 : ∀ (r : ℝ) (v w : E), levelSource_cross (r • v) w = r • cross v w := fun r v w => by
      rw [map_smul]
      rfl
    rw [levelChart_cut_apply hy, h1, interior_g, interior_q_eq h hV hp hu hy, h2,
      (interior_a ℓ G y).map_smul]
    by_cases h4 : Φ y ∈ tsupport χ
    · rw [levelChart_cut_apply hy, levelChart_rest, levelChart_rest, indicator_of_mem hy,
        indicator_of_mem hy, hp.one_at h4, one_smul]
      rfl
    · rw [levelChart_rest, indicator_of_mem hy, image_eq_zero_of_notMem_tsupport h4, zero_smul,
        zero_smul]
  · rw [interior_g]
    simp only [levelChart_cut, indicator_of_notMem hy, map_zero]

theorem interior_transport_dom (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
      interior_N ℓ Φ G m χ (fun x => rot u x (u x))
        ≤ C * (sobE m (interior_g ℓ Φ G η χ u)).toReal := by
  have hKη := interior_K_compact h hV hp.outer
  obtain ⟨C, hC, H⟩ := interior_dom_real (Flat.levelChart_dom_clm (F := E) (F' := E) m isOpen_ball
    hKη levelChart_K_subset (interior_a_smooth h)) fun f hf => interior_sobE_fin hKη m hf
  refine ⟨C, hC, fun u hu => ?_⟩
  rw [interior_N, funext (interior_transport_eq h hV hp hu)]
  exact H _ (interior_g_mem h hV hp hu)

/-- The norm of `L⁶` of a field cut off in the chart. -/
def interior_six (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (χ : M → ℝ) (X : VF M) : ℝ :=
  (eLpNorm (levelChart_cut ℓ 8 Φ G χ X) 6 volume).toReal

theorem interior_six_nonneg (χ : M → ℝ) (X : VF M) : 0 ≤ interior_six ℓ Φ G χ X :=
  ENNReal.toReal_nonneg

/-- The square integral of the transport term. -/
theorem interior_transport_zero (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) : ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
      interior_N ℓ Φ G 0 χ (fun x => rot u x (u x)) ^ 2
        ≤ C * ((interior_N ℓ Φ G 1 χ u + interior_N ℓ Φ G 0 η u)
          * (interior_N ℓ Φ G 2 χ u + interior_N ℓ Φ G 1 η u)) * interior_six ℓ Φ G η u ^ 2 := by
  have hKη := interior_K_compact h hV hp.outer
  obtain ⟨C₁, hC₁, h1⟩ := interior_transport_dom h hV hp 0
  obtain ⟨C₂, hC₂, h2⟩ := interior_product_real levelSource_cross hKη
  obtain ⟨C₃, hC₃, h3⟩ := interior_q_le h hV hp 0
  obtain ⟨C₄, hC₄, h4⟩ := interior_q_le h hV hp 1
  refine ⟨C₁ ^ 2 * (C₂ * (C₃ * C₄)), by positivity, fun u hu => ?_⟩
  have g1 := interior_g_mem h hV hp hu
  have e1 := pow_le_pow_left₀ (interior_N_nonneg _ _ _) (h1 u hu) 2
  rw [Flat.levelChart_sobE_zero g1.1, mul_pow] at e1
  have e2 := h2 _ (interior_q_mem h hV hp hu) _ (interior_cut_mem h hV hp.outer hu)
  have e3 := mul_le_mul (h3 u hu) (h4 u hu) ENNReal.toReal_nonneg
    (mul_nonneg hC₃.le (add_nonneg (interior_N_nonneg _ _ _) (interior_N_nonneg _ _ _)))
  refine e1.trans ?_
  calc _ ≤ C₁ ^ 2 * (C₂ * ((sobE 0 (interior_q ℓ Φ G η χ u)).toReal
        * (sobE 1 (interior_q ℓ Φ G η χ u)).toReal) * interior_six ℓ Φ G η u ^ 2) := by
        gcongr
        exact e2
    _ ≤ C₁ ^ 2 * (C₂ * (C₃ * (interior_N ℓ Φ G (0 + 1) χ u + interior_N ℓ Φ G 0 η u)
        * (C₄ * (interior_N ℓ Φ G (1 + 1) χ u + interior_N ℓ Φ G 1 η u)))
          * interior_six ℓ Φ G η u ^ 2) := by
        gcongr
    _ = _ := by ring

/-- The norm of order one of the transport term. -/
theorem interior_transport_one (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hp : interior_Pair V η χ) : ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
      interior_N ℓ Φ G 1 χ (fun x => rot u x (u x))
        ≤ C * (interior_N ℓ Φ G 2 η u * (interior_N ℓ Φ G 2 χ u + interior_N ℓ Φ G 1 η u)) := by
  have hKη := interior_K_compact h hV hp.outer
  obtain ⟨C₁, hC₁, h1⟩ := interior_transport_dom h hV hp 1
  obtain ⟨C₂, hC₂, h2⟩ := Flat.sobE_mul (ContinuousLinearMap.flip levelSource_cross) (m := 1) le_rfl
  obtain ⟨C₄, hC₄, h4⟩ := interior_q_le h hV hp 1
  refine ⟨C₁ * (C₂ * C₄), by positivity, fun u hu => ?_⟩
  have m1 := interior_q_mem h hV hp hu
  have m2 := interior_cut_mem h hV hp.outer hu
  have e1 := (h2 _ _ m2.1 (interior_compact hKη m2) m1.1 (interior_compact hKη m1)).1
  have e2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (interior_sobE_fin hKη _ m2)) (interior_sobE_fin hKη _ m1)) e1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₂.le] at e2
  have e3 := h4 u hu
  refine (h1 u hu).trans ?_
  calc _ ≤ C₁ * (C₂ * interior_N ℓ Φ G 2 η u * (sobE 1 (interior_q ℓ Φ G η χ u)).toReal) :=
        mul_le_mul_of_nonneg_left e2 hC₁.le
    _ ≤ C₁ * (C₂ * interior_N ℓ Φ G 2 η u
        * (C₄ * (interior_N ℓ Φ G (1 + 1) χ u + interior_N ℓ Φ G 1 η u))) := by
        have := interior_N_nonneg (ℓ := ℓ) (Φ := Φ) (G := G) 2 η u
        gcongr
    _ = _ := by ring

/-- The Sobolev inequality in the chart. -/
theorem interior_six_le (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hχ : interior_Cut V χ) : ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
      interior_six ℓ Φ G χ u ≤ C * interior_N ℓ Φ G 1 χ u := by
  have hK := interior_K_compact h hV hχ
  obtain ⟨C, hC, H⟩ := levelSource_six (F := E)
  refine ⟨C, hC, fun u hu => ?_⟩
  have m1 := interior_cut_mem h hV hχ hu
  have e1 := (H _ m1.1 (interior_compact hK m1)).trans
    (mul_le_mul_right (levelSource_eLpNorm_fderiv_le_sobE (m := 0) m1.1) _)
  have e2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (interior_sobE_fin hK 1 m1)) e1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at e2

/-- The norm of `L⁶` in the chart and the integral over an open set. -/
theorem interior_six_pow (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hχ : interior_Cut V χ) {O : Set M} (hO : IsOpen O) (hVO : V ⊆ O) : ∃ C : ℝ, 0 < C ∧
      ∀ u : VF M, IsSmooth u → ∀ n : ℝ, 0 ≤ n →
        ∫⁻ x in O, ‖u x‖ₑ ^ 6 ∂(vol M) ≤ ENNReal.ofReal n → interior_six ℓ Φ G χ u ^ 6 ≤ C * n := by
  have hℓ := h.scale_pos
  refine ⟨(6 * ℓ) ^ 3 * (2 * ℓ⁻¹ ^ 3), by positivity, fun u hu n hn hle => ?_⟩
  have m1 := interior_cut_mem h hV hχ hu
  have hsix : eLpNorm (levelChart_cut ℓ 8 Φ G χ u) 6 volume ^ 6
      = ∫⁻ y, ‖levelChart_cut ℓ 8 Φ G χ u y‖ₑ ^ 6 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Flat.levelChart_meas m1.1.continuous), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat]
    norm_num
  have hcont : Continuous fun x => ‖u x‖ₑ ^ 6 := by
    have h1 : (fun x => ‖u x‖ₑ ^ 6) = fun x => ENNReal.ofReal ((‖u x‖ ^ 2) ^ 3) := by
      funext x
      rw [← pow_mul, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [h1]
    exact ENNReal.continuous_ofReal.comp ((levelChart_normSq_continuous hu).pow 3)
  have h2 := levelChart_lintegral_le h (hcont.measurable.indicator hO.measurableSet)
  rw [lintegral_indicator hO.measurableSet] at h2
  have h3 : ∫⁻ y, ‖levelChart_cut ℓ 8 Φ G χ u y‖ₑ ^ 6
      ≤ ENNReal.ofReal ((6 * ℓ) ^ 3)
        * ∫⁻ y in ball 0 8, O.indicator (fun x => ‖u x‖ₑ ^ 6) (Φ y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ ball (0 : E) 8
    · rw [indicator_of_mem hy]
      by_cases h4 : Φ y ∈ tsupport χ
      · rw [indicator_of_mem (hVO (hχ.supp h4)), ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 : ‖levelChart_cut ℓ 8 Φ G χ u y‖ ^ 2 ≤ 6 * ℓ * ‖u (Φ y)‖ ^ 2 := by
          rw [levelChart_cut_apply hy, levelChart_rest, indicator_of_mem hy, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs]
          have h6 : χ (Φ y) ^ 2 ≤ 1 := pow_le_one₀ (hχ.range _).1 (hχ.range _).2
          exact (mul_le_of_le_one_left (sq_nonneg _) h6).trans (levelChart_hat_le h u hy)
        calc _ = (‖levelChart_cut ℓ 8 Φ G χ u y‖ ^ 2) ^ 3 := by ring
          _ ≤ (6 * ℓ * ‖u (Φ y)‖ ^ 2) ^ 3 := by gcongr
          _ = _ := by ring
      · rw [levelChart_cut_apply hy, levelChart_rest, indicator_of_mem hy,
          image_eq_zero_of_notMem_tsupport h4, zero_smul]
        simp
    · rw [indicator_of_notMem hy, levelChart_cut, indicator_of_notMem hy]
      simp
  have h4 : eLpNorm (levelChart_cut ℓ 8 Φ G χ u) 6 volume ^ 6
      ≤ ENNReal.ofReal ((6 * ℓ) ^ 3 * (2 * ℓ⁻¹ ^ 3) * n) := by
    rw [hsix, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine h3.trans (mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl hle)))
  have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h4
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at h5

/-! ### Terms of order zero, and the supremum -/

theorem interior_K_ball (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hχ : interior_Cut V χ) : levelChart_K 8 Φ χ ⊆ ball 0 2 := by
  rintro y ⟨hy, hy1⟩
  obtain ⟨z, hz, hzy⟩ := hV (hχ.supp hy1)
  rw [← h.injOn (interior_ball_le hz) hy hzy]
  exact ball_subset_ball (by norm_num) hz

theorem interior_endo_N (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hχ : interior_Cut V χ) {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hc : SmoothEndo c) (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ X : VF M, IsSmooth X →
      interior_N ℓ Φ G m χ (fun x => c x (X x)) ≤ C * interior_N ℓ Φ G m χ X := by
  obtain ⟨a, ha, hac⟩ := levelSource_hat_endo h hc
  have hK := interior_K_compact h hV hχ
  have hKb := interior_K_ball h hV hχ
  obtain ⟨C, hC, H⟩ := interior_dom_real (Flat.levelChart_dom_clm (F := E) (F' := E) m isOpen_ball
    hK hKb ha) fun f hf => interior_sobE_fin hK m hf
  refine ⟨C, hC, fun X hX => ?_⟩
  have m1 := interior_cut_mem h hV hχ hX
  have h1 : levelChart_cut ℓ 8 Φ G χ (fun x => c x (X x))
      = fun y => a y (levelChart_cut ℓ 8 Φ G χ X y) := by
    funext y
    by_cases hy : y ∈ levelChart_K 8 Φ χ
    · rw [levelChart_cut_apply hy.1, levelChart_cut_apply hy.1, hac X y (hKb hy), map_smul]
    · rw [image_eq_zero_of_notMem_tsupport fun h2 => hy (m1.2 h2), map_zero,
        image_eq_zero_of_notMem_tsupport fun h2 =>
          hy ((interior_cut_mem h hV hχ (hc X hX)).2 h2)]
  rw [interior_N, h1]
  exact H _ m1

/-- The supremum is bounded by the norm of order two. -/
theorem interior_sup (h : IsScaledChart p ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (hχ : interior_Cut V χ) : ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u → ∀ x, χ x = 1 →
      ‖u x‖ ≤ C * interior_N ℓ Φ G 2 χ u := by
  have hK := interior_K_compact h hV hχ
  have hℓ := h.scale_pos
  obtain ⟨C, hC, H⟩ := Flat.sobE_sup (F := E) 0
  refine ⟨√(5 * ℓ⁻¹) * C, by positivity, fun u hu x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := interior_supp hV hχ
    (subset_tsupport χ (by rw [Function.mem_support, hx]; exact one_ne_zero))
  have m1 := interior_cut_mem h hV hχ hu
  have h1 := H _ m1.1 (interior_compact hK m1) y
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (interior_sobE_fin hK 2 m1)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, toReal_eNorm, norm_iteratedFDeriv_zero,
    levelChart_cut_apply hy, levelChart_rest, indicator_of_mem hy, hx, one_smul] at h2
  have h3 := interior_hat_ge h u hy
  have h4 : ‖u (Φ y)‖ ≤ √(5 * ℓ⁻¹) * ‖hat ℓ Φ G u y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  rw [mul_assoc]
  exact h4.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

end ClosedNS
