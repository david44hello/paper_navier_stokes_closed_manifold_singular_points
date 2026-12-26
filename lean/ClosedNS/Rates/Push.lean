-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Rates.Norms
public import ClosedNS.Flat.Glue.Fields

/-!
# Sums of fields that are moved from disjoint charts

A solenoidal test field is moved to `M` through finitely many charts with disjoint images. The
sum is described in each chart by the test field. The gradient and the sixth power of the sum
are bounded from below by those of the test field, and the sum is bounded away from the centers.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

variable {p : M} {ℓ ρ A R : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- The length of a vector in the chart, with explicit constants. -/
theorem rates_chart_norm (h : IsScaledChart p ℓ ρ A Φ G) (u : VF M) {y : E} (hy : y ∈ ball 0 ρ) :
    3 / 16 * ℓ⁻¹ * ‖hat ℓ Φ G u y‖ ^ 2 ≤ ‖u (Φ y)‖ ^ 2 ∧
      ‖u (Φ y)‖ ^ 2 ≤ 5 * ℓ⁻¹ * ‖hat ℓ Φ G u y‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := chartCalc_inner_G_ge h hy (hat ℓ Φ G u y)
  obtain ⟨h3, h4⟩ := (chart_dens h).2 y hy
  have hd : 0 < dens G y := by linarith
  have h5 : 1 / 2 ≤ (dens G y)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hd h4
  have h6 : (dens G y)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hd two_pos]
    linarith
  have h7 : 1 / 4 ≤ (dens G y)⁻¹ ^ 2 := by nlinarith
  have h8 : (dens G y)⁻¹ ^ 2 ≤ 4 := by nlinarith
  have hl := inv_pos.2 h.scale_pos
  rw [chart_norm_sq h u hy]
  set q := ⟪G y (hat ℓ Φ G u y), hat ℓ Φ G u y⟫_ℝ
  set n := ‖hat ℓ Φ G u y‖ ^ 2
  have hn : 0 ≤ n := sq_nonneg _
  have hq : 0 ≤ q := by linarith
  constructor
  · calc 3 / 16 * ℓ⁻¹ * n = ℓ⁻¹ * (1 / 4) * (3 / 4 * n) := by ring
      _ ≤ ℓ⁻¹ * (dens G y)⁻¹ ^ 2 * q := by gcongr
  · calc ℓ⁻¹ * (dens G y)⁻¹ ^ 2 * q ≤ ℓ⁻¹ * 4 * (5 / 4 * n) := by gcongr
      _ = 5 * ℓ⁻¹ * n := by ring

theorem rates_grad_congr {V W : E → E} {s : Set E} (hs : IsOpen s) (h : ∀ y ∈ s, V y = W y)
    {y : E} (hy : y ∈ s) : Flat.grad V y = Flat.grad W y := by
  have h1 : V =ᶠ[𝓝 y] W := by
    filter_upwards [hs.mem_nhds hy] with z hz using h z hz
  simp only [Flat.grad, h1.fderiv_eq]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- A solenoidal test field in the chart moves to a smooth solenoidal field on `M`. -/
theorem rates_push (h : IsScaledChart p ℓ ρ A Φ G) (hR : R ≤ ρ) {V : E → E}
    (hV : Flat.IsTestField (ball 0 R) V) : push ℓ ρ Φ G V ∈ Sol M ∧
      (∀ x, x ∉ Φ '' ball 0 R → push ℓ ρ Φ G V x = 0) ∧
      (∀ y ∈ ball 0 ρ, hat ℓ Φ G (push ℓ ρ Φ G V) y = V y) ∧
      ∀ x, x ∉ Φ '' ball 0 R → nablaSq (push ℓ ρ Φ G V) x = 0 := by
  have hs : tsupport V ⊆ ball 0 ρ := hV.support.trans (ball_subset_ball hR)
  obtain ⟨h1, h2, h3, h4⟩ := chart_push h hV.smooth hV.compact hs
  refine ⟨⟨h1, h4 hV.div_free⟩, fun x hx => h2 x fun hx' => hx (image_mono hV.support hx'), h3,
    fun x hx => rates_nablaSq_zero h1 ?_⟩
  have hc : IsClosed (Φ '' tsupport V) :=
    (hV.compact.isCompact.image_of_continuousOn (h.smooth.continuousOn.mono hs)).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds fun hx' => hx (image_mono hV.support hx')] with y hy
  exact h2 y hy

variable {N : ℕ} {p : Fin N → M} {Φ : Fin N → E → M} {G : Fin N → E → E →L[ℝ] E}

/-- The sum of the copies of a field in all charts. -/
def rates_total (ℓ ρ : ℝ) (Φ : Fin N → E → M) (G : Fin N → E → E →L[ℝ] E) (V : E → E) : VF M :=
  ∑ j, push ℓ ρ (Φ j) (G j) V

theorem rates_total_mem (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hR : R ≤ ρ) {V : E → E}
    (hV : Flat.IsTestField (ball 0 R) V) : rates_total ℓ ρ Φ G V ∈ Sol M :=
  Submodule.sum_mem _ fun j _ => (rates_push (h j) hR hV).1

/-- In each chart the sum is given by the test field. -/
theorem rates_total_hat (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hR : R ≤ ρ)
    (hd : Pairwise fun i j => Disjoint (Φ i '' ball 0 R) (Φ j '' ball 0 R)) {V : E → E}
    (hV : Flat.IsTestField (ball 0 R) V) (j : Fin N) {y : E} (hy : y ∈ ball 0 R) :
    hat ℓ (Φ j) (G j) (rates_total ℓ ρ Φ G V) y = V y := by
  have h1 : rates_total ℓ ρ Φ G V (Φ j y) = push ℓ ρ (Φ j) (G j) V (Φ j y) := by
    rw [rates_total, Finset.sum_apply]
    refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
    exact (rates_push (h i) hR hV).2.1 _ fun hx =>
      Set.disjoint_left.1 (hd hij) hx (mem_image_of_mem _ hy)
  rw [← (rates_push (h j) hR hV).2.2.1 y (ball_subset_ball hR hy), hat, hat, chartPull, chartPull,
    h1]

variable [CompactSpace M]

/-- The gradient of the test field is bounded by the gradient of the sum. -/
theorem rates_total_grad : ∃ C : ℝ, 0 < C ∧ ∀ (ℓ ρ A R : ℝ) (N : ℕ) (p : Fin N → M)
    (Φ : Fin N → E → M) (G : Fin N → E → E →L[ℝ] E),
    (∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) → R ≤ ρ →
    (Pairwise fun i j => Disjoint (Φ i '' ball 0 R) (Φ j '' ball 0 R)) →
    ∀ V : E → E, Flat.IsTestField (ball 0 R) V → ∀ _ : Fin N,
      ∫⁻ y in ball (0 : E) R, ‖Flat.grad V y‖ₑ ^ 2
        ≤ ENNReal.ofReal C * gradSq (rates_total ℓ ρ Φ G V)
          + ENNReal.ofReal (C * (A * ℓ) ^ 2) * ∫⁻ y in ball (0 : E) R, ‖V y‖ₑ ^ 2 := by
  obtain ⟨C, hC, hn⟩ := chart_nablaSq (M := M)
  refine ⟨2 * C, by positivity, fun ℓ ρ A R N p Φ G h hR hd V hV j => ?_⟩
  set u := rates_total ℓ ρ Φ G V with hu
  have hus : IsSmooth u := (rates_total_mem h hR hV).1
  have hsub : ball (0 : E) R ⊆ ball 0 ρ := ball_subset_ball hR
  have hm : Measurable (nablaSq u) := (rates_nablaSq_continuous hus).measurable
  have h1 : ∀ y ∈ ball (0 : E) R, ‖Flat.grad V y‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 * C) * (ENNReal.ofReal (ℓ ^ 3) *
          (nablaSq u (Φ j y) * ENNReal.ofReal (dens (G j) y)))
        + ENNReal.ofReal (2 * C * (A * ℓ) ^ 2) * ‖V y‖ₑ ^ 2 := by
    intro y hy
    have h2 := (hn _ ℓ ρ A (Φ j) (G j) (h j) u hus y (hsub hy)).2
    rw [rates_total_hat h hR hd hV j hy, rates_grad_congr isOpen_ball
      (fun z hz => rates_total_hat h hR hd hV j hz) hy] at h2
    have hl := (h j).scale_pos
    rw [rates_enorm_sq, rates_enorm_sq (V y), ← ENNReal.ofReal_mul (by positivity)]
    refine h2.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal ?_))
    · have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 * ENNReal.ofReal (dens (G j) y) := by
        rw [← ENNReal.ofReal_mul two_pos.le, ENNReal.one_le_ofReal]
        linarith [((chart_dens (h j)).2 y (hsub hy)).1]
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul two_pos.le]
      calc _ = ENNReal.ofReal C * ENNReal.ofReal (ℓ ^ 3) * nablaSq u (Φ j y) * 1 := by ring
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ℓ ^ 3) * nablaSq u (Φ j y)
            * (ENNReal.ofReal 2 * ENNReal.ofReal (dens (G j) y)) := by gcongr
        _ = _ := by ring
    · have h4 : 0 ≤ C * (A * ℓ) ^ 2 * ‖V y‖ ^ 2 := by positivity
      linarith
  have hmV : Measurable fun y => ENNReal.ofReal (2 * C * (A * ℓ) ^ 2) * ‖V y‖ₑ ^ 2 :=
    (hV.smooth.continuous.eNorm.measurable.pow_const 2).const_mul _
  refine (setLIntegral_mono' measurableSet_ball h1).trans ?_
  rw [lintegral_add_right _ hmV, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← chart_lintegral (h j) measurableSet_ball hsub hm]
  gcongr
  exact setLIntegral_le_lintegral _ _

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The sixth power of the length of a vector in the chart. -/
theorem rates_chart_six {p : M} {Φ : E → M} {G : E → E →L[ℝ] E} (h : IsScaledChart p ℓ ρ A Φ G)
    (u : VF M) {y : E} (hy : y ∈ ball 0 ρ) :
    ‖hat ℓ Φ G u y‖ ^ 6 ≤ 304 * (ℓ ^ 3 * (‖u (Φ y)‖ ^ 6 * dens G y)) := by
  have hl := h.scale_pos
  have h1 : ‖hat ℓ Φ G u y‖ ^ 2 ≤ 16 / 3 * ℓ * ‖u (Φ y)‖ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left (rates_chart_norm h u hy).1
      (by positivity : 0 ≤ 16 / 3 * ℓ)
    refine le_trans (le_of_eq ?_) h2
    field_simp
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 3
  have h4 := ((chart_dens h).2 y hy).1
  have h5 : 0 ≤ ℓ ^ 3 * ‖u (Φ y)‖ ^ 6 := by positivity
  calc ‖hat ℓ Φ G u y‖ ^ 6 = (‖hat ℓ Φ G u y‖ ^ 2) ^ 3 := by ring
    _ ≤ (16 / 3 * ℓ * ‖u (Φ y)‖ ^ 2) ^ 3 := h3
    _ = 4096 / 27 * (ℓ ^ 3 * ‖u (Φ y)‖ ^ 6) := by ring
    _ ≤ 304 * (ℓ ^ 3 * ‖u (Φ y)‖ ^ 6) * dens G y := by nlinarith
    _ = _ := by ring

/-- The sixth power integral of the test field over a ball is bounded by that of the sum over
the image of the ball. -/
theorem rates_total_six (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hR : R ≤ ρ)
    (hd : Pairwise fun i j => Disjoint (Φ i '' ball 0 R) (Φ j '' ball 0 R)) {V : E → E}
    (hV : Flat.IsTestField (ball 0 R) V) (j : Fin N) {t : ℝ} (ht : t ≤ R) :
    ∫⁻ y in ball (0 : E) t, ‖V y‖ₑ ^ 6
      ≤ 304 * ∫⁻ x in Φ j '' ball 0 t, ‖rates_total ℓ ρ Φ G V x‖ₑ ^ 6 ∂(vol M) := by
  have hus : IsSmooth (rates_total ℓ ρ Φ G V) := (rates_total_mem h hR hV).1
  have hsub : ball (0 : E) t ⊆ ball 0 ρ := ball_subset_ball (ht.trans hR)
  have hm : Measurable fun x => ‖rates_total ℓ ρ Φ G V x‖ₑ ^ 6 :=
    (rates_enorm_continuous hus).measurable.pow_const 6
  rw [chart_lintegral (h j) measurableSet_ball hsub hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
  have h1 := rates_chart_six (h j) (rates_total ℓ ρ Φ G V) (hsub hy)
  rw [rates_total_hat h hR hd hV j (ball_subset_ball ht hy)] at h1
  have hl := (h j).scale_pos
  rw [rates_enorm_sq, rates_enorm_sq]
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]

end ClosedNS
