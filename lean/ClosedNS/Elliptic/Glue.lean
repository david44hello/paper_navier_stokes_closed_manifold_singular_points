-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Elliptic.Bound

/-!
# From the charts to the manifold

If a sequence of smooth fields converges in every chart of an atlas to a smooth field, then it
converges on the manifold to a smooth field. The limit is put together with a partition of unity.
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

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- The square integral of a field that vanishes outside a chart. -/
theorem elliptic_piece_bound (h : IsScaledChart p ℓ ρ A Φ G) {z : VF M} (hz : IsSmooth z)
    (h0 : ∀ x, x ∉ Φ '' ball 0 ρ → z x = 0) : ENNReal.ofReal (l2In z z)
      ≤ ENNReal.ofReal (10 * ℓ ^ 2) * ∫⁻ y in ball (0 : E) ρ, ‖hat ℓ Φ G z y‖ₑ ^ 2 := by
  have hl := h.scale_pos
  have hS : MeasurableSet (Φ '' ball 0 ρ) :=
    (h.isOpen_image _ subset_rfl isOpen_ball).measurableSet
  have hm : Measurable fun x => ‖z x‖ₑ ^ 2 := (rates_enorm_continuous hz).measurable.pow_const 2
  have h1 : (Φ '' ball 0 ρ).indicator (fun x => ‖z x‖ₑ ^ 2) = fun x => ‖z x‖ₑ ^ 2 := by
    refine indicator_eq_self.2 fun x hx => ?_
    by_contra hn
    refine hx ?_
    simp [h0 x hn]
  rw [← rates_l2Sq_eq hz, l2Sq, ← h1, lintegral_indicator hS,
    chart_lintegral h measurableSet_ball subset_rfl hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
  rw [rates_enorm_sq, rates_enorm_sq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := (rates_chart_norm h z hy).2
  have h3 := ((chart_dens h).2 y hy).2
  have h4 := ((chart_dens h).2 y hy).1
  calc ℓ ^ 3 * (‖z (Φ y)‖ ^ 2 * dens G y)
      ≤ ℓ ^ 3 * ((5 * ℓ⁻¹ * ‖hat ℓ Φ G z y‖ ^ 2) * 2) := by gcongr
    _ = 10 * ℓ ^ 2 * ‖hat ℓ Φ G z y‖ ^ 2 := by field_simp; ring

/-- The square integral of a finite sum of smooth fields. -/
theorem elliptic_l2_sum {N : ℕ} {z : Fin N → VF M} (hz : ∀ i, IsSmooth (z i)) :
    l2In (∑ i, z i) (∑ i, z i) ≤ N * ∑ i, l2In (z i) (z i) := by
  have hs : IsSmooth (∑ i, z i) := (elliptic_VS M).sum_mem fun i _ => hz i
  simp only [l2In]
  rw [← integral_finsetSum _ fun i _ => model_int (model_inner_cont (hz i) (hz i)),
    ← integral_const_mul]
  refine integral_mono (model_int (model_inner_cont hs hs)) ((integrable_finsetSum _ fun i _ =>
    model_int (model_inner_cont (hz i) (hz i))).const_mul _) fun x => ?_
  simp only [real_inner_self_eq_norm_sq, Finset.sum_apply]
  calc ‖∑ i, z i x‖ ^ 2 ≤ (∑ i, ‖z i x‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (Finset.univ : Finset (Fin N)).card * ∑ i, ‖z i x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = _ := by simp

/-- One piece of the partition: the cut field converges on the manifold to a smooth field. -/
theorem elliptic_piece (h : IsScaledChart p ℓ ρ A Φ G) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ)
    (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {u : ℕ → VF M} (hu : ∀ n, IsSmooth (u n)) {w : E → E}
    (hw : ContDiffOn ℝ ∞ w (ball 0 ρ))
    (hl : Tendsto (fun n => eLpNorm (hat ℓ Φ G (u n) - w) 2 (volume.restrict (ball (0 : E) ρ)))
      atTop (𝓝 0)) :
    ∃ v : VF M, IsSmooth v ∧ (∀ n, IsSmooth ((fun x => χ x • u n x) - v)) ∧
      Tendsto (fun n => l2In ((fun x => χ x • u n x) - v) ((fun x => χ x • u n x) - v)) atTop
        (𝓝 0) := by
  have hK := levelChart_K_compact h hs
  have hV := levelChart_ext isOpen_ball hK levelChart_K_subset
    ((levelChart_comp_smoothOn h hχ).smul hw) fun y hy hyK => by
      rw [Pi.smul_apply', image_eq_zero_of_notMem_tsupport fun h1 => hyK ⟨hy, h1⟩, zero_smul]
  set V : E → E := (ball (0 : E) ρ).indicator ((fun y => χ (Φ y)) • w) with hVdef
  have hVK : tsupport V ⊆ ball 0 ρ := hV.2.trans levelChart_K_subset
  obtain ⟨hv, hv0, hvh, -⟩ := chart_push h hV.1
    (hK.of_isClosed_subset (isClosed_tsupport _) hV.2) hVK
  set v := push ℓ ρ Φ G V with hvdef
  have hcs : ∀ n, IsSmooth fun x => χ x • u n x := fun n => ContMDiff.smul_section hχ (hu n)
  have hz : ∀ n, IsSmooth ((fun x => χ x • u n x) - v) := fun n =>
    elliptic_sub_smooth (hcs n) hv
  refine ⟨v, hv, hz, ?_⟩
  have h1 : ∀ n, ENNReal.ofReal (l2In ((fun x => χ x • u n x) - v) ((fun x => χ x • u n x) - v))
      ≤ ENNReal.ofReal (10 * ℓ ^ 2)
        * eLpNorm (hat ℓ Φ G (u n) - w) 2 (volume.restrict (ball (0 : E) ρ)) ^ 2 := by
    intro n
    refine (elliptic_piece_bound h (hz n) fun x hx => ?_).trans ?_
    · rw [Pi.sub_apply, hv0 x fun h2 => hx (image_mono hVK h2),
        image_eq_zero_of_notMem_tsupport fun h1 => hx (hs h1), zero_smul, sub_zero]
    · have hm : AEStronglyMeasurable (hat ℓ Φ G (u n) - w) (volume.restrict (ball (0 : E) ρ)) :=
        ((chart_hat_smooth h (hu n)).continuousOn.sub hw.continuousOn).aestronglyMeasurable
          measurableSet_ball
      rw [Flat.elliptic_eLpNorm_sq hm]
      refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_ball fun y hy => ?_)
      have h2 : hat ℓ Φ G ((fun x => χ x • u n x) - v) y
          = χ (Φ y) • (hat ℓ Φ G (u n) - w) y := by
        rw [levelChart_hat_sub, levelChart_hat_smul, hvh y hy, hVdef, indicator_of_mem hy,
          Pi.smul_apply', Pi.sub_apply, smul_sub]
      rw [h2, rates_enorm_sq, rates_enorm_sq]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      rw [norm_smul, Real.norm_of_nonneg (h01 _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h01 _).2
  have h2 : Tendsto (fun n => ENNReal.ofReal (10 * ℓ ^ 2)
      * eLpNorm (hat ℓ Φ G (u n) - w) 2 (volume.restrict (ball (0 : E) ρ)) ^ 2) atTop (𝓝 0) := by
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (10 * ℓ ^ 2))
      (ENNReal.Tendsto.pow (n := 2) hl) (Or.inr ENNReal.ofReal_ne_top)
    simpa using h3
  have h3 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => zero_le) h1
  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
  rw [ENNReal.toReal_zero] at h4
  exact h4.congr fun n => ENNReal.toReal_ofReal (model_l2_nonneg _)

/-- Smooth limits in the charts of an atlas give one smooth limit on the manifold. -/
theorem elliptic_glue {N : ℕ} {p : Fin N → M} {ℓ A : ℝ} {Φ : Fin N → E → M}
    {G : Fin N → E → E →L[ℝ] E} (h : ∀ i, IsScaledChart (p i) ℓ 8 A (Φ i) (G i))
    (hcov : ⋃ i, Φ i '' ball 0 1 = univ) {u : ℕ → VF M} (hu : ∀ n, IsSmooth (u n))
    {w : Fin N → E → E} (hw : ∀ i, ContDiffOn ℝ ∞ (w i) (ball 0 2))
    (hl : ∀ i, Tendsto (fun n => eLpNorm (hat ℓ (Φ i) (G i) (u n) - w i) 2
      (volume.restrict (ball (0 : E) 2))) atTop (𝓝 0)) :
    ∃ v : VF M, IsSmooth v ∧ Tendsto (fun n => l2In (u n - v) (u n - v)) atTop (𝓝 0) := by
  have h2 : ∀ i, IsScaledChart (p i) ℓ 2 A (Φ i) (G i) := fun i =>
    chart_mono (h i) (by norm_num) (by norm_num) le_rfl
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) (isClosed_univ (X := M))
    (fun i => Φ i '' ball 0 2) (fun i => (h2 i).isOpen_image _ subset_rfl isOpen_ball) (by
      rw [← hcov]
      exact iUnion_mono fun i => image_mono (ball_subset_ball (by norm_num)))
  have hsum : ∀ x, ∑ i, χ i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one (mem_univ x)
  choose v hv hz hvl using fun i => elliptic_piece (h2 i) (χ i).contMDiff (hχ i)
    (fun x => ⟨χ.nonneg i x, χ.le_one i x⟩) hu (hw i) (hl i)
  refine ⟨∑ i, v i, (elliptic_VS M).sum_mem fun i _ => hv i, ?_⟩
  have h3 : ∀ n, u n - ∑ i, v i = ∑ i, ((fun x => χ i x • u n x) - v i) := by
    intro n
    funext x
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, hsum, one_smul]
  have h4 : Tendsto (fun n => (N : ℝ) * ∑ i, l2In ((fun x => χ i x • u n x) - v i)
      ((fun x => χ i x • u n x) - v i)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun i _ => hvl i).const_mul (N : ℝ)
  refine squeeze_zero (fun n => model_l2_nonneg _) (fun n => ?_) h4
  rw [h3]
  exact elliptic_l2_sum fun i => hz i n

end ClosedNS
