-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Volume.Glue

/-!
# The volume measure: finite, positive on open sets, and integrals in a chart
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

variable [MeasurableSpace M] [BorelSpace M]

/-- The volume of a measurable set in the domain of a chart. -/
theorem volume_apply_chart [CompactSpace M] (x₀ : M) {s : Set M} (hs : MeasurableSet s)
    (h : s ⊆ (extChartAt (𝓡 3) x₀).source) :
    vol M s = ∫⁻ y in (extChartAt (𝓡 3) x₀).target ∩ volume_psi x₀ ⁻¹' s,
      ENNReal.ofReal (chartDensity x₀ y) := by
  rw [← volume_chartVol_apply x₀ hs, ← volume_restrict_eq x₀, Measure.restrict_apply hs,
    inter_eq_left.2 h]

/-- A ball about the center of the chart on which the density is bounded above and below. -/
theorem volume_exists_ball (x₀ : M) : ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
    ∀ y ∈ ball (extChartAt (𝓡 3) x₀ x₀) r, y ∈ (extChartAt (𝓡 3) x₀).target ∧
      c ≤ chartDensity x₀ y ∧ chartDensity x₀ y ≤ 3 * c := by
  set y₀ := extChartAt (𝓡 3) x₀ x₀
  have hy : y₀ ∈ (extChartAt (𝓡 3) x₀).target := mem_extChartAt_target x₀
  have hp := volume_density_pos x₀ hy
  have hc : ContinuousAt (chartDensity x₀) y₀ :=
    (volume_density_smooth x₀).continuousOn.continuousAt ((volume_target_open x₀).mem_nhds hy)
  have h1 : ∀ᶠ y in 𝓝 y₀, chartDensity x₀ y₀ / 2 < chartDensity x₀ y :=
    hc.eventually_const_lt (by linarith)
  have h2 : ∀ᶠ y in 𝓝 y₀, chartDensity x₀ y < 3 * (chartDensity x₀ y₀ / 2) :=
    hc.eventually_lt_const (by linarith)
  have h3 : ∀ᶠ y in 𝓝 y₀, y ∈ (extChartAt (𝓡 3) x₀).target :=
    (volume_target_open x₀).mem_nhds hy
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and (h1.and h2))
  exact ⟨r, chartDensity x₀ y₀ / 2, hr, by linarith,
    fun y hy => ⟨(h y hy).1, (h y hy).2.1.le, (h y hy).2.2.le⟩⟩

theorem volume_locally_finite [CompactSpace M] : IsLocallyFiniteMeasure (vol M) := by
  refine ⟨fun x₀ => ?_⟩
  obtain ⟨r, c, hr, hc, h⟩ := volume_exists_ball x₀
  have hop : IsOpen ((extChartAt (𝓡 3) x₀).source ∩
      extChartAt (𝓡 3) x₀ ⁻¹' ball (extChartAt (𝓡 3) x₀ x₀) r) :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (volume_source_open x₀) isOpen_ball
  refine ⟨_, hop.mem_nhds ⟨mem_extChartAt_source x₀, mem_ball_self hr⟩, ?_⟩
  rw [volume_apply_chart x₀ hop.measurableSet inter_subset_left]
  have hsub : (extChartAt (𝓡 3) x₀).target ∩ volume_psi x₀ ⁻¹'
      ((extChartAt (𝓡 3) x₀).source ∩ extChartAt (𝓡 3) x₀ ⁻¹' ball (extChartAt (𝓡 3) x₀ x₀) r)
      ⊆ ball (extChartAt (𝓡 3) x₀ x₀) r := by
    rintro y ⟨hy, -, h2⟩
    have h3 : extChartAt (𝓡 3) x₀ (volume_psi x₀ y) = y := (extChartAt (𝓡 3) x₀).right_inv hy
    rw [mem_preimage, h3] at h2
    exact h2
  calc _ ≤ ∫⁻ y in ball (extChartAt (𝓡 3) x₀ x₀) r, ENNReal.ofReal (chartDensity x₀ y) :=
        lintegral_mono_set hsub
    _ ≤ ∫⁻ _ in ball (extChartAt (𝓡 3) x₀ x₀) r, ENNReal.ofReal (3 * c) :=
        setLIntegral_mono' measurableSet_ball fun y hy => ENNReal.ofReal_le_ofReal (h y hy).2.2
    _ = ENNReal.ofReal (3 * c) * volume (ball (extChartAt (𝓡 3) x₀ x₀) r) := by
        rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

theorem volume_finite [CompactSpace M] : IsFiniteMeasure (vol M) := by
  have := volume_locally_finite (M := M)
  exact ⟨isCompact_univ.measure_lt_top⟩

theorem volume_open_pos [CompactSpace M] : (vol M).IsOpenPosMeasure := by
  refine ⟨fun O hO ⟨x₀, hx₀⟩ h0 => ?_⟩
  obtain ⟨r, c, hr, hc, h⟩ := volume_exists_ball x₀
  have hOU : IsOpen (O ∩ (extChartAt (𝓡 3) x₀).source) := hO.inter (volume_source_open x₀)
  have h1 : vol M (O ∩ (extChartAt (𝓡 3) x₀).source) = 0 := measure_mono_null inter_subset_left h0
  rw [volume_apply_chart x₀ hOU.measurableSet inter_subset_right] at h1
  have hV : IsOpen ((extChartAt (𝓡 3) x₀).target ∩ volume_psi x₀ ⁻¹'
      (O ∩ (extChartAt (𝓡 3) x₀).source)) :=
    (volume_psi_smooth x₀).continuousOn.isOpen_inter_preimage (volume_target_open x₀) hOU
  have hy : extChartAt (𝓡 3) x₀ x₀ ∈ (extChartAt (𝓡 3) x₀).target ∩ volume_psi x₀ ⁻¹'
      (O ∩ (extChartAt (𝓡 3) x₀).source) := by
    have h3 : volume_psi x₀ (extChartAt (𝓡 3) x₀ x₀) = x₀ := extChartAt_to_inv x₀
    refine ⟨mem_extChartAt_target x₀, ?_⟩
    rw [mem_preimage, h3]
    exact ⟨hx₀, mem_extChartAt_source x₀⟩
  set W := ((extChartAt (𝓡 3) x₀).target ∩ volume_psi x₀ ⁻¹'
      (O ∩ (extChartAt (𝓡 3) x₀).source)) ∩ ball (extChartAt (𝓡 3) x₀ x₀) r with hW
  have hWo : IsOpen W := hV.inter isOpen_ball
  have h4 : ENNReal.ofReal c * volume W ≤ 0 := by
    rw [← h1, ← setLIntegral_const]
    exact (setLIntegral_mono' hWo.measurableSet fun y hy =>
      ENNReal.ofReal_le_ofReal (h y hy.2).2.1).trans (lintegral_mono_set inter_subset_left)
  have h5 : 0 < volume W := hWo.measure_pos volume ⟨_, hy, mem_ball_self hr⟩
  exact absurd h4 (not_le.2 (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' h5.ne'))

/-- The integral of a function that is zero outside the domain of a chart. -/
theorem volume_integral_chart [CompactSpace M] (x₀ : M) {F : M → ℝ} (hF : Continuous F)
    (hs : ∀ x, x ∉ (extChartAt (𝓡 3) x₀).source → F x = 0) :
    ∫ x, F x ∂(vol M)
      = ∫ y in (extChartAt (𝓡 3) x₀).target, chartDensity x₀ y * F (volume_psi x₀ y) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, volume_restrict_eq x₀, chartVol,
    integral_map (volume_psi_aemeas x₀) hF.aestronglyMeasurable,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ _ _ _ (volume_target_open x₀).measurableSet]
  · refine setIntegral_congr_fun (volume_target_open x₀).measurableSet fun y hy => ?_
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (volume_density_pos x₀ hy).le]
  · exact ((volume_density_smooth x₀).continuousOn.aemeasurable
      (volume_target_open x₀).measurableSet).ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

end ClosedNS
