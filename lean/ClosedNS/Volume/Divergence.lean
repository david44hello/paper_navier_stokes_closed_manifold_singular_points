-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Volume.Measure
public import ClosedNS.Volume.Coord

/-!
# The divergence theorem

First for a field that is zero outside a compact subset of one chart domain, then in general by
a partition of unity.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

/-- The integral of a partial derivative of a function with compact support is zero. -/
theorem volume_integral_partial {w : E → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (v : E) : ∫ y, fderiv ℝ w y v = 0 := by
  have hd : Differentiable ℝ w := hw.differentiable (by simp)
  have hi : Integrable fun y => fderiv ℝ w y v :=
    ((hw.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := fun _ : E => (1 : ℝ)) (g := w) (v := v) (by simp)
    (by simpa using hi) (by simpa using hw.continuous.integrable_of_hasCompactSupport hc)
    (fun y _ => differentiableAt_const _) (fun y _ => hd y)
  simpa using h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

theorem volume_diffAt_zero (x : M) : volume_DiffAt (0 : VF M) x :=
  mdifferentiableAt_zeroSection ..

theorem volume_divg_of_zero {X : VF M} (hX : IsSmooth X) {x : M} (h : ∀ᶠ y in 𝓝 x, X y = 0) :
    divg X x = 0 := by
  rw [volume_divg_congr (volume_diffAt_of_smooth hX x) (volume_diffAt_zero x) h, volume_divg_zero]

/-- The density times a component of the field, extended by zero. -/
def volume_w (x₀ : M) (X : VF M) (k : Fin 3) : E → ℝ :=
  (extChartAt (𝓡 3) x₀).target.indicator
    fun z => chartDensity x₀ z * volume_c x₀ X k (volume_psi x₀ z)

theorem volume_w_zero (x₀ : M) {X : VF M} (k : Fin 3) {K : Set M} (h0 : ∀ x, x ∉ K → X x = 0)
    {z : E} (hz : z ∉ extChartAt (𝓡 3) x₀ '' K) : volume_w x₀ X k z = 0 := by
  by_cases hT : z ∈ (extChartAt (𝓡 3) x₀).target
  · have h1 : volume_psi x₀ z ∉ K := fun h =>
      hz ⟨_, h, (extChartAt (𝓡 3) x₀).right_inv hT⟩
    rw [volume_w, indicator_of_mem hT, volume_c, h0 _ h1, map_zero]
    simp
  · rw [volume_w, indicator_of_notMem hT]

theorem volume_w_eventually (x₀ : M) (X : VF M) (k : Fin 3) {z : E}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) : volume_w x₀ X k =ᶠ[𝓝 z]
      fun z => chartDensity x₀ z * volume_c x₀ X k (volume_psi x₀ z) := by
  filter_upwards [(volume_target_open x₀).mem_nhds hz] with y hy
  rw [volume_w, indicator_of_mem hy]

section Support

variable (x₀ : M) {X : VF M} (hX : IsSmooth X) {K : Set M} (hK : IsCompact K)
  (hKs : K ⊆ (extChartAt (𝓡 3) x₀).source) (h0 : ∀ x, x ∉ K → X x = 0)

include hK hKs in
theorem volume_image_compact : IsCompact (extChartAt (𝓡 3) x₀ '' K) :=
  hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hKs)

include hK hKs h0 in
theorem volume_w_near_zero (k : Fin 3) {z : E} (hz : z ∉ extChartAt (𝓡 3) x₀ '' K) :
    volume_w x₀ X k =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(volume_image_compact x₀ hK hKs).isClosed.isOpen_compl.mem_nhds hz] with y hy
  exact volume_w_zero x₀ k h0 hy

include hX hK hKs h0 in
theorem volume_w_smooth (k : Fin 3) : ContDiff ℝ ∞ (volume_w x₀ X k) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hT : z ∈ (extChartAt (𝓡 3) x₀).target
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (volume_w_eventually x₀ X k hT)
    refine ((volume_density_smooth x₀).contDiffAt ((volume_target_open x₀).mem_nhds hT)).mul ?_
    have hs : volume_psi x₀ z ∈ (extChartAt (𝓡 3) x₀).source :=
      (extChartAt (𝓡 3) x₀).map_target hT
    exact contMDiffAt_iff_contDiffAt.1
      ((volume_c_smoothAt x₀ hX k hs).comp z (volume_psi_smoothAt x₀ hT))
  · refine ContDiffAt.congr_of_eventuallyEq contDiffAt_const
      (volume_w_near_zero x₀ hK hKs h0 k fun h => hT ?_)
    obtain ⟨x, hx, rfl⟩ := h
    exact (extChartAt (𝓡 3) x₀).map_source (hKs hx)

variable [MeasurableSpace M] [BorelSpace M]

include hX hK hKs h0 in
/-- The divergence theorem for a field supported in one chart. -/
theorem volume_integral_divg_chart [CompactSpace M] [T2Space M] :
    ∫ x, divg X x ∂(vol M) = 0 := by
  have hz : ∀ x, x ∉ (extChartAt (𝓡 3) x₀).source → divg X x = 0 := fun x hx =>
    volume_divg_of_zero hX (by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hx (hKs h)] with y hy
      exact h0 y hy)
  have hsub : extChartAt (𝓡 3) x₀ '' K ⊆ (extChartAt (𝓡 3) x₀).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt (𝓡 3) x₀).map_source (hKs hx)
  have hcs : ∀ k, HasCompactSupport (volume_w x₀ X k) := fun k =>
    HasCompactSupport.intro (volume_image_compact x₀ hK hKs) fun z hz => volume_w_zero x₀ k h0 hz
  have hsm := volume_w_smooth x₀ hX hK hKs h0
  rw [volume_integral_chart x₀ (divg_smooth hX).continuous hz]
  have h1 : ∫ y in (extChartAt (𝓡 3) x₀).target, chartDensity x₀ y * divg X (volume_psi x₀ y)
      = ∫ y in (extChartAt (𝓡 3) x₀).target,
        ∑ k, fderiv ℝ (volume_w x₀ X k) y (EuclideanSpace.single k (1 : ℝ)) := by
    refine setIntegral_congr_fun (volume_target_open x₀).measurableSet fun y hy => ?_
    rw [← volume_divg_coord x₀ hX hy]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(volume_w_eventually x₀ X k hy).fderiv_eq]
  rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_finsetSum]
  · exact Finset.sum_eq_zero fun k _ => volume_integral_partial (hsm k) (hcs k) _
  · intro k _
    exact (((hsm k).continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hcs k).fderiv_apply ℝ _)
  · intro y hy
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [(volume_w_near_zero x₀ hK hKs h0 k fun h => hy (hsub h)).fderiv_eq]
    simp

end Support

variable [MeasurableSpace M] [BorelSpace M]

theorem volume_integrable [CompactSpace M] {F : M → ℝ} (hF : Continuous F) :
    Integrable F (vol M) := by
  have := volume_finite (M := M)
  exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

/-- The divergence theorem on a closed manifold. -/
theorem volume_integral_divg [CompactSpace M] [T2Space M] {X : VF M} (hX : IsSmooth X) :
    ∫ x, divg X x ∂(vol M) = 0 := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : M => (extChartAt (𝓡 3) x).source)
    fun x => extChartAt_source_mem_nhds x
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) (isClosed_univ (X := M))
    (fun i : t => (extChartAt (𝓡 3) (i : M)).source) (fun i => volume_source_open _) (by
      intro x _
      have hx : x ∈ ⋃ x ∈ t, (extChartAt (𝓡 3) x).source := by rw [ht]; trivial
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  have hsm : ∀ i : t, IsSmooth fun x => f i x • X x := fun i =>
    ContMDiff.smul_section (f i).contMDiff hX
  have hsum : ∀ x, X x = ∑ i : t, f i x • X x := by
    intro x
    have h1 := f.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype] at h1
    rw [← Finset.sum_smul, h1, one_smul]
  have hd : ∀ x, divg X x = ∑ i : t, divg (fun x => f i x • X x) x := by
    intro x
    have h2 : ∀ i ∈ (Finset.univ : Finset t), volume_DiffAt (fun x => f i x • X x) x :=
      fun i _ => volume_diffAt_of_smooth (hsm i) x
    rw [← volume_divg_sum _ h2]
    exact volume_divg_congr (volume_diffAt_of_smooth hX x) (volume_diffAt_sum _ h2)
      (Eventually.of_forall hsum)
  simp_rw [hd]
  rw [integral_finsetSum _ fun i _ => volume_integrable (divg_smooth (hsm i)).continuous]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine volume_integral_divg_chart (i : M) (hsm i) (isClosed_tsupport (f i)).isCompact (hf i)
    fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

end ClosedNS
