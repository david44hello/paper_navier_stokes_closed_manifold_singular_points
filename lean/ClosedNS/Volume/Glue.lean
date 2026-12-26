-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Volume.Gram

/-!
# The volumes of the charts agree on overlaps

The change of variables between two charts, and one measure on a compact manifold that agrees
with the volume of every chart on the domain of the chart.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

/-- The Gram determinant after a linear change of coordinates. -/
theorem volume_gram_comp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : E →L[ℝ] V) (A : E →L[ℝ] E) :
    (Matrix.of fun i j : Fin 3 => ⟪L (A (EuclideanSpace.single i (1 : ℝ))),
      L (A (EuclideanSpace.single j (1 : ℝ)))⟫_ℝ).det
      = A.det ^ 2 * (Matrix.of fun i j : Fin 3 => ⟪L (EuclideanSpace.single i (1 : ℝ)),
      L (EuclideanSpace.single j (1 : ℝ))⟫_ℝ).det := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb
  set a := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) with ha
  have hA : ∀ i, A (EuclideanSpace.single i (1 : ℝ))
      = ∑ k, a k i • (EuclideanSpace.single k (1 : ℝ) : E) := by
    intro i
    have h := b.sum_repr (A (EuclideanSpace.single i (1 : ℝ)))
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [ha, hb, LinearMap.toMatrix_apply]
  have hdet : A.det = a.det := (LinearMap.det_toMatrix b (A : E →ₗ[ℝ] E)).symm
  have hmat : (Matrix.of fun i j : Fin 3 => ⟪L (A (EuclideanSpace.single i (1 : ℝ))),
      L (A (EuclideanSpace.single j (1 : ℝ)))⟫_ℝ)
      = a.transpose * (Matrix.of fun i j : Fin 3 => ⟪L (EuclideanSpace.single i (1 : ℝ)),
      L (EuclideanSpace.single j (1 : ℝ))⟫_ℝ) * a := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hA, map_sum, map_smul,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

/-- The transition map between two charts. -/
def volume_tau (x₀ x₁ : M) (y : E) : E := extChartAt (𝓡 3) x₁ (volume_psi x₀ y)

theorem volume_tau_diff (x₀ x₁ : M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (h1 : volume_psi x₀ y ∈ (extChartAt (𝓡 3) x₁).source) :
    DifferentiableAt ℝ (volume_tau x₀ x₁) y := by
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, E) ∞ (extChartAt (𝓡 3) x₁) (volume_psi x₀ y) :=
    contMDiffAt_extChartAt' (by rwa [extChartAt_source] at h1)
  have h3 := h2.comp y (volume_psi_smoothAt x₀ hy)
  exact (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt (by simp)

theorem volume_D_tau (x₀ x₁ : M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (h1 : volume_psi x₀ y ∈ (extChartAt (𝓡 3) x₁).source) (v : E) :
    (volume_D x₀ y v : E)
      = (volume_D x₁ (volume_tau x₀ x₁ y) (fderiv ℝ (volume_tau x₀ x₁) y v) : E) := by
  have hev : volume_psi x₀ =ᶠ[𝓝 y] volume_psi x₁ ∘ volume_tau x₀ x₁ := by
    have h2 : ContinuousAt (volume_psi x₀) y := (volume_psi_smoothAt x₀ hy).continuousAt
    filter_upwards [h2.preimage_mem_nhds ((volume_source_open x₁).mem_nhds h1)] with z hz
    exact ((extChartAt (𝓡 3) x₁).left_inv hz).symm
  have ht : volume_tau x₀ x₁ y ∈ (extChartAt (𝓡 3) x₁).target :=
    (extChartAt (𝓡 3) x₁).map_source h1
  have hc := mfderiv_comp y ((volume_psi_smoothAt x₁ ht).mdifferentiableAt (by simp))
    (volume_tau_diff x₀ x₁ hy h1).mdifferentiableAt
  have he : mfderiv (𝓡 3) (𝓡 3) (volume_psi x₀) y
      = mfderiv (𝓡 3) (𝓡 3) (volume_psi x₁ ∘ volume_tau x₀ x₁) y := hev.mfderiv_eq
  change (mfderiv (𝓡 3) (𝓡 3) (volume_psi x₀) y v : E) = _
  rw [he, hc, mfderiv_eq_fderiv]
  rfl

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]

omit [IsManifold (𝓡 3) ∞ M] in
theorem volume_inner_congr {p q : M} (h : p = q) (v w v' w' : E) (hv : v = v') (hw : w = w') :
    (⟪(show TangentSpace (𝓡 3) p from v), (show TangentSpace (𝓡 3) p from w)⟫_ℝ)
      = ⟪(show TangentSpace (𝓡 3) q from v'), (show TangentSpace (𝓡 3) q from w')⟫_ℝ := by
  subst h hv hw
  rfl

theorem volume_density_tau (x₀ x₁ : M) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (h1 : volume_psi x₀ y ∈ (extChartAt (𝓡 3) x₁).source) :
    chartDensity x₀ y = |(fderiv ℝ (volume_tau x₀ x₁) y).det|
      * chartDensity x₁ (volume_tau x₀ x₁ y) := by
  have hp : volume_psi x₀ y = volume_psi x₁ (volume_tau x₀ x₁ y) :=
    ((extChartAt (𝓡 3) x₁).left_inv h1).symm
  have hg : volume_gram x₀ y = Matrix.of fun i j : Fin 3 =>
      ⟪volume_D x₁ (volume_tau x₀ x₁ y) (fderiv ℝ (volume_tau x₀ x₁) y
        (EuclideanSpace.single i (1 : ℝ))),
      volume_D x₁ (volume_tau x₀ x₁ y) (fderiv ℝ (volume_tau x₀ x₁) y
        (EuclideanSpace.single j (1 : ℝ)))⟫_ℝ := by
    ext i j
    exact volume_inner_congr hp _ _ _ _ (volume_D_tau x₀ x₁ hy h1 _) (volume_D_tau x₀ x₁ hy h1 _)
  rw [volume_density_eq, volume_density_eq, hg, volume_gram_comp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

omit [IsManifold (𝓡 3) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)] in
theorem volume_tau_image (x₀ x₁ : M) {s : Set M} (h0 : s ⊆ (extChartAt (𝓡 3) x₀).source)
    (h1 : s ⊆ (extChartAt (𝓡 3) x₁).source) :
    volume_tau x₀ x₁ '' ((extChartAt (𝓡 3) x₀).target ∩ volume_psi x₀ ⁻¹' s)
      = (extChartAt (𝓡 3) x₁).target ∩ volume_psi x₁ ⁻¹' s := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy, hys⟩, rfl⟩
    refine ⟨(extChartAt (𝓡 3) x₁).map_source (h1 hys), ?_⟩
    change volume_psi x₁ (volume_tau x₀ x₁ y) ∈ s
    have : volume_psi x₁ (volume_tau x₀ x₁ y) = volume_psi x₀ y :=
      (extChartAt (𝓡 3) x₁).left_inv (h1 hys)
    rw [this]
    exact hys
  · rintro ⟨hz, hzs⟩
    have hl : volume_psi x₀ (extChartAt (𝓡 3) x₀ (volume_psi x₁ z)) = volume_psi x₁ z :=
      (extChartAt (𝓡 3) x₀).left_inv (h0 hzs)
    refine ⟨extChartAt (𝓡 3) x₀ (volume_psi x₁ z),
      ⟨(extChartAt (𝓡 3) x₀).map_source (h0 hzs), ?_⟩, ?_⟩
    · change volume_psi x₀ _ ∈ s
      rw [hl]
      exact hzs
    · rw [volume_tau, hl]
      exact (extChartAt (𝓡 3) x₁).right_inv hz

omit [IsManifold (𝓡 3) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)] in
theorem volume_tau_injOn (x₀ x₁ : M) {s : Set M}
    (h1 : s ⊆ (extChartAt (𝓡 3) x₁).source) :
    InjOn (volume_tau x₀ x₁) ((extChartAt (𝓡 3) x₀).target ∩ volume_psi x₀ ⁻¹' s) := by
  rintro y ⟨hy, hys⟩ z ⟨hz, hzs⟩ h
  exact (extChartAt (𝓡 3) x₀).symm.injOn hy hz
    ((extChartAt (𝓡 3) x₁).injOn (h1 hys) (h1 hzs) h)

variable [MeasurableSpace M] [BorelSpace M]

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)] in
theorem volume_preimage_meas (x₀ : M) {s : Set M} (hs : MeasurableSet s) :
    MeasurableSet ((extChartAt (𝓡 3) x₀).target ∩ volume_psi x₀ ⁻¹' s) := by
  have hc : Continuous ((extChartAt (𝓡 3) x₀).target.domRestrict (volume_psi x₀)) :=
    (volume_psi_smooth x₀).continuousOn.domRestrict
  have h := (volume_target_open x₀).measurableSet.subtype_image (hc.measurable hs)
  convert h using 1
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨y, h1⟩, h2, rfl⟩
  · rintro ⟨z, h2, rfl⟩
    exact ⟨z.2, h2⟩

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)] in
theorem volume_psi_aemeas (x₀ : M) {μ : Measure E} :
    AEMeasurable (volume_psi x₀) (μ.restrict (extChartAt (𝓡 3) x₀).target) :=
  (volume_psi_smooth x₀).continuousOn.aemeasurable (volume_target_open x₀).measurableSet

theorem volume_chartVol_apply (x₀ : M) {s : Set M} (hs : MeasurableSet s) :
    chartVol x₀ s = ∫⁻ y in (extChartAt (𝓡 3) x₀).target ∩ volume_psi x₀ ⁻¹' s,
      ENNReal.ofReal (chartDensity x₀ y) := by
  rw [chartVol, Measure.map_apply_of_aemeasurable (volume_psi_aemeas x₀) hs,
    Measure.restrict_apply' (volume_target_open x₀).measurableSet, inter_comm,
    withDensity_apply _ (volume_preimage_meas x₀ hs)]

/-- The volumes of two charts agree on the overlap. -/
theorem volume_chartVol_eq (x₀ x₁ : M) {s : Set M} (hs : MeasurableSet s)
    (h0 : s ⊆ (extChartAt (𝓡 3) x₀).source) (h1 : s ⊆ (extChartAt (𝓡 3) x₁).source) :
    chartVol x₀ s = chartVol x₁ s := by
  rw [volume_chartVol_apply x₀ hs, volume_chartVol_apply x₁ hs, ← volume_tau_image x₀ x₁ h0 h1,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (volume_preimage_meas x₀ hs)
      (f' := fun y => fderiv ℝ (volume_tau x₀ x₁) y)
      (fun y hy => (volume_tau_diff x₀ x₁ hy.1 (h1 hy.2)).hasFDerivAt.hasFDerivWithinAt)
      (volume_tau_injOn x₀ x₁ h1)]
  refine setLIntegral_congr_fun (volume_preimage_meas x₀ hs) fun y hy => ?_
  rw [volume_density_tau x₀ x₁ hy.1 (h1 hy.2), ENNReal.ofReal_mul (abs_nonneg _)]

theorem volume_chartVol_inter (x₀ : M) {s : Set M} (hs : MeasurableSet s) :
    chartVol x₀ s = chartVol x₀ (s ∩ (extChartAt (𝓡 3) x₀).source) := by
  rw [volume_chartVol_apply x₀ hs,
    volume_chartVol_apply x₀ (hs.inter (volume_source_open x₀).measurableSet)]
  congr 2
  ext y
  simp only [mem_inter_iff, mem_preimage]
  exact ⟨fun h => ⟨h.1, h.2, (extChartAt (𝓡 3) x₀).map_target h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩

theorem volume_exists_partial (t : Finset M) : ∃ m : Measure M, ∀ x : M, ∀ s : Set M,
    MeasurableSet s → s ⊆ (extChartAt (𝓡 3) x).source →
      s ⊆ ⋃ z ∈ t, (extChartAt (𝓡 3) z).source → m s = chartVol x s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, fun x s _ _ h => ?_⟩
    have : s = ∅ := by simpa using h
    simp [this]
  | insert a t _ ih =>
    obtain ⟨m, hm⟩ := ih
    set W : Set M := ⋃ z ∈ t, (extChartAt (𝓡 3) z).source with hW
    have hWm : MeasurableSet W :=
      (isOpen_biUnion fun z _ => volume_source_open z).measurableSet
    refine ⟨m.restrict W + (chartVol a).restrict Wᶜ, fun x s hs hx h => ?_⟩
    rw [add_apply, Measure.restrict_apply hs, Measure.restrict_apply hs,
      hm x _ (hs.inter hWm) (inter_subset_left.trans hx) inter_subset_right,
      volume_chartVol_eq a x (hs.inter hWm.compl) ?_ (inter_subset_left.trans hx),
      ← sdiff_eq, measure_inter_add_sdiff s hWm]
    rintro y ⟨hy, hyW⟩
    have h2 := h hy
    rw [Finset.set_biUnion_insert] at h2
    exact h2.resolve_right hyW

/-- One measure that agrees with every chart volume on the domain of the chart. -/
theorem volume_exists_glue [CompactSpace M] : ∃ m : Measure M, ∀ x : M, ∀ s : Set M,
    MeasurableSet s → s ⊆ (extChartAt (𝓡 3) x).source → m s = chartVol x s := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : M => (extChartAt (𝓡 3) x).source)
    fun x => extChartAt_source_mem_nhds x
  obtain ⟨m, hm⟩ := volume_exists_partial t
  refine ⟨m, fun x s hs hx => hm x s hs hx ?_⟩
  rw [ht]
  exact subset_univ s

/-- On the domain of a chart the volume is the volume in this chart. -/
theorem volume_restrict_eq [CompactSpace M] (x₀ : M) :
    (vol M).restrict (extChartAt (𝓡 3) x₀).source = chartVol x₀ := by
  obtain ⟨m, hm⟩ := volume_exists_glue (M := M)
  have hle : ∀ x : M, chartVol x ≤ m := by
    intro x
    refine Measure.le_iff.2 fun s hs => ?_
    rw [volume_chartVol_inter x hs,
      ← hm x _ (hs.inter (volume_source_open x).measurableSet) inter_subset_right]
    exact measure_mono inter_subset_left
  have hvm : vol M ≤ m := iSup_le hle
  have hcv : chartVol x₀ ≤ vol M := le_iSup (fun x : M => chartVol x) x₀
  refine le_antisymm (Measure.le_iff.2 fun s hs => ?_) (Measure.le_iff.2 fun s hs => ?_)
  · rw [Measure.restrict_apply hs, volume_chartVol_inter x₀ hs,
      ← hm x₀ _ (hs.inter (volume_source_open x₀).measurableSet) inter_subset_right]
    exact hvm _
  · rw [Measure.restrict_apply hs, volume_chartVol_inter x₀ hs]
    exact hcv _

end ClosedNS
