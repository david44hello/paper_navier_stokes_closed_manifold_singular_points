-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartCalc

/-!
# The volume on the image of a scaled chart

The volume on the image of the chart is the image of the measure `ℓ³ √(det G) dy`. This is the
change of variables formula in each preferred chart, and finitely many of these cover `M`.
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

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- The scaled chart, seen in a preferred chart. -/
def chartInt_tau (Φ : E → M) (x₀ : M) (y : E) : E := extChartAt (𝓡 3) x₀ (Φ y)

theorem chartInt_tau_diff (h : IsScaledChart p ℓ ρ A Φ G) (x₀ : M) {y : E} (hy : y ∈ ball 0 ρ)
    (h1 : Φ y ∈ (extChartAt (𝓡 3) x₀).source) : DifferentiableAt ℝ (chartInt_tau Φ x₀) y := by
  have h3 := (volume_phi_smoothAt x₀ h1).comp y (chartCalc_smoothAt h hy)
  exact (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt (by simp)

/-- The chain rule for the scaled chart and a preferred chart. -/
theorem chartInt_D_tau (h : IsScaledChart p ℓ ρ A Φ G) (x₀ : M) {y : E} (hy : y ∈ ball 0 ρ)
    (h1 : Φ y ∈ (extChartAt (𝓡 3) x₀).source) (v : E) :
    (chartCalc_D Φ y v : E)
      = (volume_D x₀ (chartInt_tau Φ x₀ y) (fderiv ℝ (chartInt_tau Φ x₀) y v) : E) := by
  have hev : Φ =ᶠ[𝓝 y] volume_psi x₀ ∘ chartInt_tau Φ x₀ := by
    have h2 : ContinuousAt Φ y := (chartCalc_smoothAt h hy).continuousAt
    filter_upwards [h2.preimage_mem_nhds ((volume_source_open x₀).mem_nhds h1)] with z hz
    exact ((extChartAt (𝓡 3) x₀).left_inv hz).symm
  have ht : chartInt_tau Φ x₀ y ∈ (extChartAt (𝓡 3) x₀).target :=
    (extChartAt (𝓡 3) x₀).map_source h1
  have hc := mfderiv_comp y ((volume_psi_smoothAt x₀ ht).mdifferentiableAt (by simp))
    (chartInt_tau_diff h x₀ hy h1).mdifferentiableAt
  have he : mfderiv (𝓡 3) (𝓡 3) Φ y
      = mfderiv (𝓡 3) (𝓡 3) (volume_psi x₀ ∘ chartInt_tau Φ x₀) y := hev.mfderiv_eq
  change (mfderiv (𝓡 3) (𝓡 3) Φ y v : E) = _
  rw [he, hc, mfderiv_eq_fderiv]
  rfl

omit [IsManifold (𝓡 3) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)] in
/-- The Gram determinant of the scaled chart. -/
theorem chartInt_gram (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    (Matrix.of fun i j : Fin 3 => ⟪chartCalc_D Φ y (EuclideanSpace.single i (1 : ℝ)),
      chartCalc_D Φ y (EuclideanSpace.single j (1 : ℝ))⟫_ℝ).det
      = (ℓ ^ 3) ^ 2 * LinearMap.det (G y : E →ₗ[ℝ] E) := by
  have h1 : (Matrix.of fun i j : Fin 3 => ⟪chartCalc_D Φ y (EuclideanSpace.single i (1 : ℝ)),
      chartCalc_D Φ y (EuclideanSpace.single j (1 : ℝ))⟫_ℝ)
      = ℓ ^ 2 • (Matrix.of fun i j : Fin 3 => G y (Flat.ee j) i).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    refine (h.metric y hy _ _).trans ?_
    congr 1
    exact chartCalc_inner_ee (G y (Flat.ee i)) j
  rw [h1, Matrix.det_smul, Matrix.det_transpose, ← chartCalc_det_eq, Fintype.card_fin]
  ring

/-- The densities in the scaled chart and in a preferred chart. -/
theorem chartInt_density (h : IsScaledChart p ℓ ρ A Φ G) (x₀ : M) {y : E} (hy : y ∈ ball 0 ρ)
    (h1 : Φ y ∈ (extChartAt (𝓡 3) x₀).source) :
    ℓ ^ 3 * dens G y = |(fderiv ℝ (chartInt_tau Φ x₀) y).det|
      * chartDensity x₀ (chartInt_tau Φ x₀ y) := by
  have hp : Φ y = volume_psi x₀ (chartInt_tau Φ x₀ y) :=
    ((extChartAt (𝓡 3) x₀).left_inv h1).symm
  have hg : (Matrix.of fun i j : Fin 3 => ⟪chartCalc_D Φ y (EuclideanSpace.single i (1 : ℝ)),
      chartCalc_D Φ y (EuclideanSpace.single j (1 : ℝ))⟫_ℝ) = Matrix.of fun i j : Fin 3 =>
      ⟪volume_D x₀ (chartInt_tau Φ x₀ y) (fderiv ℝ (chartInt_tau Φ x₀) y
        (EuclideanSpace.single i (1 : ℝ))),
      volume_D x₀ (chartInt_tau Φ x₀ y) (fderiv ℝ (chartInt_tau Φ x₀) y
        (EuclideanSpace.single j (1 : ℝ)))⟫_ℝ := by
    ext i j
    exact volume_inner_congr hp _ _ _ _ (chartInt_D_tau h x₀ hy h1 _)
      (chartInt_D_tau h x₀ hy h1 _)
  have h2 := chartInt_gram h hy
  rw [hg, volume_gram_comp] at h2
  have h3 := congrArg Real.sqrt h2
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (pow_pos h.scale_pos 3).le] at h3
  exact h3.symm

/-- A set on the manifold in the image of the scaled chart, seen in a preferred chart. -/
theorem chartInt_tau_image (Φ : E → M) (x₀ : M) {s : Set E} {a : Set M} (ha : a ⊆ Φ '' s)
    (h1 : a ⊆ (extChartAt (𝓡 3) x₀).source) :
    chartInt_tau Φ x₀ '' (s ∩ Φ ⁻¹' a) = (extChartAt (𝓡 3) x₀).target ∩ volume_psi x₀ ⁻¹' a := by
  ext z
  constructor
  · rintro ⟨y, ⟨-, hya⟩, rfl⟩
    refine ⟨(extChartAt (𝓡 3) x₀).map_source (h1 hya), ?_⟩
    have h2 : volume_psi x₀ (chartInt_tau Φ x₀ y) = Φ y :=
      (extChartAt (𝓡 3) x₀).left_inv (h1 hya)
    rw [mem_preimage, h2]
    exact hya
  · rintro ⟨hz, hza⟩
    obtain ⟨y, hy, hyz⟩ := ha hza
    refine ⟨y, ⟨hy, by rw [mem_preimage, hyz]; exact hza⟩, ?_⟩
    rw [chartInt_tau, hyz]
    exact (extChartAt (𝓡 3) x₀).right_inv hz

variable [MeasurableSpace M] [BorelSpace M]

/-- The part of a measurable set of the chart that goes to a measurable set. -/
theorem chartInt_preimage_meas (h : IsScaledChart p ℓ ρ A Φ G) {s : Set E} (hs : MeasurableSet s)
    (hsρ : s ⊆ ball 0 ρ) {a : Set M} (ha : MeasurableSet a) : MeasurableSet (s ∩ Φ ⁻¹' a) := by
  have hc : Continuous (s.domRestrict Φ) := (h.smooth.continuousOn.mono hsρ).domRestrict
  have h1 := hs.subtype_image (hc.measurable ha)
  convert h1 using 1
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨y, h1⟩, h2, rfl⟩
  · rintro ⟨z, h2, rfl⟩
    exact ⟨z.2, h2⟩

/-- The image of a measurable set is measurable. -/
theorem chartInt_image_meas (h : IsScaledChart p ℓ ρ A Φ G) {s : Set E} (hs : MeasurableSet s)
    (hsρ : s ⊆ ball 0 ρ) : MeasurableSet (Φ '' s) := by
  have hO : MeasurableSet (Φ '' ball 0 ρ) := (h.isOpen_image _ subset_rfl isOpen_ball).measurableSet
  have hc : Continuous ((Φ '' ball 0 ρ).domRestrict (chartCalc_inv ρ Φ)) := by
    refine ContinuousOn.domRestrict ?_
    rintro x ⟨y, hy, rfl⟩
    exact (chartCalc_inv_continuousAt h hy).continuousWithinAt
  have h1 := hO.subtype_image (hc.measurable hs)
  convert h1 using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨Φ y, mem_image_of_mem Φ (hsρ hy)⟩, ?_, rfl⟩
    change chartCalc_inv ρ Φ (Φ y) ∈ s
    rwa [chartCalc_inv_left h (hsρ hy)]
  · rintro ⟨⟨x, y, hy, rfl⟩, h2, rfl⟩
    have h3 : chartCalc_inv ρ Φ (Φ y) ∈ s := h2
    rw [chartCalc_inv_left h hy] at h3
    exact mem_image_of_mem Φ h3

theorem chartInt_aemeas (h : IsScaledChart p ℓ ρ A Φ G) {s : Set E} (hs : MeasurableSet s)
    (hsρ : s ⊆ ball 0 ρ) {μ : Measure E} : AEMeasurable Φ (μ.restrict s) :=
  (h.smooth.continuousOn.mono hsρ).aemeasurable hs

theorem chartInt_dens_aemeas (h : IsScaledChart p ℓ ρ A Φ G) {s : Set E} (hs : MeasurableSet s)
    (hsρ : s ⊆ ball 0 ρ) {μ : Measure E} :
    AEMeasurable (fun y => ENNReal.ofReal (ℓ ^ 3 * dens G y)) (μ.restrict s) :=
  ((((chartCalc_dens_smooth h).continuousOn.mono hsρ).aemeasurable hs).const_mul _).ennreal_ofReal

variable [CompactSpace M]

/-- The volume of a set in the image of the scaled chart and in one preferred chart. -/
theorem chartInt_vol_piece (h : IsScaledChart p ℓ ρ A Φ G) (x₀ : M) {s : Set E}
    (hs : MeasurableSet s) (hsρ : s ⊆ ball 0 ρ) {a : Set M} (ha : MeasurableSet a)
    (has : a ⊆ Φ '' s) (h1 : a ⊆ (extChartAt (𝓡 3) x₀).source) :
    vol M a = ∫⁻ y in s ∩ Φ ⁻¹' a, ENNReal.ofReal (ℓ ^ 3 * dens G y) := by
  have hm := chartInt_preimage_meas h hs hsρ ha
  have hinj : InjOn (chartInt_tau Φ x₀) (s ∩ Φ ⁻¹' a) := by
    rintro y ⟨hy, hya⟩ z ⟨hz, hza⟩ hyz
    exact h.injOn (hsρ hy) (hsρ hz) ((extChartAt (𝓡 3) x₀).injOn (h1 hya) (h1 hza) hyz)
  rw [volume_apply_chart x₀ ha h1, ← chartInt_tau_image Φ x₀ has h1,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
      (f' := fun y => fderiv ℝ (chartInt_tau Φ x₀) y)
      (fun y hy => (chartInt_tau_diff h x₀ (hsρ hy.1) (h1 hy.2)).hasFDerivAt.hasFDerivWithinAt)
      hinj]
  refine setLIntegral_congr_fun hm fun y hy => ?_
  rw [chartInt_density h x₀ (hsρ hy.1) (h1 hy.2), ENNReal.ofReal_mul (abs_nonneg _)]

/-- The volume on the image of a set in the chart, as the image of a measure in the chart. -/
theorem chartInt_vol_restrict (h : IsScaledChart p ℓ ρ A Φ G) {s : Set E} (hs : MeasurableSet s)
    (hsρ : s ⊆ ball 0 ρ) : (vol M).restrict (Φ '' s) = (((volume : Measure E).withDensity
      fun y => ENNReal.ofReal (ℓ ^ 3 * dens G y)).restrict s).map Φ := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : M => (extChartAt (𝓡 3) x).source)
    fun x => extChartAt_source_mem_nhds x
  refine Measure.ext_of_biUnion_eq_univ (S := (t : Set M))
    (s := fun x : M => (extChartAt (𝓡 3) x).source) t.countable_toSet (by simpa using ht) ?_
  intro x₀ _
  refine Measure.ext fun a ha => ?_
  have hS := (volume_source_open x₀).measurableSet
  have hI := chartInt_image_meas h hs hsρ
  have hb := ha.inter hS
  rw [Measure.restrict_apply ha, Measure.restrict_apply ha, Measure.restrict_apply hb,
    Measure.map_apply_of_aemeasurable (chartInt_aemeas h hs hsρ) hb, Measure.restrict_apply' hs,
    chartInt_vol_piece h x₀ hs hsρ (hb.inter hI) inter_subset_right
      (inter_subset_left.trans inter_subset_right)]
  have h2 : s ∩ Φ ⁻¹' (a ∩ (extChartAt (𝓡 3) x₀).source ∩ Φ '' s)
      = Φ ⁻¹' (a ∩ (extChartAt (𝓡 3) x₀).source) ∩ s := by
    ext y
    constructor
    · rintro ⟨hy, h3, -⟩
      exact ⟨h3, hy⟩
    · rintro ⟨h3, hy⟩
      exact ⟨hy, h3, mem_image_of_mem Φ hy⟩
  rw [h2, withDensity_apply]
  rw [inter_comm]
  exact chartInt_preimage_meas h hs hsρ hb

end ClosedNS
