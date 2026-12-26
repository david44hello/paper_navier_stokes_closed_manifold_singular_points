-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartInt
public import ClosedNS.LevelChart.CurlCurl

/-!
# Cutoff functions and fields cut off in a chart

Smooth cutoff functions on the manifold, their form in a chart, and the smooth extension by zero of
a vector field that is multiplied by such a function.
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

/-- A smooth function that is one near a closed set and has its support in an open set. -/
theorem levelChart_cutoff [CompactSpace M] [T2Space M] {S O : Set M} (hS : IsClosed S)
    (hO : IsOpen O) (hSO : S ⊆ O) : ∃ η : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η ∧ tsupport η ⊆ O ∧
      (∀ x ∈ S, ∀ᶠ z in 𝓝 x, η z = 1) ∧ ∀ x, η x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hO.isClosed_compl hS (disjoint_compl_left_iff_subset.2 hSO)
  refine ⟨f, f.contMDiff, fun x hx => ?_, fun x hx => ?_, h2⟩
  · by_contra hxO
    exact (notMem_tsupport_iff_eventuallyEq.2
      ((h0.filter_mono (nhds_le_nhdsSet hxO)).mono fun z hz => hz)) hx
  · exact h1.filter_mono (nhds_le_nhdsSet hx)

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem levelChart_continuousAt (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    ContinuousAt Φ y :=
  (h.smooth.contMDiffAt (isOpen_ball.mem_nhds hy)).continuousAt

theorem levelChart_continuousOn (h : IsScaledChart p ℓ ρ A Φ G) : ContinuousOn Φ (ball 0 ρ) :=
  h.smooth.continuousOn

theorem levelChart_inv_apply (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    Function.invFunOn Φ (ball 0 ρ) (Φ y) = y :=
  h.injOn.leftInvOn_invFunOn hy

theorem levelChart_inv_continuousOn (h : IsScaledChart p ℓ ρ A Φ G) :
    ContinuousOn (Function.invFunOn Φ (ball 0 ρ)) (Φ '' ball 0 ρ) := by
  rintro _ ⟨y, hy, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, levelChart_inv_apply h hy]
  intro V hV
  obtain ⟨O, hOV, hO, hyO⟩ := _root_.mem_nhds_iff.1 hV
  have h1 : IsOpen (Φ '' (O ∩ ball 0 ρ)) :=
    h.isOpen_image _ inter_subset_right (hO.inter isOpen_ball)
  rw [mem_map]
  refine mem_of_superset (h1.mem_nhds ⟨y, ⟨hyO, hy⟩, rfl⟩) ?_
  rintro _ ⟨z, ⟨hzO, hz⟩, rfl⟩
  rw [mem_preimage, levelChart_inv_apply h hz]
  exact hOV hzO

/-- The part of the chart that a compact subset of its image covers. -/
theorem levelChart_compact (h : IsScaledChart p ℓ ρ A Φ G) {S : Set M} (hS : IsCompact S)
    (hs : S ⊆ Φ '' ball 0 ρ) : IsCompact (ball 0 ρ ∩ Φ ⁻¹' S) := by
  have h1 : ball 0 ρ ∩ Φ ⁻¹' S = Function.invFunOn Φ (ball 0 ρ) '' S := by
    ext y
    constructor
    · rintro ⟨hy, hyS⟩
      exact ⟨Φ y, hyS, levelChart_inv_apply h hy⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hs hx
      rw [levelChart_inv_apply h hz]
      exact ⟨hz, hx⟩
  rw [h1]
  exact hS.image_of_continuousOn ((levelChart_inv_continuousOn h).mono hs)

/-- Extension by zero of a function that is smooth on an open set and zero off a compact part. -/
theorem levelChart_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {W K : Set E}
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) {f : E → F} (hf : ContDiffOn ℝ ∞ f W)
    (h0 : ∀ y ∈ W, y ∉ K → f y = 0) : W.indicator f ∈ Flat.levelChart_T K F := by
  have h1 : ∀ y, y ∉ K → W.indicator f y = 0 := by
    intro y hy
    by_cases hyW : y ∈ W
    · rw [indicator_of_mem hyW, h0 y hyW hy]
    · exact indicator_of_notMem hyW f
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, closure_minimal (fun y hy => ?_) hK.isClosed⟩
  · by_cases hy : y ∈ K
    · refine (hf.contDiffAt (hW.mem_nhds (hKW hy))).congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds (hKW hy)] with z hz
      exact indicator_of_mem hz f
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
      exact h1 z hz
  · by_contra hyK
    exact hy (h1 y hyK)

theorem levelChart_hat_smul (χ : M → ℝ) (u : VF M) (y : E) :
    hat ℓ Φ G (fun z => χ z • u z) y = χ (Φ y) • hat ℓ Φ G u y := by
  rw [hat, hat, chartPull, chartPull, map_smul]
  have key : ∀ (a b : ℝ) (w : E), a • b • w = b • a • w := fun a b w => smul_comm a b w
  exact key _ _ _

theorem levelChart_hat_add (u v : VF M) (y : E) :
    hat ℓ Φ G (u + v) y = hat ℓ Φ G u y + hat ℓ Φ G v y := by
  rw [hat, hat, hat, chartPull, chartPull, chartPull, Pi.add_apply, map_add]
  exact smul_add (A := E) _ _ _

theorem levelChart_hat_sub (u v : VF M) (y : E) :
    hat ℓ Φ G (u - v) y = hat ℓ Φ G u y - hat ℓ Φ G v y := by
  rw [hat, hat, hat, chartPull, chartPull, chartPull, Pi.sub_apply, map_sub]
  exact smul_sub (A := E) _ _ _

/-- The cutoff function in the chart, extended by zero. -/
def levelChart_rest (ρ : ℝ) (Φ : E → M) (χ : M → ℝ) : E → ℝ :=
  (ball (0 : E) ρ).indicator fun y => χ (Φ y)

/-- The field `χ u` in the chart, extended by zero. -/
def levelChart_cut (ℓ ρ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (χ : M → ℝ) (u : VF M) : E → E :=
  (ball (0 : E) ρ).indicator (hat ℓ Φ G fun z => χ z • u z)

/-- The support of the cutoff function in the chart. -/
def levelChart_K (ρ : ℝ) (Φ : E → M) (χ : M → ℝ) : Set E := ball 0 ρ ∩ Φ ⁻¹' tsupport χ

theorem levelChart_K_subset {χ : M → ℝ} : levelChart_K ρ Φ χ ⊆ ball 0 ρ := inter_subset_left

section Chi

variable [CompactSpace M] {χ : M → ℝ}

theorem levelChart_K_compact (h : IsScaledChart p ℓ ρ A Φ G) (hs : tsupport χ ⊆ Φ '' ball 0 ρ) :
    IsCompact (levelChart_K ρ Φ χ) :=
  levelChart_compact h (isClosed_tsupport χ).isCompact hs

theorem levelChart_comp_smoothOn (h : IsScaledChart p ℓ ρ A Φ G)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) : ContDiffOn ℝ ∞ (fun y => χ (Φ y)) (ball 0 ρ) :=
  contMDiffOn_iff_contDiffOn.1 (hχ.comp_contMDiffOn h.smooth)

theorem levelChart_rest_mem (h : IsScaledChart p ℓ ρ A Φ G) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ Φ '' ball 0 ρ) :
    levelChart_rest ρ Φ χ ∈ Flat.levelChart_T (levelChart_K ρ Φ χ) ℝ := by
  refine levelChart_ext isOpen_ball (levelChart_K_compact h hs) levelChart_K_subset
    (levelChart_comp_smoothOn h hχ) fun y hy hyK => ?_
  exact image_eq_zero_of_notMem_tsupport fun h1 => hyK ⟨hy, h1⟩

theorem levelChart_cut_apply {u : VF M} {y : E} (hy : y ∈ ball 0 ρ) :
    levelChart_cut ℓ ρ Φ G χ u y = levelChart_rest ρ Φ χ y • hat ℓ Φ G u y := by
  rw [levelChart_cut, levelChart_rest, indicator_of_mem hy, indicator_of_mem hy,
    levelChart_hat_smul]

theorem levelChart_cut_mem (h : IsScaledChart p ℓ ρ A Φ G) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ Φ '' ball 0 ρ) {u : VF M} (hu : IsSmooth u) :
    levelChart_cut ℓ ρ Φ G χ u ∈ Flat.levelChart_T (levelChart_K ρ Φ χ) E := by
  refine levelChart_ext isOpen_ball (levelChart_K_compact h hs) levelChart_K_subset ?_ ?_
  · refine ((levelChart_comp_smoothOn h hχ).smul (chart_hat_smooth h hu)).congr fun y _ => ?_
    exact levelChart_hat_smul χ u y
  · intro y hy hyK
    rw [levelChart_hat_smul, image_eq_zero_of_notMem_tsupport fun h1 => hyK ⟨hy, h1⟩, zero_smul]

theorem levelChart_cut_sub (u v : VF M) :
    levelChart_cut ℓ ρ Φ G χ (u - v)
      = levelChart_cut ℓ ρ Φ G χ u - levelChart_cut ℓ ρ Φ G χ v := by
  funext y
  by_cases hy : y ∈ ball (0 : E) ρ
  · rw [Pi.sub_apply, levelChart_cut_apply hy, levelChart_cut_apply hy, levelChart_cut_apply hy,
      levelChart_hat_sub, smul_sub]
  · simp only [levelChart_cut, Pi.sub_apply, indicator_of_notMem hy, sub_zero]

end Chi

end ClosedNS
