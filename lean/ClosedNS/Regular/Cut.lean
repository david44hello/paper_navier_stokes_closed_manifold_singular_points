-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelChart

/-!
# A field cut off to a chart

The components of a cut-off field in a chart, extended by zero, are smooth with compact support,
and their derivatives are bounded in the norms of the levels of `J`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

set_option linter.unusedSectionVars false

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- The components of the field `χ u` in the chart, extended by zero. -/
def regular_cut (ℓ ρ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (χ : M → ℝ) (u : VF M) : E → E :=
  (ball (0 : E) ρ).indicator (hat ℓ Φ G fun z => χ z • u z)

theorem regular_pre_compact (h : IsScaledChart p ℓ ρ A Φ G) {K : Set M} (hK : IsCompact K)
    (hs : K ⊆ Φ '' ball 0 ρ) : IsCompact (ball (0 : E) ρ ∩ Φ ⁻¹' K) := by
  set f : ball (0 : E) ρ → M := fun y => Φ y with hf
  have hc : Continuous f := continuousOn_iff_continuous_domRestrict.1 h.smooth.continuousOn
  have hi : Function.Injective f := fun a b hab => Subtype.ext (h.injOn a.2 b.2 hab)
  have ho : IsOpenMap f := by
    intro s hs
    have h1 : f '' s = Φ '' (Subtype.val '' s) := by rw [image_image]
    rw [h1]
    exact h.isOpen_image _ (Subtype.coe_image_subset _ _) (isOpen_ball.isOpenMap_subtypeVal s hs)
  have he := IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi ho
  have hr : K ⊆ range f := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hs hx
    exact ⟨⟨y, hy⟩, rfl⟩
  have h2 := ((he.isInducing.isCompact_preimage_iff hr).2 hK).image continuous_subtypeVal
  convert h2 using 1
  ext y
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨⟨y, h3⟩, h4, rfl⟩
  · rintro ⟨z, h3, rfl⟩
    exact ⟨z.2, h3⟩

theorem regular_cut_zero {χ : M → ℝ} (u : VF M) {y : E}
    (hy : y ∉ ball (0 : E) ρ ∩ Φ ⁻¹' tsupport χ) : regular_cut ℓ ρ Φ G χ u y = 0 := by
  by_cases h1 : y ∈ ball (0 : E) ρ
  · have h2 : χ (Φ y) = 0 := image_eq_zero_of_notMem_tsupport fun h => hy ⟨h1, h⟩
    rw [regular_cut, indicator_of_mem h1]
    simp only [hat, chartPull, h2, zero_smul, map_zero]
    exact smul_zero (A := E) _
  · rw [regular_cut, indicator_of_notMem h1]

theorem regular_cut_apply {χ : M → ℝ} (u : VF M) {y : E} (hy : y ∈ ball (0 : E) ρ)
    (h1 : χ (Φ y) = 1) : regular_cut ℓ ρ Φ G χ u y = hat ℓ Φ G u y := by
  rw [regular_cut, indicator_of_mem hy]
  simp [hat, chartPull, h1]

variable [CompactSpace M] [T2Space M]

theorem regular_cut_support (h : IsScaledChart p ℓ ρ A Φ G) {χ : M → ℝ}
    (hs : tsupport χ ⊆ Φ '' ball 0 ρ) (u : VF M) :
    HasCompactSupport (regular_cut ℓ ρ Φ G χ u) :=
  HasCompactSupport.intro (regular_pre_compact h (isClosed_tsupport χ).isCompact hs)
    fun _ hy => regular_cut_zero u hy

theorem regular_cut_smooth (h : IsScaledChart p ℓ ρ A Φ G) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ) {u : VF M}
    (hu : IsSmooth u) : ContDiff ℝ ∞ (regular_cut ℓ ρ Φ G χ u) := by
  have hK := regular_pre_compact h (isClosed_tsupport χ).isCompact hs
  have hsm : IsSmooth fun z => χ z • u z := ContMDiff.smul_section hχ hu
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ ball (0 : E) ρ
  · refine ((chart_hat_smooth h hsm).contDiffAt (isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [regular_cut, indicator_of_mem hz]
  · have h1 : (ball (0 : E) ρ ∩ Φ ⁻¹' tsupport χ)ᶜ ∈ 𝓝 y :=
      hK.isClosed.isOpen_compl.mem_nhds fun h => hy h.1
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [h1] with z hz
    exact regular_cut_zero u hz

variable [MeasurableSpace M] [BorelSpace M]

theorem regular_smul_aux (a b r : ℝ) (v : E) : a • b • r • v = r • a • b • v := by module

/-- The cut-off as a linear map on smooth solenoidal fields. -/
def regular_cutL (ℓ ρ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (χ : M → ℝ) :
    Sol M →ₗ[ℝ] (E → E) where
  toFun u := regular_cut ℓ ρ Φ G χ u.1
  map_add' u v := by
    funext y
    change regular_cut ℓ ρ Φ G χ (u.1 + v.1) y
      = regular_cut ℓ ρ Φ G χ u.1 y + regular_cut ℓ ρ Φ G χ v.1 y
    by_cases h1 : y ∈ ball (0 : E) ρ
    · simp only [regular_cut, indicator_of_mem h1, hat, chartPull, Pi.add_apply, smul_add, map_add]
      exact smul_add (A := E) _ _ _
    · simp only [regular_cut, indicator_of_notMem h1, add_zero]
  map_smul' r u := by
    funext y
    change regular_cut ℓ ρ Φ G χ (r • u.1) y = r • regular_cut ℓ ρ Φ G χ u.1 y
    by_cases h1 : y ∈ ball (0 : E) ρ
    · simp only [regular_cut, indicator_of_mem h1, hat, chartPull, Pi.smul_apply, map_smul]
      exact regular_smul_aux _ _ _ _
    · simp only [regular_cut, indicator_of_notMem h1, smul_zero]

theorem regular_cutL_apply (χ : M → ℝ) (u : Sol M) (y : E) :
    regular_cutL ℓ ρ Φ G χ u y = regular_cut ℓ ρ Φ G χ u.1 y := rfl

theorem regular_sobE_mono {f : E → E} {k m : ℕ} (h : k ≤ m) : Flat.sobE k f ≤ Flat.sobE m f :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

variable {𝓜 : EnergyModel M} {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V}
    {J : 𝓜.H →L[ℝ] 𝓜.H} {F N D' : ℝ → 𝓜.H →L[ℝ] 𝓜.H} {U : 𝓜.V ≃ₗᵢ[ℝ] 𝓜.H} (hS : IsHeat 𝓜 S D)
    (hF : IsRootFlow J F N D') (hU : ∀ v, 𝓜.j v = J (U v))
include hS hF hU

/-- The derivatives of the cut-off field are bounded in the norm of a higher level. -/
theorem regular_cut_bound (h : IsScaledChart p ℓ ρ A Φ G) (hsmall : A * ℓ * ρ ≤ 1 / 100)
    {χ : M → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ)
    (m k : ℕ) (hk : k + 2 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Sol M) (x : 𝓜.H),
      𝓜.toH u = (J ^ m) x → ∀ y, ‖iteratedFDeriv ℝ k (regular_cutL ℓ ρ Φ G χ u) y‖ ≤ C * ‖x‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := Flat.sobE_sup (F := E) k
  obtain ⟨C₂, hC₂, h2⟩ := level_chart hS hF hU m h hsmall hχ hs
  refine ⟨C₁ * C₂, by positivity, fun u x hux y => ?_⟩
  have h3 := h1 (regular_cut ℓ ρ Φ G χ u.1) (regular_cut_smooth h hχ hs u.2.1)
    (regular_cut_support h hs u.1) y
  have h4 : Flat.sobE m (regular_cut ℓ ρ Φ G χ u.1) ≤ ENNReal.ofReal (C₂ * ‖x‖) := h2 u x hux
  have h5 : ‖iteratedFDeriv ℝ k (regular_cut ℓ ρ Φ G χ u.1) y‖ₑ
      ≤ ENNReal.ofReal (C₁ * C₂ * ‖x‖) := by
    refine h3.trans ((mul_le_mul_right ((regular_sobE_mono hk).trans h4) _).trans ?_)
    rw [← ENNReal.ofReal_mul hC₁.le, mul_assoc]
  rw [← ofReal_norm] at h5
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5

end ClosedNS
