-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defs

/-!
# A metric matrix after an affine change of coordinates

A smooth matrix field `g` is moved by the affine map `y ↦ z₀ + ℓ L y`. The result is
`Lᵀ g(z₀ + ℓ L y) L`. Its derivatives of order one and two are of size `ℓ` and `ℓ²`.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

noncomputable section

namespace ClosedNS

/-- The metric matrix in the coordinates `y ↦ z₀ + ℓ L y`. -/
def chart_G (g : E → E →L[ℝ] E) (z₀ : E) (ℓ : ℝ) (L : E →L[ℝ] E) (y : E) : E →L[ℝ] E :=
  (ContinuousLinearMap.adjoint L) ∘L (g (z₀ + ℓ • L y)) ∘L L

/-- Conjugation of a matrix by `L`, as a continuous linear map. -/
def chart_conj (L : E →L[ℝ] E) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ E E E (ContinuousLinearMap.adjoint L)) ∘L
    ((ContinuousLinearMap.compL ℝ E E E).flip L)

theorem chart_G_eq (g : E → E →L[ℝ] E) (z₀ : E) (ℓ : ℝ) (L : E →L[ℝ] E) :
    chart_G g z₀ ℓ L = fun y => chart_conj L (g (z₀ + (ℓ • L) y)) := rfl

theorem chart_G_inner (g : E → E →L[ℝ] E) (z₀ : E) (ℓ : ℝ) (L : E →L[ℝ] E) (y v w : E) :
    ⟪chart_G g z₀ ℓ L y v, w⟫_ℝ = ⟪g (z₀ + ℓ • L y) (L v), L w⟫_ℝ := by
  simp [chart_G, ContinuousLinearMap.adjoint_inner_left]

theorem chart_conj_norm (L : E →L[ℝ] E) : ‖chart_conj L‖ ≤ ‖L‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B => ?_
  have h1 : chart_conj L B = (ContinuousLinearMap.adjoint L) ∘L (B ∘L L) := rfl
  have h2 : ‖ContinuousLinearMap.adjoint L‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ L
  rw [h1]
  calc _ ≤ ‖ContinuousLinearMap.adjoint L‖ * ‖B ∘L L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L‖ * (‖B‖ * ‖L‖) := by
      rw [h2]
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖L‖ ^ 2 * ‖B‖ := by ring

section

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- The derivative of a function between two linear maps. -/
theorem chart_affine_deriv {h : E → F} (S : F →L[ℝ] F') (z₀ : E) (K : E →L[ℝ] E) {y : E}
    (hh : DifferentiableAt ℝ h (z₀ + K y)) :
    HasFDerivAt (fun y => S (h (z₀ + K y))) (S ∘L (fderiv ℝ h (z₀ + K y)) ∘L K) y := by
  have h1 : HasFDerivAt (fun y => z₀ + K y) K y := K.hasFDerivAt.const_add z₀
  exact S.hasFDerivAt.comp y (HasFDerivAt.comp y (f := fun y => z₀ + K y) hh.hasFDerivAt h1)

theorem chart_affine_norm (S : F →L[ℝ] F') (B : E →L[ℝ] F) (K : E →L[ℝ] E) :
    ‖S ∘L B ∘L K‖ ≤ ‖S‖ * ‖B‖ * ‖K‖ := by
  calc _ ≤ ‖S‖ * ‖B ∘L K‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖S‖ * (‖B‖ * ‖K‖) := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := by ring

/-- The map `B ↦ S ∘ B ∘ K`. -/
def chart_sandwich (S : F →L[ℝ] F') (K : E →L[ℝ] E) : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F') :=
  (ContinuousLinearMap.compL ℝ E F F' S) ∘L ((ContinuousLinearMap.compL ℝ E E F).flip K)

theorem chart_sandwich_apply (S : F →L[ℝ] F') (K : E →L[ℝ] E) (B : E →L[ℝ] F) :
    chart_sandwich S K B = S ∘L B ∘L K := rfl

theorem chart_sandwich_norm (S : F →L[ℝ] F') (K : E →L[ℝ] E) :
    ‖chart_sandwich S K‖ ≤ ‖S‖ * ‖K‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B => ?_
  rw [chart_sandwich_apply]
  exact (chart_affine_norm S B K).trans_eq (by ring)

/-- The second derivative of a function between two linear maps. -/
theorem chart_affine_second {h : E → F} {U : Set E} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U)
    (S : F →L[ℝ] F') (z₀ : E) (K : E →L[ℝ] E) {y : E} (hy : z₀ + K y ∈ U) :
    ‖iteratedFDeriv ℝ 2 (fun y => S (h (z₀ + K y))) y‖
      ≤ ‖S‖ * ‖iteratedFDeriv ℝ 2 h (z₀ + K y)‖ * ‖K‖ ^ 2 := by
  have hh' : ContDiffOn ℝ ∞ (fderiv ℝ h) U := hh.fderiv_of_isOpen hU (by simp)
  have hd' : DifferentiableAt ℝ (fderiv ℝ h) (z₀ + K y) :=
    (hh'.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hc : Continuous fun y => z₀ + K y := by fun_prop
  have h2 : fderiv ℝ (fun y => S (h (z₀ + K y))) =ᶠ[𝓝 y] fun y =>
      chart_sandwich S K (fderiv ℝ h (z₀ + K y)) := by
    filter_upwards [(hU.preimage hc).mem_nhds hy] with z hz
    exact (chart_affine_deriv S z₀ K
      ((hh.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).fderiv
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_one, h2.fderiv_eq, (chart_affine_deriv _ z₀ K hd').fderiv]
  calc _ ≤ ‖chart_sandwich S K‖ * ‖fderiv ℝ (fderiv ℝ h) (z₀ + K y)‖ * ‖K‖ :=
        chart_affine_norm _ _ _
    _ ≤ (‖S‖ * ‖K‖) * ‖fderiv ℝ (fderiv ℝ h) (z₀ + K y)‖ * ‖K‖ := by
      gcongr
      exact chart_sandwich_norm _ _
    _ = _ := by ring

/-- The first two derivatives of a smooth function are bounded on a compact set. -/
theorem chart_deriv_bounds {h : E → F} {U K : Set E} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U)
    (hK : IsCompact K) (hKU : K ⊆ U) : ∃ B : ℝ, 0 ≤ B ∧ (∀ z ∈ K, ‖fderiv ℝ h z‖ ≤ B) ∧
      ∀ z ∈ K, ‖iteratedFDeriv ℝ 2 h z‖ ≤ B := by
  have hat : ∀ z ∈ K, ContDiffAt ℝ ∞ h z := fun z hz => hh.contDiffAt (hU.mem_nhds (hKU hz))
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ h) fun z hz =>
    ((hat z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ 2 h) fun z hz =>
    ((hat z hz).iteratedFDeriv_right (m := ∞) (i := 2) (by simp)).continuousAt.continuousWithinAt
  exact ⟨|B₁| + |B₂|, by positivity,
    fun z hz => (hB₁ z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))),
    fun z hz => (hB₂ z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩

end

/-- The bounds for the metric matrix after the affine change of coordinates. -/
theorem chart_G_bounds {g : E → E →L[ℝ] E} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {z₀ : E} {L : E →L[ℝ] E} {ℓ ρ B Λ : ℝ} (hℓ : 0 < ℓ) (hB : 0 ≤ B)
    (hin : ∀ y ∈ ball (0 : E) ρ, z₀ + ℓ • L y ∈ U)
    (hB1 : ∀ y ∈ ball (0 : E) ρ, ‖fderiv ℝ g (z₀ + ℓ • L y)‖ ≤ B)
    (hB2 : ∀ y ∈ ball (0 : E) ρ, ‖iteratedFDeriv ℝ 2 g (z₀ + ℓ • L y)‖ ≤ B)
    (hΛ : ‖L‖ ≤ Λ) (h1 : chart_G g z₀ ℓ L 0 = 1) :
    ContDiffOn ℝ ∞ (chart_G g z₀ ℓ L) (ball 0 ρ) ∧
    (∀ y ∈ ball (0 : E) ρ, ‖fderiv ℝ (chart_G g z₀ ℓ L) y‖ ≤ Λ ^ 3 * B * ℓ) ∧
    (∀ y ∈ ball (0 : E) ρ, ‖iteratedFDeriv ℝ 2 (chart_G g z₀ ℓ L) y‖ ≤ Λ ^ 4 * B * ℓ ^ 2) ∧
    ∀ y ∈ ball (0 : E) ρ, ‖chart_G g z₀ ℓ L y - 1‖ ≤ Λ ^ 3 * B * ℓ * ‖y‖ := by
  have hΛ0 : 0 ≤ Λ := (norm_nonneg L).trans hΛ
  have hK : ‖ℓ • L‖ ≤ ℓ * Λ := by
    rw [norm_smul, Real.norm_of_nonneg hℓ.le]
    gcongr
  have hS : ‖chart_conj L‖ ≤ Λ ^ 2 := (chart_conj_norm L).trans (by gcongr)
  have hd : ∀ y ∈ ball (0 : E) ρ, DifferentiableAt ℝ g (z₀ + (ℓ • L) y) := fun y hy =>
    (hg.contDiffAt (hU.mem_nhds (hin y hy))).differentiableAt (by simp)
  have hD : ∀ y ∈ ball (0 : E) ρ, HasFDerivAt (chart_G g z₀ ℓ L)
      (chart_sandwich (chart_conj L) (ℓ • L) (fderiv ℝ g (z₀ + (ℓ • L) y))) y := fun y hy =>
    chart_affine_deriv (chart_conj L) z₀ (ℓ • L) (hd y hy)
  have hb1 : ∀ y ∈ ball (0 : E) ρ, ‖fderiv ℝ (chart_G g z₀ ℓ L) y‖ ≤ Λ ^ 3 * B * ℓ := by
    intro y hy
    rw [(hD y hy).fderiv, chart_sandwich_apply]
    calc _ ≤ ‖chart_conj L‖ * ‖fderiv ℝ g (z₀ + (ℓ • L) y)‖ * ‖ℓ • L‖ := chart_affine_norm _ _ _
      _ ≤ Λ ^ 2 * B * (ℓ * Λ) := by
        gcongr
        exact hB1 y hy
      _ = _ := by ring
  refine ⟨?_, hb1, fun y hy => ?_, fun y hy => ?_⟩
  · refine (chart_conj L).contDiff.comp_contDiffOn (hg.comp (f := fun y => z₀ + ℓ • L y) ?_ hin)
    fun_prop
  · refine (chart_affine_second hU hg (chart_conj L) z₀ (ℓ • L) (hin y hy)).trans ?_
    calc _ ≤ Λ ^ 2 * B * (ℓ * Λ) ^ 2 := by
          gcongr
          exact hB2 y hy
      _ = _ := by ring
  · have h0 : (0 : E) ∈ ball (0 : E) ρ := mem_ball_self (pos_of_mem_ball hy)
    have h3 := (convex_ball (0 : E) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hD z hz).differentiableAt) hb1 h0 hy
    rwa [h1, sub_zero] at h3

/-- A positive multiple of an invertible matrix is invertible. -/
theorem chart_smul_invertible (L : E ≃L[ℝ] E) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    (ℓ • (L : E →L[ℝ] E)).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := ℓ⁻¹ • (L.symm : E →L[ℝ] E)) ?_ ?_ <;>
  · ext v
    simp [smul_smul, hℓ]

/-- On a compact set a continuous field of positive forms is bounded from below. -/
theorem chart_lower {g : E → E →L[ℝ] E} {K : Set E} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hpos : ∀ z ∈ K, ∀ v ≠ 0, 0 < ⟪g z v, v⟫_ℝ) :
    ∃ c, 0 < c ∧ ∀ z ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪g z v, v⟫_ℝ := by
  have hc : ContinuousOn (fun q : E × E => ⟪g q.1 q.2, q.2⟫_ℝ) (K ×ˢ sphere (0 : E) 1) := by
    refine ContinuousOn.inner (𝕜 := ℝ) (ContinuousOn.clm_apply ?_ continuousOn_snd) continuousOn_snd
    exact hg.comp continuousOn_fst fun q hq => hq.1
  obtain ⟨c, hc0, hc1⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_forall_le' hc (a := 0)
    fun q hq => hpos q.1 hq.1 q.2 (ne_zero_of_mem_unit_sphere ⟨q.2, hq.2⟩)
  refine ⟨c, hc0, fun z hz v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h1 := hc1 (z, ‖v‖⁻¹ • v) ⟨hz, by simp [norm_smul, hn]⟩
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at h1
  calc c * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪g z v, v⟫_ℝ)) * ‖v‖ ^ 2 := by gcongr
    _ = _ := by field_simp

end ClosedNS
