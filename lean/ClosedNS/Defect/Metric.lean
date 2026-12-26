-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Form

/-!
# The metric matrix of a chart is close to the identity

The matrix `mat G` and the inverse density, with their first two derivatives, differ from the
flat ones by a constant times `A ℓ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- A smooth function of a matrix field with small derivatives has small derivatives. -/
theorem defect_comp_bound {L F : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : L → F} {U 𝒢 : Set L} (hU : IsOpen U)
    (h𝒢 : IsCompact 𝒢) (h𝒢U : 𝒢 ⊆ U) (hw : ContDiffOn ℝ ∞ w U) : ∃ C : ℝ, 0 < C ∧
    ∀ (g : E → L) (ρ κ : ℝ), 0 ≤ κ → κ ≤ 1 → ContDiffOn ℝ ∞ g (ball 0 ρ) →
      (∀ y ∈ ball (0 : E) ρ, g y ∈ 𝒢) → (∀ y ∈ ball (0 : E) ρ, ‖iteratedFDeriv ℝ 1 g y‖ ≤ κ) →
      (∀ y ∈ ball (0 : E) ρ, ‖iteratedFDeriv ℝ 2 g y‖ ≤ κ) → ∀ y ∈ ball (0 : E) ρ,
        ‖w (g y) - w (g 0)‖ ≤ C * κ * ‖y‖ ∧ ‖iteratedFDeriv ℝ 1 (fun z => w (g z)) y‖ ≤ C * κ ∧
        ‖iteratedFDeriv ℝ 2 (fun z => w (g z)) y‖ ≤ C * κ := by
  have hb : ∀ i : ℕ, ∃ B : ℝ, ∀ z ∈ 𝒢, ‖iteratedFDerivWithin ℝ i w U z‖ ≤ B := fun i =>
    h𝒢.exists_bound_of_continuousOn
      ((hw.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn).mono h𝒢U)
  choose B hB using hb
  set C₀ : ℝ := max 1 (max (B 0) (max (B 1) (B 2))) with hC₀
  have hC₀1 : 1 ≤ C₀ := le_max_left _ _
  have hC : ∀ i ≤ 2, ∀ z ∈ 𝒢, ‖iteratedFDerivWithin ℝ i w U z‖ ≤ C₀ := by
    intro i hi z hz
    refine (hB i z hz).trans ?_
    interval_cases i <;> simp [hC₀]
  refine ⟨2 * C₀, by positivity, fun g ρ κ hκ hκ1 hg hgm h1 h2 => ?_⟩
  have hd : ∀ y ∈ ball (0 : E) ρ, DifferentiableAt ℝ (fun z => w (g z)) y ∧
      ‖fderiv ℝ (fun z => w (g z)) y‖ ≤ C₀ * κ := by
    intro y hy
    have hwd : HasFDerivAt w (fderiv ℝ w (g y)) (g y) :=
      ((hw.contDiffAt (hU.mem_nhds (h𝒢U (hgm y hy)))).differentiableAt (by simp)).hasFDerivAt
    have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
      ((hg.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hc := hwd.comp y hgd
    refine ⟨hc.differentiableAt, ?_⟩
    have he : fderiv ℝ (fun z => w (g z)) y = (fderiv ℝ w (g y)).comp (fderiv ℝ g y) := hc.fderiv
    rw [he]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hw1 : ‖fderiv ℝ w (g y)‖ ≤ C₀ := by
      have := hC 1 (by norm_num) (g y) (hgm y hy)
      rwa [iteratedFDerivWithin_of_isOpen 1 hU (h𝒢U (hgm y hy)), norm_iteratedFDeriv_one] at this
    gcongr
    rw [← norm_iteratedFDeriv_one]
    exact h1 y hy
  intro y hy
  have hρ : 0 < ρ := (norm_nonneg y).trans_lt (mem_ball_zero_iff.1 hy)
  refine ⟨?_, (norm_iteratedFDeriv_one _).trans_le ((hd y hy).2.trans (by gcongr; linarith)), ?_⟩
  · have := (convex_ball (0 : E) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (hd z hz).1) (fun z hz => (hd z hz).2) (mem_ball_self hρ) hy
    rw [sub_zero] at this
    refine this.trans ?_
    gcongr
    linarith
  · have h := norm_iteratedFDerivWithin_comp_le (n := 2) (N := ∞) (C := C₀) (D := √κ) hw hg
      (by simp)
      hU.uniqueDiffOn isOpen_ball.uniqueDiffOn (fun z hz => h𝒢U (hgm z hz)) hy
      (fun i hi => hC i hi _ (hgm y hy)) (fun i hi1 hi2 => ?_)
    · rw [iteratedFDerivWithin_of_isOpen 2 isOpen_ball hy, Real.sq_sqrt hκ] at h
      simpa [Function.comp_def] using h
    · rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hy]
      interval_cases i
      · rw [pow_one]
        refine (h1 y hy).trans ?_
        exact Real.le_sqrt_of_sq_le (by nlinarith)
      · rw [Real.sq_sqrt hκ]
        exact h2 y hy

theorem defect_det_smooth :
    ContDiff ℝ ∞ fun g : E →L[ℝ] E => LinearMap.det (g : E →ₗ[ℝ] E) := by
  have h : (fun g : E →L[ℝ] E => LinearMap.det (g : E →ₗ[ℝ] E))
      = fun g => Matrix.det (Matrix.of fun i j => (g (Flat.ee j)) i) := by
    funext g
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    refine congrArg Matrix.det ?_
    ext i j
    simp [LinearMap.toMatrix_apply, Flat.ee]
  have he : ∀ i j, ContDiff ℝ ∞ fun g : E →L[ℝ] E => (g (Flat.ee j)) i := fun i j =>
    ((EuclideanSpace.proj i : E →L[ℝ] ℝ) ∘L ContinuousLinearMap.apply ℝ E (Flat.ee j)).contDiff
  rw [h]
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  exact ((((((he 0 0).mul (he 1 1)).mul (he 2 2)).sub (((he 0 0).mul (he 1 2)).mul (he 2 1))).sub
    (((he 0 1).mul (he 1 0)).mul (he 2 2))).add (((he 0 1).mul (he 1 2)).mul (he 2 0))).add
    (((he 0 2).mul (he 1 0)).mul (he 2 1)) |>.sub (((he 0 2).mul (he 1 1)).mul (he 2 0))

/-- A symmetric matrix field and a density on a ball that are `κ`-close to the flat ones. -/
structure defect_Metric (ρ κ : ℝ) (W : E → E →L[ℝ] E) (m : E → ℝ) : Prop where
  smooth_W : ContDiffOn ℝ ∞ W (ball 0 ρ)
  smooth_m : ContDiffOn ℝ ∞ m (ball 0 ρ)
  symm : ∀ y ∈ ball (0 : E) ρ, ∀ v w, ⟪W y v, w⟫_ℝ = ⟪v, W y w⟫_ℝ
  zero : ∀ y ∈ ball (0 : E) ρ, ‖W y - 1‖ ≤ κ * ‖y‖
  one : ∀ y ∈ ball (0 : E) ρ, ‖iteratedFDeriv ℝ 1 W y‖ ≤ κ
  two : ∀ y ∈ ball (0 : E) ρ, ‖iteratedFDeriv ℝ 2 W y‖ ≤ κ
  dens : ∀ y ∈ ball (0 : E) ρ, ‖m y - 1‖ ≤ κ * ‖y‖

/-- The bounds for the matrix and the density as functions of the metric. -/
theorem defect_metric_aux : ∃ C : ℝ, 0 < C ∧ ∀ (G : E → E →L[ℝ] E) (ρ κ : ℝ), 0 ≤ κ → κ ≤ 1 →
    ContDiffOn ℝ ∞ G (ball 0 ρ) → (∀ y ∈ ball (0 : E) ρ, ‖G y - 1‖ ≤ 1 / 4) →
    (∀ y ∈ ball (0 : E) ρ, 1 / 2 ≤ dens G y) → G 0 = 1 →
    (∀ y ∈ ball (0 : E) ρ, ‖iteratedFDeriv ℝ 1 G y‖ ≤ κ) →
    (∀ y ∈ ball (0 : E) ρ, ‖iteratedFDeriv ℝ 2 G y‖ ≤ κ) →
    (∀ y ∈ ball (0 : E) ρ, ∀ v w, ⟪G y v, w⟫_ℝ = ⟪v, G y w⟫_ℝ) →
    defect_Metric ρ (C * κ) (mat G) fun y => (dens G y)⁻¹ := by
  set det : (E →L[ℝ] E) → ℝ := fun g => LinearMap.det (g : E →ₗ[ℝ] E) with hdet
  have hds : ContDiff ℝ ∞ det := defect_det_smooth
  set U : Set (E →L[ℝ] E) := {g | 0 < det g} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const hds.continuous
  set 𝒢 : Set (E →L[ℝ] E) := closedBall 1 (1 / 4) ∩ {g | 1 / 2 ≤ √(det g)} with h𝒢def
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper_real _
  have h𝒢 : IsCompact 𝒢 := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (Real.continuous_sqrt.comp hds.continuous))
  have h𝒢U : 𝒢 ⊆ U := fun g hg => Real.sqrt_pos.1 (lt_of_lt_of_le (by norm_num) hg.2)
  have hm : ContDiffOn ℝ ∞ (fun g : E →L[ℝ] E => (√(det g))⁻¹) U :=
    (hds.contDiffOn.sqrt fun g hg => (ne_of_gt hg)).inv fun g hg => (Real.sqrt_pos.2 hg).ne'
  have hW : ContDiffOn ℝ ∞ (fun g : E →L[ℝ] E => (√(det g))⁻¹ • g) U := hm.smul contDiffOn_id
  obtain ⟨C₁, hC₁, h₁⟩ := defect_comp_bound hU h𝒢 h𝒢U hW
  obtain ⟨C₂, hC₂, h₂⟩ := defect_comp_bound hU h𝒢 h𝒢U hm
  refine ⟨C₁ + C₂, by positivity, fun G ρ κ hκ hκ1 hG hs hdn hG0 hd1 hd2 hsy => ?_⟩
  have hmem : ∀ z ∈ ball (0 : E) ρ, G z ∈ 𝒢 := fun z hz =>
    ⟨by rw [mem_closedBall, dist_eq_norm]; exact hs z hz, hdn z hz⟩
  have hdens0 : det (G 0) = 1 := by
    rw [hG0]
    simp [hdet]
  have a := h₁ G ρ κ hκ hκ1 hG hmem hd1 hd2
  have b := h₂ G ρ κ hκ hκ1 hG hmem hd1 hd2
  have hmaps : MapsTo G (ball 0 ρ) U := fun z hz => h𝒢U (hmem z hz)
  have e1 : ∀ c, 0 ≤ c → C₁ * κ * c ≤ (C₁ + C₂) * κ * c := fun c hc => by gcongr; linarith
  have e2 : ∀ c, 0 ≤ c → C₂ * κ * c ≤ (C₁ + C₂) * κ * c := fun c hc => by gcongr; linarith
  have e3 : C₁ * κ ≤ (C₁ + C₂) * κ := by simpa using e1 1 zero_le_one
  refine ⟨hW.comp hG hmaps, hm.comp hG hmaps, fun y hy v w => ?_, fun y hy => ?_,
    fun y hy => (a y hy).2.1.trans e3, fun y hy => (a y hy).2.2.trans e3, fun y hy => ?_⟩
  · simp [mat, real_inner_smul_left, real_inner_smul_right, hsy y hy v w]
  · refine le_trans (le_of_eq ?_) ((a y hy).1.trans (e1 _ (norm_nonneg y)))
    simp only [hdens0]
    simp [hG0, mat, dens, hdet]
  · refine le_trans (le_of_eq ?_) ((b y hy).1.trans (e2 _ (norm_nonneg y)))
    simp only [hdens0]
    simp [dens, hdet]

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- The matrix and the density with their derivatives, for a chart in which `A ℓ` is at most
one. -/
theorem defect_metric : ∃ C : ℝ, 0 < C ∧ ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E),
    IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → A * ℓ ≤ 1 →
      defect_Metric ρ (C * (A * ℓ)) (mat G) fun y => (dens G y)⁻¹ := by
  obtain ⟨C, hC, H⟩ := defect_metric_aux
  refine ⟨C, hC, fun p ℓ ρ A Φ G h hℓ hAℓ => ?_⟩
  have hℓ0 := h.scale_pos
  have hA0 := h.const_pos
  have h0 : G 0 = 1 := by
    have := h.close 0 (mem_ball_self h.radius_pos)
    rw [norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  exact H G ρ (A * ℓ) (by positivity) hAℓ h.smooth_G h.small
    (fun y hy => ((chart_dens h).2 y hy).1) h0
    (fun y hy => (norm_iteratedFDeriv_one G).trans_le (h.deriv_one y hy))
    (fun z hz => (h.deriv_two z hz).trans (by nlinarith [mul_nonneg hA0.le hℓ0.le])) h.symm

end ClosedNS
