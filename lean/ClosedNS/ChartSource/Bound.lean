-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartSource.Norms
public import ClosedNS.ChartSource.Calc

/-!
# The norm of the linearized source

Hölder's inequality with the exponents `2` and `6` bounds the norm in `L^{3/2}` of the linearized
source by the norm of the gradient of `a` and the energy of the other field.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

universe u

theorem chartSource_holder : ENNReal.HolderTriple 2 6 (3 / 2) := ⟨by
  rw [ENNReal.inv_div (by simp) (by simp)]
  refine (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp [ENNReal.div_eq_top_iff])).1 ?_
  rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_div]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num⟩

/-- The sum of the derivative and a small multiple of the field, as a real function. -/
def chartSource_P (κ : ℝ) (w : E → E) : E → ℝ :=
  (3 : ℝ) • (fun y => ‖Flat.grad w y‖) + κ • fun y => ‖w y‖

theorem chartSource_P_norm {κ : ℝ} (hκ : 0 ≤ κ) {w : E → E} {μ : Measure E}
    (h1 : AEStronglyMeasurable (Flat.grad w) μ) (h2 : AEStronglyMeasurable w μ) :
    eLpNorm (chartSource_P κ w) 2 μ
      ≤ 3 * eLpNorm (Flat.grad w) 2 μ + ENNReal.ofReal κ * eLpNorm w 2 μ := by
  refine (eLpNorm_add_le one_le_two).trans (le_of_eq ?_)
  rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm _ h1, eLpNorm_norm _ h2,
    Real.eNorm_of_nonneg hκ, Real.eNorm_of_nonneg (by norm_num), ENNReal.ofReal_ofNat]

theorem chartSource_P_le (κ : ℝ) (w : E → E) (y : E) :
    ‖fderiv ℝ w y‖ + κ * ‖w y‖ ≤ chartSource_P κ w y := by
  have h1 := Flat.flow_norm_fderiv_le w y
  simp only [chartSource_P, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Hölder's inequality for the two products in the source. -/
theorem chartSource_two_products {μ : Measure E} {F a v : E → E} {κ : ℝ}
    (hF : AEStronglyMeasurable F μ) (ha : AEStronglyMeasurable a μ) (hv : AEStronglyMeasurable v μ)
    (h : ∀ᵐ y ∂μ, ‖F y‖ ≤ chartSource_K * (chartSource_P κ a y * ‖v y‖
      + chartSource_P κ v y * ‖a y‖)) :
    eLpNorm F (3 / 2) μ ≤ ENNReal.ofReal chartSource_K
      * (eLpNorm (chartSource_P κ a) 2 μ * eLpNorm v 6 μ
        + eLpNorm (chartSource_P κ v) 2 μ * eLpNorm a 6 μ) := by
  have := chartSource_holder
  have h0 : (0 : ℝ≥0∞) < 3 / 2 := ENNReal.div_pos (by norm_num) (by norm_num)
  have h1 : eLpNorm F (3 / 2) μ ≤ eLpNorm (chartSource_K •
      ((chartSource_P κ a • fun y => ‖v y‖) + chartSource_P κ v • fun y => ‖a y‖)) (3 / 2) μ :=
    eLpNorm_mono_ae_real hF h
  refine h1.trans ?_
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg chartSource_K_nonneg]
  refine mul_le_mul_right ((eLpNorm_add_le Flat.fact_one_le_three_halves.out).trans
    (add_le_add ?_ ?_)) _
  · rw [← eLpNorm_norm _ hv]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos h0
  · rw [← eLpNorm_norm _ ha]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos h0

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The bound of the linearized source in a ball of the chart. -/
theorem chartSource_source_norm : ∃ C : ℝ, 0 < C ∧ ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M)
    (G : E → E →L[ℝ] E) (R : ℝ), IsScaledChart p ℓ ρ A Φ G → 0 < R → R ≤ ρ → A * ℓ * R ≤ 1 →
    ∀ a : E → E, ContDiff ℝ ∞ a → HasCompactSupport a → ∀ u : VF M, IsSmooth u → ∀ F : E → E,
      AEStronglyMeasurable F ((volume : Measure E).restrict (ball 0 R)) →
      (∀ y ∈ ball (0 : E) R,
        F y = chartSource_L G a y (fderiv ℝ (hat ℓ Φ G u) y) (hat ℓ Φ G u y)) →
      eLpNorm F (3 / 2) ((volume : Measure E).restrict (ball 0 R))
        ≤ ENNReal.ofReal (C * √(fullEnergy u)) * Flat.gradNorm a := by
  obtain ⟨C₁, hC₁, h1⟩ := chartSource_hat_energy (M := M)
  obtain ⟨S, hS⟩ := chartSource_sobolev
  have hK := chartSource_K_nonneg
  have hV := chartSource_V_nonneg
  refine ⟨chartSource_K * (3 + chartSource_V * S + 4 * S) * C₁ + 1, by positivity,
    fun p ℓ ρ A Φ G R h hR hRρ hAR a ha hac u hu F hF hFL => ?_⟩
  obtain ⟨b1, b2, b3⟩ := h1 p ℓ ρ A Φ G R h hR hRρ hAR u hu
  have hκ : 0 ≤ A * ℓ := (mul_pos h.const_pos h.scale_pos).le
  set v := hat ℓ Φ G u with hvdef
  set μ := (volume : Measure E).restrict (ball 0 R) with hμ
  set N := √(fullEnergy u) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  set g := Flat.gradNorm a with hg
  have hv := chartSource_hat_meas h hRρ hu
  have hvg := chartSource_grad_meas h hRρ hu
  have ham : AEStronglyMeasurable a μ := ha.continuous.aestronglyMeasurable
  have hag : AEStronglyMeasurable (Flat.grad a) μ :=
    (Flat.flow_continuous_grad ha).aestronglyMeasurable
  have c1 : eLpNorm a 6 μ ≤ S * g :=
    (eLpNorm_mono_measure a Measure.restrict_le_self).trans (hS a ha hac)
  have c2 : eLpNorm (Flat.grad a) 2 μ ≤ g := by
    rw [hg, chartSource_gradNorm_eq ha]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have c3 : ENNReal.ofReal (A * ℓ) * eLpNorm a 2 μ ≤ ENNReal.ofReal chartSource_V * (S * g) :=
    (chartSource_two_six hR hκ hAR ham).trans (mul_le_mul_right c1 _)
  have d1 : eLpNorm (chartSource_P (A * ℓ) a) 2 μ
      ≤ 3 * g + ENNReal.ofReal chartSource_V * (S * g) :=
    (chartSource_P_norm hκ hag ham).trans (by gcongr)
  have d2 : eLpNorm (chartSource_P (A * ℓ) v) 2 μ
      ≤ 3 * ENNReal.ofReal (C₁ * N) + ENNReal.ofReal (C₁ * N) :=
    (chartSource_P_norm hκ hvg hv).trans (by gcongr)
  have hpt : ∀ᵐ y ∂μ, ‖F y‖ ≤ chartSource_K * (chartSource_P (A * ℓ) a y * ‖v y‖
      + chartSource_P (A * ℓ) v y * ‖a y‖) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [hFL y hy]
    refine (chartSource_L_bound h (ball_subset_ball hRρ hy) (ha.differentiable (by simp) y)
      _ _).trans ?_
    gcongr
    · exact chartSource_P_le _ _ _
    · exact chartSource_P_le _ _ _
  refine (chartSource_two_products hF ham hv hpt).trans ?_
  have e1 : ENNReal.ofReal (chartSource_K * (3 + chartSource_V * S + 4 * S) * (C₁ * N))
      = ENNReal.ofReal chartSource_K * (3 + ENNReal.ofReal chartSource_V * S + 4 * S)
        * ENNReal.ofReal (C₁ * N) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hV,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat]
  calc _ ≤ ENNReal.ofReal chartSource_K
        * ((3 * g + ENNReal.ofReal chartSource_V * (S * g)) * ENNReal.ofReal (C₁ * N)
          + (3 * ENNReal.ofReal (C₁ * N) + ENNReal.ofReal (C₁ * N)) * (S * g)) := by gcongr
    _ = ENNReal.ofReal (chartSource_K * (3 + chartSource_V * S + 4 * S) * (C₁ * N)) * g := by
        rw [e1]
        ring
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) g
        rw [add_mul, one_mul, mul_assoc _ C₁ N]
        linarith

end ClosedNS
