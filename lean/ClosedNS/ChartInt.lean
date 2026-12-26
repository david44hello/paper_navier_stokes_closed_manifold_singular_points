-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartCalc
public import ClosedNS.ChartInt.Push
public import ClosedNS.ChartInt.Measure

/-!
# Fields and integrals moved from a chart to the manifold

A smooth field with compact support in the chart defines a smooth field on `M`, solenoidal if
the field in the chart is solenoidal. Integrals over the image of the chart.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- A smooth field with compact support in the chart moves to a smooth field on `M`. -/
theorem chart_push (h : IsScaledChart p ℓ ρ A Φ G) [T2Space M] {V : E → E}
    (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) (hs : tsupport V ⊆ ball 0 ρ) :
    IsSmooth (push ℓ ρ Φ G V) ∧ (∀ x, x ∉ Φ '' tsupport V → push ℓ ρ Φ G V x = 0) ∧
      (∀ y ∈ ball 0 ρ, hat ℓ Φ G (push ℓ ρ Φ G V) y = V y) ∧
      ((∀ y, Flat.divg V y = 0) → ∀ x, divg (push ℓ ρ Φ G V) x = 0) := by
  exact ⟨chartInt_push_smooth h hV hc hs, fun x hx => chartInt_push_zero h V hx,
    fun y hy => chartInt_push_hat h V hy, chartInt_push_divg h hV hc hs⟩

variable [MeasurableSpace M] [BorelSpace M]

/-- Integrals in the chart. -/
theorem chart_lintegral [CompactSpace M] [T2Space M] (h : IsScaledChart p ℓ ρ A Φ G)
    {s : Set E} (hs : MeasurableSet s) (hsρ : s ⊆ ball 0 ρ) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in Φ '' s, f x ∂(vol M)
      = ENNReal.ofReal (ℓ ^ 3) * ∫⁻ y in s, f (Φ y) * ENNReal.ofReal (dens G y) := by
  rw [chartInt_vol_restrict h hs hsρ, lintegral_map' hf.aemeasurable (chartInt_aemeas h hs hsρ),
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ (chartInt_dens_aemeas h hs hsρ)
      _ hs (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul (pow_pos h.scale_pos 3).le, mul_assoc,
    mul_comm (ENNReal.ofReal (dens G y))]

theorem chart_integral [CompactSpace M] [T2Space M] (h : IsScaledChart p ℓ ρ A Φ G)
    {f : M → ℝ} (hf : Measurable f) (hs : ∀ x, x ∉ Φ '' ball 0 ρ → f x = 0) :
    ∫ x, f x ∂(vol M) = ℓ ^ 3 * ∫ y in ball 0 ρ, f (Φ y) * dens G y := by
  have hb : MeasurableSet (ball (0 : E) ρ) := measurableSet_ball
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, chartInt_vol_restrict h hb subset_rfl,
    integral_map (chartInt_aemeas h hb subset_rfl) hf.aestronglyMeasurable,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (chartInt_dens_aemeas h hb subset_rfl)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hb, ← integral_const_mul]
  refine setIntegral_congr_fun hb fun y hy => ?_
  have h1 : 0 ≤ ℓ ^ 3 * dens G y :=
    (mul_pos (pow_pos h.scale_pos 3) (chartCalc_dens_pos h hy)).le
  simp only [ENNReal.toReal_ofReal h1, smul_eq_mul]
  ring

end ClosedNS
