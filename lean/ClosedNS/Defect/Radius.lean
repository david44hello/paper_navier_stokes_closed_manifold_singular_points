-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Form

/-!
# The size of a chart

The image of a chart of radius `ρ` at scale `ℓ` has volume at least a multiple of `(ℓ ρ)³`, so
`ℓ ρ` is bounded on a closed manifold.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable (M) in
theorem defect_radius : ∃ C : ℝ, 0 < C ∧ ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E),
    IsScaledChart p ℓ ρ A Φ G → ℓ * ρ ≤ C := by
  have hfin : IsFiniteMeasure (vol M) := vol_finite
  set v : ℝ := (volume (ball (0 : E) 1)).toReal with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set V : ℝ := (vol M univ).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨1 + 2 * V / v, by positivity, fun p ℓ ρ A Φ G h => ?_⟩
  have hℓ := h.scale_pos
  have hρ := h.radius_pos
  have h1 := chart_lintegral h measurableSet_ball Subset.rfl (f := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter] at h1
  have h2 : ENNReal.ofReal (1 / 2) * volume (ball (0 : E) ρ)
      ≤ ∫⁻ y in ball (0 : E) ρ, ENNReal.ofReal (dens G y) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_ball fun y hy =>
      ENNReal.ofReal_le_ofReal ((chart_dens h).2 y hy).1
  have h3 : volume (ball (0 : E) ρ) = ENNReal.ofReal (ρ ^ 3) * ENNReal.ofReal v := by
    rw [Measure.addHaar_ball _ _ hρ.le, hv, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    simp
  have h4 : ENNReal.ofReal (ℓ ^ 3 * (1 / 2 * (ρ ^ 3 * v))) ≤ ENNReal.ofReal V := by
    rw [hV, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity), ← h3]
    calc _ ≤ ENNReal.ofReal (ℓ ^ 3) * ∫⁻ y in ball (0 : E) ρ, ENNReal.ofReal (dens G y) := by
          gcongr
      _ = vol M (Φ '' ball 0 ρ) := h1.symm
      _ ≤ _ := measure_mono (subset_univ _)
  have h5 : ℓ ^ 3 * (1 / 2 * (ρ ^ 3 * v)) ≤ V := (ENNReal.ofReal_le_ofReal_iff hV0).1 h4
  have h6 : (ℓ * ρ) ^ 3 ≤ 2 * V / v := by
    rw [le_div_iff₀ hv0]; nlinarith
  by_contra hcon
  push Not at hcon
  set x := ℓ * ρ
  have h7 : 0 ≤ 2 * V / v := by positivity
  have h8 : 1 ≤ x := by linarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) (by linarith : (0 : ℝ) ≤ x), sq_nonneg x,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) (by linarith : (0 : ℝ) ≤ x))
      (by linarith : (0 : ℝ) ≤ x)]

end ClosedNS
