-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Rates.Flat
public import ClosedNS.Rates.Away

/-!
# The three estimates of Section 7

A solenoidal field is the sum of the moved cutoff fields and a remainder that is small in the
energy space. The gradient of the field has the full rate from below, the field is unbounded near
every center, and it has a better rate near every other point.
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
  [MeasurableSpace M] [BorelSpace M]

variable (𝓜 : EnergyModel M)

/-- Two solenoidal fields differ by a solenoidal field, whose element of the energy space is the
difference of the two elements. -/
theorem rates_rest {v w : VF M} (hv : v ∈ Sol M) (hw : w ∈ Sol M) {z : 𝓜.V}
    (h : 𝓜.ofField w = 𝓜.ofField v + z) : ∃ r : Sol M, w = v + r.1 ∧ 𝓜.toV r = z := by
  refine ⟨⟨w, hw⟩ - ⟨v, hv⟩, ?_, ?_⟩
  · exact (add_sub_cancel v w).symm
  · rw [map_sub, ← rates_ofField, ← rates_ofField, h, add_sub_cancel_left]

/-- The constant of `rates_energy_control`. -/
def rates_Control (C : ℝ) : Prop := ∀ u : Sol M,
  gradSq u.1 + l2Sq u.1 ≤ ENNReal.ofReal (C * ‖𝓜.toV u‖ ^ 2) ∧
    ∫⁻ x, ‖u.1 x‖ₑ ^ 6 ∂(vol M) ≤ ENNReal.ofReal (C * ‖𝓜.toV u‖ ^ 6)

theorem rates_rpow_pow {t : ℝ} (ht : 0 < t) (β : ℝ) (n : ℕ) : (t ^ β) ^ n = t ^ (β * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]

theorem rates_one_le {t β : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hβ : β ≤ 0) : 1 ≤ t ^ β :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 hβ

variable [T2Space M]

theorem rates_gradSq_add {u v : VF M} (hu : IsSmooth u) (hv : IsSmooth v) :
    gradSq (u + v) ≤ 2 * gradSq u + 2 * gradSq v := by
  have h1 := (rates_nablaSq_continuous hu).measurable
  have h2 := (rates_nablaSq_continuous hv).measurable
  calc gradSq (u + v) ≤ ∫⁻ x, (2 * nablaSq u x + 2 * nablaSq v x) ∂(vol M) :=
        lintegral_mono fun x => rates_nablaSq_add hu hv x
    _ = _ := by
        rw [lintegral_add_left (h1.const_mul 2), lintegral_const_mul _ h1,
          lintegral_const_mul _ h2]
        rfl

/-- The bound of the gradient from below. The numbers `X` and `Y` stand for the rate and for the
square integral of the cutoff field. -/
theorem rates_lower_real {c C C' η b X g : ℝ} (hc : 0 < c) (hC : 0 < C) (hX : 1 ≤ X)
    (h1 : 4 * C * (C' * η ^ 2) ≤ c / 8) (h2 : b ≤ c / 8) {e : ℝ} (h3 : 2 * e ≤ c / 8)
    (h : c * X ≤ 2 * (C * (2 * g + 2 * (C' * η ^ 2 * X)) + b / 2 * X) + 2 * e) :
    c / (8 * C) * X ≤ g := by
  have h4 : 4 * C * (C' * η ^ 2) * X ≤ c / 8 * X := by gcongr
  have h5 : b * X ≤ c / 8 * X := by gcongr
  have h6 : 2 * e ≤ c / 8 * X := h3.trans (le_mul_of_one_le_right (by positivity) hX)
  have h7 : c * X ≤ 8 * C * g := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end ClosedNS
