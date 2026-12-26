-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Rates.Norms

/-!
# The norm of `H^s` of a concentrated field

A field whose square integral is of order `ℓ` and whose gradient has square integral of order
`ℓ⁻¹` has a norm of `H^s` of order `ℓ^(1/2-s)`. The K-functional is estimated with the zero
field for large `r` and with the field itself for small `r`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

/-- The integral of a power over a short interval. -/
theorem change_lint_small {s ℓ : ℝ} (hs : s < 1 / 2) (hℓ : 0 < ℓ) :
    ∫⁻ r in Ioc (0 : ℝ) ℓ, ENNReal.ofReal (r ^ (1 - 2 * s))
      = ENNReal.ofReal (ℓ ^ (2 - 2 * s) / (2 - 2 * s)) := by
  have h1 : (-1 : ℝ) < 1 - 2 * s := by linarith
  have h2 : IntegrableOn (fun r : ℝ => r ^ (1 - 2 * s)) (Ioc 0 ℓ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).1
      (intervalIntegral.intervalIntegrable_rpow' h1)
  have h3 := integral_rpow (a := 0) (b := ℓ) (Or.inl h1)
  have h4 : 1 - 2 * s + 1 = 2 - 2 * s := by ring
  rw [h4, Real.zero_rpow (by linarith), sub_zero, intervalIntegral.integral_of_le hℓ.le] at h3
  rw [← h3, ofReal_integral_eq_lintegral_ofReal h2]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact Real.rpow_nonneg hr.1.le _

/-- The integral of a power over a half-line. -/
theorem change_lint_large {s ℓ : ℝ} (hs : 0 < s) (hℓ : 0 < ℓ) :
    ∫⁻ r in Ioi ℓ, ENNReal.ofReal (r ^ (-1 - 2 * s))
      = ENNReal.ofReal (ℓ ^ (-(2 * s)) / (2 * s)) := by
  have h1 : -1 - 2 * s < -1 := by linarith
  have h2 := integrableOn_Ioi_rpow_of_lt h1 hℓ
  have h3 := integral_Ioi_rpow_of_lt h1 hℓ
  have h4 : -1 - 2 * s + 1 = -(2 * s) := by ring
  rw [h4, neg_div_neg_eq] at h3
  rw [← h3, ofReal_integral_eq_lintegral_ofReal h2]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact Real.rpow_nonneg (hℓ.trans hr).le _

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M]

theorem change_l2Sq_zero : l2Sq (0 : VF M) = 0 := by
  simp [l2Sq]

theorem change_gradSq_zero : gradSq (0 : VF M) = 0 := by
  simp [gradSq, nablaSq, volume_nabla_zero]

/-- The zero field as a competitor in the K-functional. -/
theorem change_kSq_l2 (r : ℝ) (f : VF M) : kSq r f ≤ l2Sq f := by
  refine (iInf_le _ ⟨0, sol_zero.1⟩).trans (le_of_eq ?_)
  simp only [sub_zero, change_l2Sq_zero, change_gradSq_zero, add_zero, mul_zero]

/-- The field itself as a competitor in the K-functional. -/
theorem change_kSq_h1 (r : ℝ) {f : VF M} (hf : IsSmooth f) :
    kSq r f ≤ ENNReal.ofReal (r ^ 2) * (l2Sq f + gradSq f) := by
  refine (iInf_le _ ⟨f, hf⟩).trans (le_of_eq ?_)
  simp only [sub_self, change_l2Sq_zero, zero_add]

theorem change_sobolev_zero (s : ℝ) : sobolevNorm s (0 : VF M) = 0 := by
  have h1 : ∀ r : ℝ, kSq r (0 : VF M) = 0 := fun r =>
    le_antisymm ((change_kSq_l2 r 0).trans (le_of_eq change_l2Sq_zero)) zero_le
  simp [sobolevNorm, h1, change_l2Sq_zero]

/-- The integral of the K-functional, split at `r = ℓ`. -/
theorem change_interp {s ℓ a : ℝ} (hs : 0 < s) (hs' : s < 1 / 2) (hℓ : 0 < ℓ) (ha : 0 ≤ a)
    {f : VF M} (hf : IsSmooth f) (h0 : l2Sq f ≤ ENNReal.ofReal (a * ℓ))
    (h1 : l2Sq f + gradSq f ≤ ENNReal.ofReal (a * ℓ⁻¹)) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-1 - 2 * s)) * kSq r f
      ≤ ENNReal.ofReal (a * (1 / (2 - 2 * s) + 1 / (2 * s)) * ℓ ^ (1 - 2 * s)) := by
  have hs2 : 0 < 2 - 2 * s := by linarith
  have e1 : ∫⁻ r in Ioc (0 : ℝ) ℓ, ENNReal.ofReal (r ^ (-1 - 2 * s)) * kSq r f
      ≤ ENNReal.ofReal (a * ℓ⁻¹) * ENNReal.ofReal (ℓ ^ (2 - 2 * s) / (2 - 2 * s)) := by
    rw [← change_lint_small hs' hℓ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have h2 : r ^ (1 - 2 * s) = r ^ (-1 - 2 * s) * r ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr.1]
      congr 1
      push_cast
      ring
    calc _ ≤ ENNReal.ofReal (r ^ (-1 - 2 * s)) *
          (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (a * ℓ⁻¹)) := by
          gcongr
          exact (change_kSq_h1 r hf).trans (by gcongr)
      _ = _ := by
          rw [h2, ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _)]
          ring
  have e2 : ∫⁻ r in Ioi ℓ, ENNReal.ofReal (r ^ (-1 - 2 * s)) * kSq r f
      ≤ ENNReal.ofReal (a * ℓ) * ENNReal.ofReal (ℓ ^ (-(2 * s)) / (2 * s)) := by
    rw [← change_lint_large hs hℓ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun r _ => ?_
    rw [mul_comm]
    gcongr
    exact (change_kSq_l2 r f).trans h0
  have hp1 : ℓ⁻¹ * ℓ ^ (2 - 2 * s) = ℓ ^ (1 - 2 * s) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hℓ]
    congr 1
    ring
  have hp2 : ℓ * ℓ ^ (-(2 * s)) = ℓ ^ (1 - 2 * s) := by
    nth_rw 1 [← Real.rpow_one ℓ]
    rw [← Real.rpow_add hℓ]
    congr 1
  rw [← Ioc_union_Ioi_eq_Ioi hℓ.le]
  refine (lintegral_union_le _ _ _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  calc _ = a * (ℓ⁻¹ * ℓ ^ (2 - 2 * s)) / (2 - 2 * s) + a * (ℓ * ℓ ^ (-(2 * s))) / (2 * s) := by
        ring
    _ = _ := by
        rw [hp1, hp2]
        ring

/-- The norm of `H^s` of a field that is concentrated at scale `ℓ`. -/
theorem change_sobolev {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 2) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℝ) (f : VF M), 0 < ℓ → IsSmooth f →
      l2Sq f ≤ ENNReal.ofReal (a * ℓ) → l2Sq f + gradSq f ≤ ENNReal.ofReal (a * ℓ⁻¹) →
      sobolevNorm s f ≤ ENNReal.ofReal (C * ℓ ^ (1 / 2 - s)) := by
  have hroot : ∀ {b ℓ : ℝ}, 0 < b → 0 < ℓ → ENNReal.ofReal (b * ℓ ^ (1 - 2 * s)) ^ (1 / 2 : ℝ)
      = ENNReal.ofReal (b ^ (1 / 2 : ℝ) * ℓ ^ (1 / 2 - s)) := by
    intro b ℓ hb hℓ
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow hb.le (by positivity), ← Real.rpow_mul hℓ.le]
    congr 3
    ring
  rcases hs.eq_or_lt with rfl | hs0
  · refine ⟨a ^ (1 / 2 : ℝ), by positivity, fun ℓ f hℓ _ h0 _ => ?_⟩
    rw [← hroot ha hℓ, sobolevNorm, ite_eq_left rfl]
    refine ENNReal.rpow_le_rpow (h0.trans (le_of_eq ?_)) (by norm_num)
    norm_num
  · have hs2 : 0 < 2 - 2 * s := by linarith
    set b := a * (1 / (2 - 2 * s) + 1 / (2 * s)) with hb
    have hb0 : 0 < b := by positivity
    refine ⟨b ^ (1 / 2 : ℝ), by positivity, fun ℓ f hℓ hf h0 h1 => ?_⟩
    rw [← hroot hb0 hℓ, sobolevNorm, ite_eq_right hs0.ne']
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have h2 : ENNReal.ofReal (2 * Real.sin (Real.pi * s) / Real.pi) ≤ 1 := by
      rw [ENNReal.ofReal_le_one, div_le_one Real.pi_pos]
      have := Real.sin_le_one (Real.pi * s)
      have := Real.pi_gt_three
      linarith
    calc _ ≤ 1 * ENNReal.ofReal (b * ℓ ^ (1 - 2 * s)) :=
          mul_le_mul' h2 (change_interp hs0 hs' hℓ ha.le hf h0 h1)
      _ = _ := one_mul _

end ClosedNS
