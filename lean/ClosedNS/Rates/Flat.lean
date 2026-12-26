-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Bounds
public import ClosedNS.Flat.Flow
public import ClosedNS.Flat.Growth
public import ClosedNS.Flat.Glue.Fields
public import ClosedNS.Rates.Norms

/-!
# Rates of the cutoff profile in three-space

Bounds of the cutoff of a profile that depend on the time through a power of `1 - t`: the
square integral from above, the square integral of the gradient and the integral of the sixth
power near the center from below.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

theorem rates_sqrt_inv {s : ℝ} (hs : s < 1) : (√(1 - s))⁻¹ = (1 - s) ^ (-(1 / 2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]

/-- The square integral of the cutoff, with a constant that depends on the radius. -/
theorem rates_flat_sq : ∃ I : ℝ, 0 < I ∧ ∀ (P : Flat.Profile) (Cc R : ℝ) (a : ℝ → E → E)
    (ϖ : ℝ → E → ℝ), 1 ≤ R → Flat.IsGoodCutoff P Cc R a ϖ → ∀ s ∈ Ico (0 : ℝ) 1,
      ∫⁻ y in ball (0 : E) R, ‖a s y‖ₑ ^ 2
        ≤ ENNReal.ofReal (I * (Cc * (1 + R)) ^ 2 * (1 - s) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨I, hI, h⟩ := defect_int_four
  refine ⟨I, hI, fun P Cc R a ϖ hR ha s hs => ?_⟩
  have hs0 : 0 < √(1 - s) := Real.sqrt_pos.2 (by linarith [hs.2])
  obtain ⟨h1, h2⟩ := h _ hs0
  have h3 : ∀ y ∈ ball (0 : E) R, ‖a s y‖ₑ ^ 2
      ≤ ENNReal.ofReal ((Cc * (1 + R)) ^ 2 * (√(1 - s) + ‖y‖)⁻¹ ^ 4) := by
    intro y hy
    have hd := defect_dist_pos hs.2 y
    have hle := defect_dist_le hs.1 hy
    set d := √(1 - s) + ‖y‖
    rw [rates_enorm_sq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : 1 ≤ (1 + R) * d⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hd]
      linarith
    calc ‖a s y‖ ^ 2 ≤ (Cc * d⁻¹) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (ha.bound_zero s hs y) 2
      _ = (Cc * d⁻¹) ^ 2 * 1 ^ 2 := by ring
      _ ≤ (Cc * d⁻¹) ^ 2 * ((1 + R) * d⁻¹) ^ 2 := by gcongr
      _ = _ := by ring
  calc _ ≤ ∫⁻ y in ball (0 : E) R, ENNReal.ofReal ((Cc * (1 + R)) ^ 2 * (√(1 - s) + ‖y‖)⁻¹ ^ 4) :=
        setLIntegral_mono' measurableSet_ball h3
    _ ≤ ∫⁻ y : E, ENNReal.ofReal ((Cc * (1 + R)) ^ 2 * (√(1 - s) + ‖y‖)⁻¹ ^ 4) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y : E, (Cc * (1 + R)) ^ 2 * (√(1 - s) + ‖y‖)⁻¹ ^ 4) :=
        (ofReal_integral_eq_lintegral_ofReal (h1.const_mul _)
          (ae_of_all _ fun y => by positivity)).symm
    _ ≤ _ := by
        rw [integral_const_mul, ← rates_sqrt_inv hs.2]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ (Cc * (1 + R)) ^ 2 * (I * (√(1 - s))⁻¹) := by gcongr
          _ = _ := by ring

/-- The gradient of the cutoff has the full rate, up to the error of the cutoff. -/
theorem rates_flat_grad (hAB1 : Flat.AlpogeBuckmaster_4_1_and_4_2) (P : Flat.Profile) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Cc R : ℝ) (a : ℝ → E → E), 1 ≤ R → Flat.IsCutoff P Cc R a →
      ∀ s ∈ Ico (0 : ℝ) 1, ENNReal.ofReal (c * (1 - s) ^ (-(1 / 2) : ℝ))
        ≤ 2 * (∫⁻ y in ball (0 : E) R, ‖Flat.grad (a s) y‖ₑ ^ 2)
          + 2 * ENNReal.ofReal (Cc * R⁻¹) := by
  obtain ⟨vel, hvel⟩ := Flat.exists_velocityMap
  obtain ⟨𝒰, hU, -, c, C, hc, hb⟩ := hAB1 P vel hvel
  refine ⟨c ^ 2, by positivity, fun Cc R a hR ha s hs => ?_⟩
  have h1s : 0 < 1 - s := by linarith [hs.2]
  have hrate : ((1 - s) ^ (-(1 / 4) : ℝ)) ^ 2 = (1 - s) ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1s.le]
    norm_num
  have h1 : ∫⁻ y, ‖Flat.grad (P.U s) y‖ₑ ^ 2 = ENNReal.ofReal (‖𝒰 s‖ ^ 2) := by
    have h2 := Flat.glue_gradNorm_eq (hU.gradient_eq s hs)
    have h3 := congrArg (fun t : ℝ≥0∞ => t ^ (2 : ℕ)) h2
    simp only [Flat.gradNorm] at h3
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.ofReal_pow (norm_nonneg _)] at h3
    norm_num at h3
    rw [h3, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  have htest := ha.test s hs.2
  have hcont := Flat.glue_grad_continuous htest.smooth
  have h4 : ∫⁻ y, ‖Flat.grad (a s) y‖ₑ ^ 2 = ∫⁻ y in ball (0 : E) R, ‖Flat.grad (a s) y‖ₑ ^ 2 := by
    refine (setLIntegral_eq_of_support_subset fun y hy => ?_).symm
    by_contra hy'
    refine hy ?_
    simp [Flat.glue_grad_eq_zero fun hz => hy' (htest.support hz)]
  calc ENNReal.ofReal (c ^ 2 * (1 - s) ^ (-(1 / 2) : ℝ))
      ≤ ENNReal.ofReal (‖𝒰 s‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← hrate, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hb s hs).1 2
    _ = ∫⁻ y, ‖Flat.grad (P.U s) y‖ₑ ^ 2 := h1.symm
    _ ≤ ∫⁻ y, (2 * ‖Flat.grad (a s) y‖ₑ ^ 2
          + 2 * ‖Flat.grad (a s) y - Flat.grad (P.U s) y‖ₑ ^ 2) := by
        refine lintegral_mono fun y => ?_
        have h5 := rates_enorm_add_sq (Flat.grad (a s) y)
          (-(Flat.grad (a s) y - Flat.grad (P.U s) y))
        rw [eNorm_neg] at h5
        refine le_trans (le_of_eq ?_) h5
        congr 2
        abel
    _ = 2 * (∫⁻ y in ball (0 : E) R, ‖Flat.grad (a s) y‖ₑ ^ 2)
          + 2 * ∫⁻ y, ‖Flat.grad (a s) y - Flat.grad (P.U s) y‖ₑ ^ 2 := by
        have hm : Measurable fun y => ‖Flat.grad (a s) y‖ₑ ^ 2 :=
          hcont.eNorm.measurable.pow_const 2
        rw [lintegral_add_left (hm.const_mul 2), lintegral_const_mul _ hm, h4,
          lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ _ := by
        gcongr
        exact ha.close s hs.2

/-- The sixth power integral of the cutoff over a small ball about the center. -/
theorem rates_flat_six (hAB1 : Flat.AlpogeBuckmaster_4_1_and_4_2) (P : Flat.Profile) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ (Cc R : ℝ) (a : ℝ → E → E), 2 * b ≤ R →
      Flat.IsCutoff P Cc R a → ∀ s ∈ Ico (0 : ℝ) 1,
        ENNReal.ofReal (c * (1 - s) ^ (-(3 / 2) : ℝ))
          ≤ ∫⁻ y in ball (0 : E) (b * √(1 - s)), ‖a s y‖ₑ ^ 6 := by
  obtain ⟨vel, hvel⟩ := Flat.exists_velocityMap
  obtain ⟨b, c, hb, hc, h⟩ := Flat.profile_concentration hAB1 hvel P
  refine ⟨b, c ^ 6, hb, by positivity, fun Cc R a hR ha s hs => ?_⟩
  have h1s : 0 < 1 - s := by linarith [hs.2]
  have hrate : ((1 - s) ^ (-(1 / 4) : ℝ)) ^ 6 = (1 - s) ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1s.le]
    norm_num
  have h1 := pow_le_pow_left (h s hs) 6
  have h2 : ∀ t : ℝ≥0∞, (t ^ (1 / 6 : ℝ)) ^ 6 = t := fun t => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h2, ← ENNReal.ofReal_pow (by positivity), mul_pow, hrate] at h1
  refine h1.trans (le_of_eq (setLIntegral_congr_fun measurableSet_ball fun y hy => ?_))
  have h3 : √(1 - s) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hs.1])
  have h4 : y ∈ closedBall (0 : E) (R / 2) := by
    rw [mem_closedBall_zero_iff]
    have h5 := mem_ball_zero_iff.1 hy
    nlinarith
  simp only [ha.eq_U s hs.2 y h4]

end ClosedNS
