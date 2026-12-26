-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.Path
public import ClosedNS.Pulse.Abstract
public import ClosedNS.Defect.Weak

/-!
# The metric error at time zero

The pairing of the localized field at time zero with `(W - 1) ph` is written as the pairing at
time one minus the integral of the time derivative. For small times the time derivative is a curl,
which moves to the test field. For later times it is bounded in the square integral norm. This
gives a bound that is balanced at each time `t`, without a bound of the projection in `L^{3/2}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- The integral of the kernel `σ^(-5/4)` away from zero. -/
theorem pulse_kernel_five {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    IntervalIntegrable (fun σ : ℝ => σ ^ (-(5 / 4) : ℝ)) volume t 1 ∧
      ∫ σ in t..1, σ ^ (-(5 / 4) : ℝ) ≤ 4 * t ^ (-(1 / 4) : ℝ) := by
  have h0 : (0 : ℝ) ∉ uIcc t 1 := by
    rw [uIcc_of_le ht1]
    exact fun h => absurd h.1 (not_le.2 ht)
  refine ⟨intervalIntegral.intervalIntegrable_rpow (Or.inr h0), ?_⟩
  rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
  norm_num
  linarith

variable {ℓ ρ κ R B : ℝ} {W : E → E →L[ℝ] E} {m : E → ℝ} {ph : E → E}

/-- The pairing with the metric error at time zero. -/
theorem pulse_zero_pair (hs : pulse_Size ℓ ρ κ R B W m) (hph : ContDiffOn ℝ ∞ ph (ball 0 ρ))
    {CA C CR N : ℝ} {f : E → E} {A : ℝ → E → E} (hA : Flat.IsHeatPotential CA f A) (hC : 0 ≤ C)
    (hCR : 0 ≤ CR) (hN : 0 ≤ N) (hf : Flat.pulse_IsFlat C CR R f A N) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    |∫ y in ball (0 : E) ρ, ⟪(W y - 1) (Flat.pulse_V (A 0) 0 R y), ph y⟫_ℝ|
      ≤ κ * (3 * R) * N * (5 * CR + 48 * ‖Flat.pulse_curlL‖ * C)
        * (t ^ (-(1 / 4) : ℝ) * pulse_n (3 * R) ph
          + t ^ (1 / 4 : ℝ) * (pulse_n (3 * R) ph + pulse_n (3 * R) (Flat.grad ph))) := by
  have hR := hs.hR0
  have hκR : 0 ≤ κ * (3 * R) := mul_nonneg hs.hκ (by linarith)
  have hL := norm_nonneg Flat.pulse_curlL
  have hphc := hph.continuousOn.mono hs.closed
  have hgc := (pulse_grad_smoothOn hph).continuousOn.mono hs.closed
  set g : E → E := fun y => (W y - 1) (ph y) with hg
  have hgs : ContDiffOn ℝ ∞ g (ball 0 ρ) := (hs.hW.smooth_W.sub contDiffOn_const).clm_apply hph
  have hgcc := hgs.continuousOn.mono hs.closed
  have hcg : ContDiffOn ℝ ∞ (Flat.curl g) (ball 0 ρ) :=
    Flat.pulse_curlL.contDiff.comp_contDiffOn (hgs.fderiv_of_isOpen isOpen_ball (by simp))
  set a := pulse_n (3 * R) ph with ha
  set b := pulse_n (3 * R) ph + pulse_n (3 * R) (Flat.grad ph) with hb
  have ha0 : 0 ≤ a := pulse_n_nonneg _
  have hb0 : 0 ≤ b := add_nonneg (pulse_n_nonneg _) (pulse_n_nonneg _)
  have n1 : pulse_n (3 * R) g ≤ κ * (3 * R) * a :=
    pulse_n_mono hgcc hphc hκR fun y hy =>
      (pulse_W_point hs.hW hs.hκ (hs.mem hy) (hs.le hy) hs.hB (ph y)).1
  have n2 : pulse_n (3 * R) (Flat.curl g) ≤ 12 * ‖Flat.pulse_curlL‖ * (κ * (3 * R)) * b :=
    pulse_n_le₂ (hcg.continuousOn.mono hs.closed) hphc hgc (by positivity) fun y hy =>
      (pulse_metric_point hs.hW hs.hκ (hs.mem hy) (hs.le hy) hs.hD hs.hB hph).2.2
  have hsymm : ∫ y in ball (0 : E) ρ, ⟪(W y - 1) (Flat.pulse_V (A 0) 0 R y), ph y⟫_ℝ
      = ∫ y in ball (0 : E) ρ, ⟪Flat.pulse_V (A 0) 0 R y, g y⟫_ℝ := by
    refine setIntegral_congr_fun (s := ball (0 : E) ρ) measurableSet_ball fun y hy => ?_
    simp only [hg, _root_.sub_apply, inner_sub_left, inner_sub_right, hs.hW.symm y hy]
    rfl
  obtain ⟨hcont, hder⟩ := pulse_time_pair hA hR hs.h3 hgcc
  set P : ℝ → ℝ := fun σ => ∫ y in ball (0 : E) ρ, ⟪Flat.pulse_Vt A 0 R σ y, g y⟫_ℝ with hP
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have k1 := hder 0 h0 t ht' ht.1.le
  have k2 := hder t ht' 1 h1 ht.2
  have hin : ∀ s, 0 ≤ s → pulse_In R (Flat.pulse_V (A s) 0 R) := fun s hs' =>
    pulse_in_V (hA.smooth s hs') hR
  -- the field at time one
  have b1 : |∫ y in ball (0 : E) ρ, ⟪Flat.pulse_V (A 1) 0 R y, g y⟫_ℝ|
      ≤ κ * (3 * R) * N * CR * a := by
    have e1 := pulse_n_pair hs.h3 (hin 1 zero_le_one).test.smooth.continuous.continuousOn hgcc
      fun y hy => (hin 1 zero_le_one).off hR hy
    have e2 := hf.b_zero 1 ⟨one_pos, le_rfl⟩
    rw [Real.one_rpow, mul_one] at e2
    calc _ ≤ (CR * N) * (κ * (3 * R) * a) :=
          e1.trans (mul_le_mul e2 n1 (pulse_n_nonneg _) (by positivity))
      _ = _ := by ring
  have hVt : ∀ s, pulse_In R (Flat.pulse_Vt A 0 R s) := fun s =>
    pulse_in_V (Flat.pulse_contDiff_lap (Flat.pulse_B_smooth hA s)) hR
  -- later times
  have b2 : |∫ σ in t..1, P σ| ≤ κ * (3 * R) * N * CR * a * (4 * t ^ (-(1 / 4) : ℝ)) := by
    obtain ⟨i1, i2⟩ := pulse_kernel_five ht.1 ht.2
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.2 (g := fun σ =>
      κ * (3 * R) * N * CR * a * σ ^ (-(5 / 4) : ℝ)) ?_ (i1.const_mul _)).trans ?_
    · refine Eventually.of_forall fun σ hσ => ?_
      have hσ' : σ ∈ Ioc (0 : ℝ) 1 := ⟨ht.1.trans hσ.1, hσ.2⟩
      have e1 := pulse_n_pair hs.h3 (hVt σ).test.smooth.continuous.continuousOn hgcc
        fun y hy => (hVt σ).off hR hy
      have p0 : 0 ≤ σ ^ (-(5 / 4) : ℝ) := Real.rpow_nonneg hσ'.1.le _
      calc _ ≤ (CR * σ ^ (-(5 / 4) : ℝ) * N) * (κ * (3 * R) * a) :=
            e1.trans (mul_le_mul (hf.b_time σ hσ') n1 (pulse_n_nonneg _) (by positivity))
        _ = _ := by ring
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left i2 (by positivity)
  -- small times
  have b3 : |∫ σ in (0 : ℝ)..t, P σ|
      ≤ C * N * (12 * ‖Flat.pulse_curlL‖ * (κ * (3 * R)) * b) * (4 * t ^ (1 / 4 : ℝ)) := by
    obtain ⟨i1, i2⟩ := pulse_kernel_quarter t
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1.le (g := fun σ =>
      C * N * (12 * ‖Flat.pulse_curlL‖ * (κ * (3 * R)) * b) * σ ^ (-(3 / 4) : ℝ)) ?_
        (i1.const_mul _)).trans (le_of_eq ?_)
    · refine Eventually.of_forall fun σ hσ => ?_
      have hσ' : σ ∈ Ioc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans ht.2⟩
      have hls := Flat.pulse_contDiff_lap (hA.smooth σ hσ'.1.le)
      have hus := Flat.pulse_contDiff_smul (Flat.pulse_chi_smooth 0 R) hls
      have hsup := Flat.pulse_trunc_support (Flat.lap (A σ)) (y := (0 : E)) hR
      have e0 : P σ = ∫ y in ball (0 : E) ρ,
          ⟪Flat.pulse_chi 0 R y • Flat.lap (A σ) y, Flat.curl g y⟫_ℝ := by
        rw [hP]
        simp only [Flat.pulse_Vt, Flat.pulse_B_eq A hσ'.1.le]
        exact (defect_curl_ball hus ((isCompact_closedBall _ _).of_isClosed_subset
          (isClosed_tsupport _) hsup) (hsup.trans (closedBall_subset_ball (by linarith [hs.hρ])))
          hgs).symm
      have e1 := pulse_n_pair hs.h3 hus.continuous.continuousOn (hcg.continuousOn.mono hs.closed)
        fun y hy => image_eq_zero_of_notMem_tsupport
          (f := fun x => Flat.pulse_chi 0 R x • Flat.lap (A σ) x) fun h' =>
          hy (closedBall_subset_ball (by linarith) (hsup h'))
      have e2 : pulse_n (3 * R) (fun y => Flat.pulse_chi 0 R y • Flat.lap (A σ) y)
          ≤ 1 * pulse_n (3 * R) (Flat.lap (A σ)) :=
        pulse_n_mono hus.continuous.continuousOn hls.continuous.continuousOn zero_le_one
          fun y _ => by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (Flat.pulse_chi_le 0 R y) (norm_nonneg _)
      rw [one_mul] at e2
      have p0 : 0 ≤ σ ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hσ'.1.le _
      rw [e0, Real.norm_eq_abs]
      calc _ ≤ (C * σ ^ (-(3 / 4) : ℝ) * N) * (12 * ‖Flat.pulse_curlL‖ * (κ * (3 * R)) * b) :=
            e1.trans (mul_le_mul (e2.trans (hf.b_lap σ hσ')) n2 (pulse_n_nonneg _) (by positivity))
        _ = _ := by ring
    · rw [intervalIntegral.integral_const_mul, i2]
  have q1 : 1 ≤ t ^ (-(1 / 4) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)
  have q2 : 0 ≤ t ^ (1 / 4 : ℝ) := Real.rpow_nonneg ht.1.le _
  have hsum : ∫ y in ball (0 : E) ρ, ⟪Flat.pulse_V (A 0) 0 R y, g y⟫_ℝ
      = (∫ y in ball (0 : E) ρ, ⟪Flat.pulse_V (A 1) 0 R y, g y⟫_ℝ)
        - (∫ σ in t..1, P σ) - ∫ σ in (0 : ℝ)..t, P σ := by linarith
  rw [hsymm, hsum]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add b1 b2)) b3).trans ?_)
  set X := κ * (3 * R) * N with hX
  have hX0 : 0 ≤ X := by positivity
  set T := t ^ (-(1 / 4) : ℝ)
  set T' := t ^ (1 / 4 : ℝ)
  have r1 : X * CR * a ≤ X * CR * a * T := le_mul_of_one_le_right (by positivity) q1
  have r2 : 0 ≤ X * (48 * ‖Flat.pulse_curlL‖ * C) * (T * a) := by positivity
  have r3 : 0 ≤ X * (5 * CR) * (T' * b) := by positivity
  calc _ ≤ X * CR * a * T + X * CR * a * (4 * T)
        + C * N * (12 * ‖Flat.pulse_curlL‖ * (κ * (3 * R)) * b) * (4 * T') := by linarith
    _ = X * (5 * CR) * (T * a) + X * (48 * ‖Flat.pulse_curlL‖ * C) * (T' * b) := by rw [hX]; ring
    _ ≤ _ := by linarith

end ClosedNS
