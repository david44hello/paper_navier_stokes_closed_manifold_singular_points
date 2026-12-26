-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Rates.Push

/-!
# The size of a sum of fields that are moved from charts

The sum and its gradient are bounded at every point, and they are zero outside the images of a
ball, whose volume is of order `ℓ³`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

theorem change_scale_half {ℓ : ℝ} (hℓ : 0 < ℓ) : (ℓ ^ (-(1 / 2) : ℝ)) ^ 2 = ℓ⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ.le, ← Real.rpow_neg_one]
  norm_num

theorem change_nablaSq_smul (c : ℝ) {u : VF M} (hu : IsSmooth u) (x : M) :
    nablaSq (c • u) x = ENNReal.ofReal (c ^ 2) * nablaSq u x := by
  rw [chartCalc_nablaSq_eq, chartCalc_nablaSq_eq, ← ENNReal.ofReal_mul (sq_nonneg c),
    Finset.mul_sum, model_nabla_smul c hu]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The gradient of a sum of `N` fields. -/
theorem change_nablaSq_sum {N : ℕ} {u : Fin N → VF M} (hu : ∀ j, IsSmooth (u j)) (x : M) :
    nablaSq (∑ j, u j) x ≤ N * ∑ j, nablaSq (u j) x := by
  have h1 : (∑ j, u j) = fun y => ∑ j, u j y := funext fun y => Finset.sum_apply _ _ _
  simp only [chartCalc_nablaSq_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), Finset.sum_comm,
    Finset.mul_sum, h1, chartCalc_nabla_sum _ fun j _ => volume_diffAt_of_smooth (hu j) x]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => ?_)
  rw [_root_.sum_apply]
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j => ‖nabla (u j) x (frame x i)‖)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h2

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- Twice the volume of the ball of radius `R` in three-space. The density of a chart is at
most two, so this number times `ℓ³` bounds the volume of the image of the ball. -/
def change_ballVol (R : ℝ) : ℝ := 2 * (volume (ball (0 : E) R)).toReal

theorem change_ballVol_nonneg (R : ℝ) : 0 ≤ change_ballVol R := by
  unfold change_ballVol
  positivity

variable {ℓ ρ A R : ℝ}

/-- The volume of the image of a ball. -/
theorem change_vol {p : M} {Φ : E → M} {G : E → E →L[ℝ] E} (h : IsScaledChart p ℓ ρ A Φ G)
    (hR : R ≤ ρ) : vol M (Φ '' ball 0 R) ≤ ENNReal.ofReal (change_ballVol R * ℓ ^ 3) := by
  have hs : ball (0 : E) R ⊆ ball 0 ρ := ball_subset_ball hR
  have h1 := chart_lintegral h measurableSet_ball hs (f := fun _ => 1) measurable_const
  rw [setLIntegral_const, one_mul] at h1
  have h2 : ∫⁻ y in ball (0 : E) R, 1 * ENNReal.ofReal (dens G y)
      ≤ ENNReal.ofReal 2 * volume (ball (0 : E) R) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
    rw [one_mul]
    exact ENNReal.ofReal_le_ofReal ((chart_dens h).2 y (hs hy)).2
  rw [h1, change_ballVol, mul_comm _ (ℓ ^ 3), ENNReal.ofReal_mul (pow_pos h.scale_pos 3).le,
    ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  gcongr

variable {N : ℕ} {p : Fin N → M} {Φ : Fin N → E → M} {G : Fin N → E → E →L[ℝ] E}

/-- The integral of a bounded function that is zero outside the images of a ball. -/
theorem change_lintegral_le (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hR : R ≤ ρ)
    {F : M → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (hF : ∀ x, F x ≤ ENNReal.ofReal c)
    (h0 : ∀ x, (∀ j, x ∉ Φ j '' ball 0 R) → F x = 0) :
    ∫⁻ x, F x ∂(vol M) ≤ ENNReal.ofReal (c * (N * change_ballVol R * ℓ ^ 3)) := by
  have h1 : ∀ x, F x ≤ (⋃ j, Φ j '' ball 0 R).indicator (fun _ => ENNReal.ofReal c) x := by
    intro x
    by_cases hx : x ∈ ⋃ j, Φ j '' ball 0 R
    · rw [indicator_of_mem hx]
      exact hF x
    · rw [h0 x fun j hj => hx (mem_iUnion.2 ⟨j, hj⟩)]
      exact zero_le
  refine (lintegral_mono h1).trans ((lintegral_indicator_const_le _ _).trans ?_)
  rw [ENNReal.ofReal_mul hc]
  gcongr
  refine (measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun j _ => change_vol (h j) hR).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

/-- The sum of the fields that are moved from the charts. -/
def change_total (ℓ ρ : ℝ) (Φ : Fin N → E → M) (G : Fin N → E → E →L[ℝ] E)
    (V : Fin N → E → E) : VF M :=
  ∑ j, ℓ ^ (-(1 / 2) : ℝ) • push ℓ ρ (Φ j) (G j) (V j)

variable {V : Fin N → E → E} {B : ℝ}

theorem change_total_smooth (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hR : R ≤ ρ)
    (hV : ∀ j, Flat.IsTestField (ball 0 R) (V j)) : IsSmooth (change_total ℓ ρ Φ G V) :=
  (Submodule.sum_mem (Sol M) fun j _ =>
    Submodule.smul_mem _ _ (rates_push (h j) hR (hV j)).1).1

theorem change_total_zero (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hR : R ≤ ρ)
    (hV : ∀ j, Flat.IsTestField (ball 0 R) (V j)) {x : M} (hx : ∀ j, x ∉ Φ j '' ball 0 R) :
    change_total ℓ ρ Φ G V x = 0 := by
  rw [change_total, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Pi.smul_apply, (rates_push (h j) hR (hV j)).2.1 x (hx j), smul_zero]

/-- The size of the sum at a point. -/
theorem change_total_le (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hℓ : 0 < ℓ) (hR : R ≤ ρ)
    (hV : ∀ j, Flat.IsTestField (ball 0 R) (V j)) (hB : 0 < B) (hVB : ∀ j y, ‖V j y‖ ≤ B) (x : M) :
    ‖change_total ℓ ρ Φ G V x‖ ≤ N * (3 * B * ℓ⁻¹) := by
  have h1 : ∀ j, ‖(ℓ ^ (-(1 / 2) : ℝ) • push ℓ ρ (Φ j) (G j) (V j)) x‖ ≤ 3 * B * ℓ⁻¹ := by
    intro j
    obtain ⟨-, h2, h3, -⟩ := rates_push (h j) hR (hV j)
    by_cases hx : x ∈ Φ j '' ball 0 R
    · obtain ⟨y, hy, rfl⟩ := hx
      have hy' := ball_subset_ball hR hy
      have h4 := (rates_chart_norm (h j) (push ℓ ρ (Φ j) (G j) (V j)) hy').2
      rw [h3 y hy'] at h4
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, change_scale_half hℓ]
      calc _ ≤ ℓ⁻¹ * (5 * ℓ⁻¹ * B ^ 2) := by
            gcongr
            refine h4.trans ?_
            gcongr
            exact hVB j y
        _ ≤ (3 * B * ℓ⁻¹) ^ 2 := by
            have : 0 ≤ (B * ℓ⁻¹) ^ 2 := sq_nonneg _
            linarith
    · rw [Pi.smul_apply, h2 x hx, smul_zero, norm_zero]
      positivity
  rw [change_total, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The square integral of the sum. -/
theorem change_l2Sq_le (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hℓ : 0 < ℓ) (hR : R ≤ ρ)
    (hV : ∀ j, Flat.IsTestField (ball 0 R) (V j)) (hB : 0 < B) (hVB : ∀ j y, ‖V j y‖ ≤ B) :
    l2Sq (change_total ℓ ρ Φ G V)
      ≤ ENNReal.ofReal (9 * N ^ 3 * B ^ 2 * change_ballVol R * ℓ) := by
  refine (change_lintegral_le h hR (c := (N * (3 * B * ℓ⁻¹)) ^ 2) (sq_nonneg _) (fun x => ?_)
    fun x hx => ?_).trans (le_of_eq ?_)
  · rw [rates_enorm_sq]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (change_total_le h hℓ hR hV hB hVB x) 2)
  · rw [change_total_zero h hR hV hx]
    simp
  · congr 1
    field_simp
    ring

/-- The norm of `L^q` of the sum. -/
theorem change_lqNorm_le (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hℓ : 0 < ℓ)
    (hR : R ≤ ρ) (hV : ∀ j, Flat.IsTestField (ball 0 R) (V j)) (hB : 0 < B)
    (hVB : ∀ j y, ‖V j y‖ ≤ B) {q : ℝ} (hq : 1 ≤ q) :
    lqNorm q (change_total ℓ ρ Φ G V) ≤ ENNReal.ofReal
      (3 * N * B * (N * change_ballVol R) ^ (1 / q) * ℓ ^ (3 / q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hv := change_ballVol_nonneg R
  have h1 : ∫⁻ x, ‖change_total ℓ ρ Φ G V x‖ₑ ^ q ∂(vol M) ≤ ENNReal.ofReal
      ((N * (3 * B * ℓ⁻¹)) ^ q * (N * change_ballVol R * ℓ ^ 3)) := by
    refine change_lintegral_le h hR (by positivity) (fun x => ?_) fun x hx => ?_
    · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg _) (change_total_le h hℓ hR hV hB hVB x) hq0.le)
    · rw [change_total_zero h hR hV hx]
      simp [hq0]
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  have hK : (0 : ℝ) ≤ N * (3 * B * ℓ⁻¹) := by positivity
  rw [Real.mul_rpow (Real.rpow_nonneg hK q) (by positivity),
    Real.mul_rpow (x := N * change_ballVol R) (by positivity) (by positivity),
    ← Real.rpow_mul hK, mul_one_div_cancel hq0.ne', Real.rpow_one,
    Real.rpow_sub hℓ, Real.rpow_one, ← Real.rpow_natCast ℓ 3, ← Real.rpow_mul hℓ.le,
    mul_one_div]
  push_cast
  field_simp

/-- The square integral of the gradient of the sum. -/
theorem change_gradSq_le : ∃ C : ℝ, 0 < C ∧ ∀ (ℓ ρ A R B : ℝ) (N : ℕ) (p : Fin N → M)
    (Φ : Fin N → E → M) (G : Fin N → E → E →L[ℝ] E) (V : Fin N → E → E),
    (∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) → 0 < ℓ → R ≤ ρ → A * ℓ ≤ 1 → 0 < A → 0 < B →
    (∀ j, Flat.IsTestField (ball 0 R) (V j)) →
    (∀ j y, ‖V j y‖ ≤ B ∧ ‖Flat.grad (V j) y‖ ≤ B) →
    gradSq (change_total ℓ ρ Φ G V)
      ≤ ENNReal.ofReal (C * N ^ 3 * B ^ 2 * change_ballVol R * ℓ⁻¹) := by
  obtain ⟨C, hC, hn⟩ := chart_nablaSq (M := M)
  refine ⟨2 * C, by positivity, fun ℓ ρ A R B N p Φ G V h hℓ hR hA hA0 hB hV hVB => ?_⟩
  set k : ℝ := ℓ ^ (-(1 / 2) : ℝ) with hk
  have hk2 : k ^ 2 = ℓ⁻¹ := change_scale_half hℓ
  have hs : ∀ j, IsSmooth (push ℓ ρ (Φ j) (G j) (V j)) := fun j =>
    (rates_push (h j) hR (hV j)).1.1
  have hsk : ∀ j, IsSmooth (k • push ℓ ρ (Φ j) (G j) (V j)) := fun j =>
    (Submodule.smul_mem (Sol M) k (rates_push (h j) hR (hV j)).1).1
  have h1 : ∀ j x, nablaSq (push ℓ ρ (Φ j) (G j) (V j)) x
      ≤ ENNReal.ofReal (C * ℓ⁻¹ ^ 3 * (2 * B ^ 2)) := by
    intro j x
    obtain ⟨-, -, h3, h4⟩ := rates_push (h j) hR (hV j)
    by_cases hx : x ∈ Φ j '' ball 0 R
    · obtain ⟨y, hy, rfl⟩ := hx
      have hy' := ball_subset_ball hR hy
      refine (hn _ ℓ ρ A (Φ j) (G j) (h j) _ (hs j) y hy').1.trans ?_
      rw [h3 y hy', rates_grad_congr isOpen_ball h3 hy']
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : ‖Flat.grad (V j) y‖ ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hVB j y).2 2
      have h6 : ‖V j y‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hVB j y).1 2
      have h7 : (A * ℓ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hA
      have h8 : (A * ℓ) ^ 2 * ‖V j y‖ ^ 2 ≤ 1 * B ^ 2 := by gcongr
      gcongr
      linarith
    · rw [h4 x hx]
      exact zero_le
  have h2 : ∀ x, nablaSq (change_total ℓ ρ Φ G V) x
      ≤ N * ∑ j, ENNReal.ofReal ℓ⁻¹ * nablaSq (push ℓ ρ (Φ j) (G j) (V j)) x := by
    intro x
    refine (change_nablaSq_sum hsk x).trans (le_of_eq ?_)
    simp only [change_nablaSq_smul k (hs _), hk2]
  refine (change_lintegral_le h hR (c := N * (N * (ℓ⁻¹ * (C * ℓ⁻¹ ^ 3 * (2 * B ^ 2)))))
    (by positivity) (fun x => (h2 x).trans ?_) fun x hx => ?_).trans (le_of_eq ?_)
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul (inv_nonneg.2 hℓ.le)]
    gcongr
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_right (h1 j x) _).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · refine le_antisymm ((h2 x).trans (le_of_eq ?_)) zero_le
    simp only [(rates_push (h _) hR (hV _)).2.2.2 x (hx _), mul_zero, Finset.sum_const_zero]
  · congr 1
    field_simp

end ClosedNS
