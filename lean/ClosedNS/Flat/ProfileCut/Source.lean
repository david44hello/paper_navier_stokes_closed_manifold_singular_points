-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.ProfileCut.Ball
public import ClosedNS.Flat.ProfileCut.Equation

/-!
# Averages of the transport term and of the Laplacian

For a solution with the critical bounds the averages over the ball of radius `r` of
`(U · ∇) U`, of `ΔU` and of `U` are at most multiples of `r⁻³`, `r⁻³` and `r⁻¹`, for all centres
and all times before one. Near a point at distance `d` from the singularity there is a better
bound for small `r`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

/-- The constant for averages of the inverse square of the distance. -/
def profileCut_J : ℝ := Classical.choose profileCut_exists_J

theorem profileCut_J_pos : 0 < profileCut_J := (Classical.choose_spec profileCut_exists_J).1

theorem profileCut_J_le {s ρ : ℝ} (x : E) (hs : 0 < s) (hρ : 0 < ρ) :
    ∫ z in profileCut_ball, (s + ‖x + ρ • z‖)⁻¹ ^ 2 ≤ profileCut_J * ρ⁻¹ ^ 2 :=
  (Classical.choose_spec profileCut_exists_J).2 s ρ x hs hρ

/-- The constant for averages of the inverse distance. -/
def profileCut_J₁ : ℝ := Classical.choose profileCut_exists_J₁

theorem profileCut_J₁_pos : 0 < profileCut_J₁ := (Classical.choose_spec profileCut_exists_J₁).1

theorem profileCut_J₁_le {s ρ : ℝ} (x : E) (hs : 0 < s) (hρ : 0 < ρ) :
    ∫ z in profileCut_ball, (s + ‖x + ρ • z‖)⁻¹ ≤ profileCut_J₁ * ρ⁻¹ :=
  (Classical.choose_spec profileCut_exists_J₁).2 s ρ x hs hρ

section Bounds

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : E → ℝ} {κ N s ρ : ℝ}
  {g : E → F}

theorem profileCut_avg_le_sq (hκ : ∀ z, |χ z| ≤ κ) (hg : Continuous g) (hs : 0 < s) (hρ : 0 < ρ)
    (hN : 0 ≤ N) (hb : ∀ y, ‖g y‖ ≤ N * (s + ‖y‖)⁻¹ ^ 2) (x : E) :
    ‖profileCut_avg χ ρ g x‖ ≤ κ * N * profileCut_J * ρ⁻¹ ^ 2 := by
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 0)
  have hc : Continuous fun z : E => (s + ‖x + ρ • z‖)⁻¹ ^ 2 :=
    (Continuous.inv₀ (by fun_prop) fun z => by positivity).pow 2
  have hi : ∀ {f : E → ℝ}, Continuous f → IntegrableOn f profileCut_ball := fun hf =>
    hf.continuousOn.integrableOn_compact profileCut_isCompact_ball
  refine (profileCut_avg_norm_le hκ hg x).trans ?_
  calc κ * ∫ z in profileCut_ball, ‖g (x + ρ • z)‖
      ≤ κ * ∫ z in profileCut_ball, N * (s + ‖x + ρ • z‖)⁻¹ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hκ0
        exact integral_mono (hi (by fun_prop)) (hi (hc.const_mul N)) fun z => hb _
    _ ≤ κ * (N * (profileCut_J * ρ⁻¹ ^ 2)) := by
        rw [integral_const_mul]
        gcongr
        exact profileCut_J_le x hs hρ
    _ = _ := by ring

theorem profileCut_avg_le_one (hκ : ∀ z, |χ z| ≤ κ) (hg : Continuous g) (hs : 0 < s) (hρ : 0 < ρ)
    (hN : 0 ≤ N) (hb : ∀ y, ‖g y‖ ≤ N * (s + ‖y‖)⁻¹) (x : E) :
    ‖profileCut_avg χ ρ g x‖ ≤ κ * N * profileCut_J₁ * ρ⁻¹ := by
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 0)
  have hc : Continuous fun z : E => (s + ‖x + ρ • z‖)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun z => by positivity
  have hi : ∀ {f : E → ℝ}, Continuous f → IntegrableOn f profileCut_ball := fun hf =>
    hf.continuousOn.integrableOn_compact profileCut_isCompact_ball
  refine (profileCut_avg_norm_le hκ hg x).trans ?_
  calc κ * ∫ z in profileCut_ball, ‖g (x + ρ • z)‖
      ≤ κ * ∫ z in profileCut_ball, N * (s + ‖x + ρ • z‖)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ hκ0
        exact integral_mono (hi (by fun_prop)) (hi (hc.const_mul N)) fun z => hb _
    _ ≤ κ * (N * (profileCut_J₁ * ρ⁻¹)) := by
        rw [integral_const_mul]
        gcongr
        exact profileCut_J₁_le x hs hρ
    _ = _ := by ring

/-- The volume of the unit ball. -/
def profileCut_vol : ℝ := volume.real profileCut_ball

theorem profileCut_vol_nonneg : 0 ≤ profileCut_vol := measureReal_nonneg

theorem profileCut_avg_le_const (hκ : ∀ z, |χ z| ≤ κ) (hg : Continuous g) {x : E}
    (hb : ∀ z ∈ profileCut_ball, ‖g (x + ρ • z)‖ ≤ N) :
    ‖profileCut_avg χ ρ g x‖ ≤ κ * N * profileCut_vol := by
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 0)
  have hi : ∀ {f : E → ℝ}, Continuous f → IntegrableOn f profileCut_ball := fun hf =>
    hf.continuousOn.integrableOn_compact profileCut_isCompact_ball
  refine (profileCut_avg_norm_le hκ hg x).trans ?_
  calc κ * ∫ z in profileCut_ball, ‖g (x + ρ • z)‖
      ≤ κ * ∫ z in profileCut_ball, N := by
        refine mul_le_mul_of_nonneg_left ?_ hκ0
        exact setIntegral_mono_on (hi (by fun_prop)) (hi continuous_const)
          measurableSet_closedBall hb
    _ = _ := by simp [profileCut_vol]; ring

end Bounds

section Crit

variable {K : ℝ} {U : ℝ → E → E} {p : ℝ → E → ℝ} {χ : E → ℝ}

theorem profileCut_Crit.b0 (h : profileCut_Crit K U p) {t : ℝ} (ht : t < 1) (x : E) :
    ‖U t x‖ ≤ K * (√(1 - t) + ‖x‖)⁻¹ := by
  simpa using h.bound t ht x 0 (by norm_num)

theorem profileCut_Crit.b1 (h : profileCut_Crit K U p) {t : ℝ} (ht : t < 1) (x : E) :
    ‖fderiv ℝ (U t) x‖ ≤ K * (√(1 - t) + ‖x‖)⁻¹ ^ 2 := by
  simpa only [norm_iteratedFDeriv_one] using h.bound t ht x 1 (by norm_num)

theorem profileCut_Crit.b2 (h : profileCut_Crit K U p) {t : ℝ} (ht : t < 1) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (U t)) x‖ ≤ K * (√(1 - t) + ‖x‖)⁻¹ ^ 3 := by
  simpa only [profileCut_norm_two] using h.bound t ht x 2 le_rfl

theorem profileCut_Crit.slice (h : profileCut_Crit K U p) {t : ℝ} (ht : t < 1) :
    ContDiff ℝ ∞ (U t) := profileCut_slice h.smooth ht

theorem profileCut_Crit.slice_p (h : profileCut_Crit K U p) {t : ℝ} (ht : t < 1) :
    ContDiff ℝ ∞ (p t) := profileCut_slice h.smooth_p ht

/-- A coordinate of a derivative is bounded by the operator norm. -/
theorem profileCut_coord_le (L : E →L[ℝ] E) (i j : Fin 3) : |L (ee i) j| ≤ ‖L‖ := by
  refine (PiLp.norm_apply_le (L (ee i)) j).trans ?_
  simpa [cutoff_norm_ee] using L.le_opNorm (ee i)

/-- The transport term of a solenoidal field is a divergence. -/
theorem profileCut_adv_eq {u : E → E} (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divg u x = 0) (i : Fin 3)
    (y : E) : adv u u y i = ∑ j, fderiv ℝ (fun w => u w j * u w i) y (ee j) := by
  have hd : DifferentiableAt ℝ u y := hu.differentiable (by simp) y
  have hc : ∀ j : Fin 3, DifferentiableAt ℝ (fun w => u w j) y := fun j =>
    (profileCut_contDiff_coord hu j).differentiable (by simp) y
  have h1 : ∀ j, fderiv ℝ (fun w => u w j * u w i) y (ee j)
      = u y j * fderiv ℝ u y (ee j) i + u y i * fderiv ℝ u y (ee j) j := fun j => by
    rw [fderiv_fun_mul (hc j) (hc i)]
    show u y j * fderiv ℝ (fun w => u w i) y (ee j)
      + u y i * fderiv ℝ (fun w => u w j) y (ee j) = _
    rw [profileCut_fderiv_coord hd, profileCut_fderiv_coord hd]
  have h2 := hdiv y
  simp only [divg, Fin.sum_univ_three] at h2
  rw [Finset.sum_congr rfl fun j _ => h1 j, Fin.sum_univ_three, adv, cutoff_map_apply]
  linear_combination (- u y i) * h2

/-- Averages of the transport term, at all scales. -/
theorem profileCut_avg_adv (h : profileCut_Crit K U p) (hχ : profileCut_Kern χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t < 1, ∀ (x : E) (r : ℝ), 0 < r → ∀ i,
      |profileCut_avg χ r (fun y => adv (U t) (U t) y i) x| ≤ C * r⁻¹ ^ 3 := by
  choose κ hκ0 hκ using fun j => (hχ.fderiv (ee j)).exists_bound
  have hK := h.pos
  have hJ := profileCut_J_pos
  have hκ1 := hκ0 0
  have hκ2 := hκ0 1
  have hκ3 := hκ0 2
  refine ⟨(κ 0 + κ 1 + κ 2) * K ^ 2 * profileCut_J, by positivity, fun t ht x r hr i => ?_⟩
  have hu := h.slice ht
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hT : ∀ j : Fin 3, ContDiff ℝ ∞ fun w => U t w j * U t w i := fun j =>
    (profileCut_contDiff_coord hu j).mul (profileCut_contDiff_coord hu i)
  have hTb : ∀ (j : Fin 3) y, ‖U t y j * U t y i‖ ≤ K ^ 2 * (√(1 - t) + ‖y‖)⁻¹ ^ 2 := fun j y => by
    rw [norm_mul, ← mul_pow, sq]
    have := h.b0 ht y
    gcongr
    · exact (PiLp.norm_apply_le _ j).trans this
    · exact (PiLp.norm_apply_le _ i).trans this
  have hdc : ∀ j, Continuous fun y => fderiv ℝ (fun w => U t w j * U t w i) y (ee j) := fun j =>
    ((hT j).continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : (fun y => adv (U t) (U t) y i)
      = fun y => ∑ j, fderiv ℝ (fun w => U t w j * U t w i) y (ee j) :=
    funext fun y => profileCut_adv_eq hu (h.div_free t ht) i y
  have h2 : ∀ j, |profileCut_avg χ r (fun y => fderiv ℝ (fun w => U t w j * U t w i) y (ee j)) x|
      ≤ κ j * K ^ 2 * profileCut_J * r⁻¹ ^ 3 := fun j => by
    have h3 := profileCut_avg_parts (ρ := r) hχ (hT j) x (ee j)
    have h4 := profileCut_avg_le_sq (hκ j) (hT j).continuous hs hr (by positivity) (hTb j) x
    rw [Real.norm_eq_abs, ← abs_neg, ← h3, smul_eq_mul, abs_mul, abs_of_pos hr] at h4
    calc _ = r⁻¹ * (r * |profileCut_avg χ r
            (fun y => fderiv ℝ (fun w => U t w j * U t w i) y (ee j)) x|) := by field_simp
      _ ≤ r⁻¹ * (κ j * K ^ 2 * profileCut_J * r⁻¹ ^ 2) := by gcongr
      _ = _ := by ring
  rw [h1, profileCut_avg_sum hχ.smooth.continuous hdc, Fin.sum_univ_three]
  refine (abs_add_three _ _ _).trans ?_
  linarith [h2 0, h2 1, h2 2]

/-- The pairing of a gradient with the transport term, at all scales. -/
theorem profileCut_pair_adv (h : profileCut_Crit K U p) (hχ : profileCut_Kern χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t < 1, ∀ (x : E) (r : ℝ), 0 < r →
      |profileCut_pair χ r (adv (U t) (U t)) x| ≤ C * r⁻¹ ^ 3 := by
  choose C hC0 hC using fun j => profileCut_avg_adv h (hχ.fderiv (ee j))
  have h1 := hC0 0
  have h2 := hC0 1
  have h3 := hC0 2
  refine ⟨C 0 + C 1 + C 2, by positivity, fun t ht x r hr => ?_⟩
  rw [profileCut_pair, Fin.sum_univ_three]
  refine (abs_add_three _ _ _).trans ?_
  linarith [hC 0 t ht x r hr 0, hC 1 t ht x r hr 1, hC 2 t ht x r hr 2]

/-- The derivative of the transport term. -/
theorem profileCut_fderiv_adv (h : profileCut_Crit K U p) {t : ℝ} (ht : t < 1) (y : E) :
    ‖fderiv ℝ (adv (U t) (U t)) y‖ ≤ 2 * K ^ 2 * (√(1 - t) + ‖y‖)⁻¹ ^ 4 := by
  have hu := h.slice ht
  have hK := h.pos
  set b := (√(1 - t) + ‖y‖)⁻¹ with hb
  have hb0 : 0 ≤ b := by positivity
  have h1 : HasFDerivAt (fderiv ℝ (U t)) (fderiv ℝ (fderiv ℝ (U t)) y) y :=
    ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
  have h2 : HasFDerivAt (U t) (fderiv ℝ (U t) y) y := (hu.differentiable (by simp) y).hasFDerivAt
  have h3 : HasFDerivAt (adv (U t) (U t)) _ y := h1.clm_apply h2
  rw [h3.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  show ‖fderiv ℝ (U t) y (fderiv ℝ (U t) y v) + fderiv ℝ (fderiv ℝ (U t)) y v (U t y)‖ ≤ _
  have h4 : ‖fderiv ℝ (U t) y (fderiv ℝ (U t) y v)‖ ≤ K * b ^ 2 * (K * b ^ 2 * ‖v‖) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    · exact h.b1 ht y
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      exact h.b1 ht y
  have h5 : ‖fderiv ℝ (fderiv ℝ (U t)) y v (U t y)‖ ≤ K * b ^ 3 * ‖v‖ * (K * b) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      exact h.b2 ht y
    · exact h.b0 ht y
  calc _ ≤ K * b ^ 2 * (K * b ^ 2 * ‖v‖) + K * b ^ 3 * ‖v‖ * (K * b) :=
        (norm_add_le _ _).trans (add_le_add h4 h5)
    _ = _ := by ring

/-- The pairing of a gradient with the transport term, at scales below the distance to the
singularity. -/
theorem profileCut_pair_adv_small (h : profileCut_Crit K U p) (hχ : profileCut_Kern χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t < 1, ∀ (x : E) (r : ℝ), 0 < r → r ≤ (√(1 - t) + ‖x‖) / 2 →
      |profileCut_pair χ r (adv (U t) (U t)) x| ≤ C * r * (√(1 - t) + ‖x‖)⁻¹ ^ 4 := by
  obtain ⟨κ, hκ0, hκ⟩ := hχ.exists_bound
  have hK := h.pos
  have hv := profileCut_vol_nonneg
  refine ⟨96 * κ * K ^ 2 * (profileCut_vol + 1), by positivity, fun t ht x r hr hrd => ?_⟩
  have hu := h.slice ht
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hG := profileCut_adv_contDiff hu
  set d := √(1 - t) + ‖x‖ with hd
  have hd0 : 0 < d := by positivity
  have h1 : ∀ i, |profileCut_avg (fun z => fderiv ℝ χ z (ee i)) r
      (fun y => adv (U t) (U t) y i) x| ≤ r * (κ * (32 * K ^ 2 * d⁻¹ ^ 4) * profileCut_vol) := by
    intro i
    have h2 := profileCut_avg_parts (ρ := r) hχ (profileCut_contDiff_coord hG i) x (ee i)
    have hc : Continuous fun y => fderiv ℝ (fun y => adv (U t) (U t) y i) y (ee i) :=
      ((profileCut_contDiff_coord hG i).continuous_fderiv (by simp)).clm_apply continuous_const
    have h3 : ‖profileCut_avg χ r (fun y => fderiv ℝ (fun y => adv (U t) (U t) y i) y (ee i)) x‖
        ≤ κ * (32 * K ^ 2 * d⁻¹ ^ 4) * profileCut_vol := by
      refine profileCut_avg_le_const hκ hc fun z hz => ?_
      rw [profileCut_fderiv_coord (hG.differentiable (by simp) _)]
      refine (profileCut_coord_le _ i i).trans ((profileCut_fderiv_adv h ht _).trans ?_)
      have h4 : d / 2 ≤ √(1 - t) + ‖x + r • z‖ := by
        have h5 : ‖r • z‖ ≤ r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le]
          exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
        have h6 : ‖x‖ ≤ ‖x + r • z‖ + ‖r • z‖ := by
          simpa using norm_sub_le (x + r • z) (r • z)
        linarith
      have h7 : (√(1 - t) + ‖x + r • z‖)⁻¹ ≤ 2 * d⁻¹ :=
        (inv_anti₀ (by positivity) h4).trans (le_of_eq (by field_simp))
      calc 2 * K ^ 2 * (√(1 - t) + ‖x + r • z‖)⁻¹ ^ 4 ≤ 2 * K ^ 2 * (2 * d⁻¹) ^ 4 := by gcongr
        _ = _ := by ring
    rw [← abs_neg, ← h2, smul_eq_mul, abs_mul, abs_of_pos hr]
    gcongr
    exact h3
  rw [profileCut_pair, Fin.sum_univ_three]
  refine (abs_add_three _ _ _).trans ?_
  have h8 : 0 ≤ 96 * κ * K ^ 2 * r * d⁻¹ ^ 4 := by positivity
  linarith [h1 0, h1 1, h1 2]

/-- Averages of the Laplacian. -/
theorem profileCut_avg_lap (h : profileCut_Crit K U p) (hχ : profileCut_Kern χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t < 1, ∀ (x : E) (r : ℝ), 0 < r → ∀ i,
      |profileCut_avg χ r (fun y => lap (U t) y i) x| ≤ C * r⁻¹ ^ 3 := by
  choose κ hκ0 hκ using fun j => (hχ.fderiv (ee j)).exists_bound
  have hK := h.pos
  have hJ := profileCut_J_pos
  have hκ1 := hκ0 0
  have hκ2 := hκ0 1
  have hκ3 := hκ0 2
  refine ⟨(κ 0 + κ 1 + κ 2) * K * profileCut_J, by positivity, fun t ht x r hr i => ?_⟩
  have hu := h.slice ht
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hD : ∀ j : Fin 3, ContDiff ℝ ∞ fun w => fderiv ℝ (U t) w (ee j) := fun j =>
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hT : ∀ j : Fin 3, ContDiff ℝ ∞ fun w => fderiv ℝ (U t) w (ee j) i := fun j =>
    profileCut_contDiff_coord (hD j) i
  have hTb : ∀ (j : Fin 3) y, ‖fderiv ℝ (U t) y (ee j) i‖ ≤ K * (√(1 - t) + ‖y‖)⁻¹ ^ 2 :=
    fun j y => (profileCut_coord_le _ j i).trans (h.b1 ht y)
  have hdc : ∀ j, Continuous fun y => fderiv ℝ (fun w => fderiv ℝ (U t) w (ee j) i) y (ee j) :=
    fun j => ((hT j).continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : (fun y => lap (U t) y i)
      = fun y => ∑ j, fderiv ℝ (fun w => fderiv ℝ (U t) w (ee j) i) y (ee j) := by
    funext y
    simp only [lap, Fin.sum_univ_three, PiLp.add_apply]
    rw [profileCut_fderiv_coord ((hD 0).differentiable (by simp) y),
      profileCut_fderiv_coord ((hD 1).differentiable (by simp) y),
      profileCut_fderiv_coord ((hD 2).differentiable (by simp) y)]
  have h2 : ∀ j, |profileCut_avg χ r
      (fun y => fderiv ℝ (fun w => fderiv ℝ (U t) w (ee j) i) y (ee j)) x|
      ≤ κ j * K * profileCut_J * r⁻¹ ^ 3 := fun j => by
    have h3 := profileCut_avg_parts (ρ := r) hχ (hT j) x (ee j)
    have h4 := profileCut_avg_le_sq (hκ j) (hT j).continuous hs hr hK.le (hTb j) x
    rw [Real.norm_eq_abs, ← abs_neg, ← h3, smul_eq_mul, abs_mul, abs_of_pos hr] at h4
    calc _ = r⁻¹ * (r * |profileCut_avg χ r
            (fun y => fderiv ℝ (fun w => fderiv ℝ (U t) w (ee j) i) y (ee j)) x|) := by
          field_simp
      _ ≤ r⁻¹ * (κ j * K * profileCut_J * r⁻¹ ^ 2) := by gcongr
      _ = _ := by ring
  rw [h1, profileCut_avg_sum hχ.smooth.continuous hdc, Fin.sum_univ_three]
  refine (abs_add_three _ _ _).trans ?_
  linarith [h2 0, h2 1, h2 2]

/-- Averages of the field. -/
theorem profileCut_avg_field (h : profileCut_Crit K U p) (hχ : profileCut_Kern χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t < 1, ∀ (x : E) (r : ℝ), 0 < r → ∀ i,
      |profileCut_avg χ r (fun y => U t y i) x| ≤ C * r⁻¹ := by
  obtain ⟨κ, hκ0, hκ⟩ := hχ.exists_bound
  have hK := h.pos
  have hJ := profileCut_J₁_pos
  refine ⟨κ * K * profileCut_J₁, by positivity, fun t ht x r hr i => ?_⟩
  exact profileCut_avg_le_one hκ (profileCut_contDiff_coord (h.slice ht) i).continuous
    (Real.sqrt_pos.2 (by linarith)) hr hK.le
    (fun y => (PiLp.norm_apply_le _ i).trans (h.b0 ht y)) x

end Crit

end ClosedNS.Flat
