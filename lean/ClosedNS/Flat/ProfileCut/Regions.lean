-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.ProfileCut.Field

/-!
# The bounds of the cutoff in the three regions

For `|x| < R/2` the cutoff is the solution, for `|x| > 3R/4` it vanishes near `x`, and in between
all terms have the critical size at the scale `R`. This gives the bounds of the cutoff field, of
its time derivative and of the pressure gradient, and the bound of the equation defect.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

theorem profileCut_lap_congr {u v : E → E} {x : E} (h : u =ᶠ[𝓝 x] v) : lap u x = lap v x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun y => fderiv ℝ u y (ee i)) =ᶠ[𝓝 x] fun y => fderiv ℝ v y (ee i) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
  rw [h1.fderiv_eq]

theorem profileCut_adv_congr {u v : E → E} {x : E} (h : u =ᶠ[𝓝 x] v) : adv u u x = adv v v x := by
  rw [adv, adv, h.fderiv_eq, h.eq_of_nhds]

theorem profileCut_gradient_congr {q r : E → ℝ} {x : E} (h : q =ᶠ[𝓝 x] r) :
    gradient q x = gradient r x := by
  rw [gradient, gradient, h.fderiv_eq]

theorem profileCut_adv_norm_le (u : E → E) (x : E) :
    ‖adv u u x‖ ≤ ‖fderiv ℝ u x‖ * ‖u x‖ := ContinuousLinearMap.le_opNorm _ _

variable {K : ℝ} {U : ℝ → E → E} {p : ℝ → E → ℝ}

/-- The cutoff field with all its bounds. -/
theorem profileCut_regions (h : profileCut_Crit K U p) : ∃ C : ℝ, 0 < C ∧ ∀ R, 0 < R →
    ∃ a : ℝ → E → E, ContDiffOn ℝ ∞ (fun z : ℝ × E => a z.1 z.2) (Iio 1 ×ˢ univ) ∧
      (∀ t < 1, ∀ x, divg (a t) x = 0) ∧
      (∀ t, tsupport (a t) ⊆ closedBall 0 (3 / 4 * R)) ∧
      (∀ t x, ‖x‖ ≤ R / 2 → a t x = U t x) ∧
      (∀ t < 1, ∀ x b, (√(1 - t) + ‖x‖)⁻¹ ≤ b → (‖x‖ ≤ R → R⁻¹ ≤ 2 * b) →
        (∀ m ≤ 2, ‖iteratedFDeriv ℝ m (a t) x‖ ≤ C * b ^ (m + 1)) ∧
        ‖deriv (fun s => a s x) t‖ ≤ C * b ^ 3 ∧
        ‖gradient (profileCut_press R (p t)) x‖ ≤ C * b ^ 3) ∧
      ∀ t < 1, ∀ x, ‖deriv (fun s => a s x) t - lap (a t) x + adv (a t) (a t) x
        + gradient (profileCut_press R (p t)) x‖ ≤ C * R⁻¹ ^ 3 := by
  obtain ⟨C₀, hC₀, h₀⟩ := profileCut_pressure h
  obtain ⟨C₁, hC₁, h₁⟩ := profileCut_exists_field h
  obtain ⟨C₂, hC₂, h₂⟩ := profileCut_press_bound h
  have hK := h.pos
  refine ⟨K + C₀ + 8 * C₁ + C₁ ^ 2 + 8 * C₂, by positivity, fun R hR => ?_⟩
  obtain ⟨A, hA, hcurl, hb⟩ := h₁ R hR
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  set a : ℝ → E → E := fun t => profileCut_field R (U t) (A t) with ha
  have hin : ∀ t x, ‖x‖ ≤ R / 2 → a t x = U t x := fun t x hx =>
    profileCut_field_inner hR _ _ hx
  have hout : ∀ t x, 3 / 4 * R ≤ ‖x‖ → a t x = 0 := fun t x hx =>
    profileCut_field_outer hR _ _ hx
  -- the behaviour near a point of the inner and of the outer region
  have ein : ∀ t x, ‖x‖ < R / 2 → a t =ᶠ[𝓝 x] U t := fun t x hx => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz
    exact hin t z (le_of_lt hz)
  have eout : ∀ t x, 3 / 4 * R < ‖x‖ → a t =ᶠ[𝓝 x] fun _ => 0 := fun t x hx => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
    exact hout t z (le_of_lt hz)
  have pin : ∀ t x, ‖x‖ < R / 2 →
      gradient (profileCut_press R (p t)) x = gradient (p t) x := fun t x hx => by
    have e : profileCut_press R (p t) =ᶠ[𝓝 x] fun y => p t y - p t (R • ee 0) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz
      rw [profileCut_press, (cutoff_zeta_inner hR (le_of_lt hz)).1, one_mul]
    rw [profileCut_gradient_congr e, gradient, gradient, fderiv_sub_const]
  have pout : ∀ t x, 3 / 4 * R < ‖x‖ → gradient (profileCut_press R (p t)) x = 0 :=
    fun t x hx => by
    have e : profileCut_press R (p t) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
      exact profileCut_press_outer hR _ (le_of_lt hz)
    rw [profileCut_gradient_congr e, gradient, fderiv_fun_const]
    simp
  have tin : ∀ x, ‖x‖ < R / 2 → (fun s => a s x) = fun s => U s x := fun x hx =>
    funext fun s => hin s x hx.le
  have tout : ∀ x, 3 / 4 * R < ‖x‖ → (fun s => a s x) = fun _ => 0 := fun x hx =>
    funext fun s => hout s x hx.le
  refine ⟨a, profileCut_field_contDiffOn h.smooth hA R,
    fun t ht x => profileCut_field_divg (h.slice ht) (profileCut_slice hA ht) (h.div_free t ht)
      (hcurl t ht) R x, fun t => profileCut_field_tsupport hR _ _, hin,
    fun t ht x b hb1 hb2 => ?_, fun t ht x => ?_⟩
  · have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
    have hb0 : 0 ≤ b := le_trans (by positivity) hb1
    have q1 : 0 ≤ C₁ ^ 2 := by positivity
    rcases lt_or_ge ‖x‖ (R / 2) with hx | hx
    · refine ⟨fun m hm => ?_, ?_, ?_⟩
      · rw [((ein t x hx).iteratedFDeriv ℝ m).eq_of_nhds]
        refine (h.bound t ht x m hm).trans ?_
        gcongr
        linarith
      · rw [tin x hx]
        refine (h₀ t ht x).2.trans ?_
        gcongr
        linarith
      · rw [pin t x hx]
        refine (h₀ t ht x).1.trans ?_
        gcongr
        linarith
    · rcases lt_or_ge (3 / 4 * R) ‖x‖ with hx' | hx'
      · refine ⟨fun m _ => ?_, ?_, ?_⟩
        · rw [((eout t x hx').iteratedFDeriv ℝ m).eq_of_nhds]
          have : iteratedFDeriv ℝ m (fun _ : E => (0 : E)) x = 0 := by
            rw [iteratedFDeriv_fun_zero]
          rw [this, norm_zero]
          positivity
        · rw [tout x hx', deriv_const, norm_zero]
          positivity
        · rw [pout t x hx', norm_zero]
          positivity
      · have hxR : ‖x‖ ≤ R := by linarith
        have hRb := hb2 hxR
        obtain ⟨b1, b2⟩ := hb t ht x hx hxR
        have b3 := h₂ R hR t ht x hx hxR
        have e8 : ∀ n ≤ 3, ∀ C', 0 < C' → C' * R⁻¹ ^ n ≤ 8 * C' * b ^ n := fun n hn C' hC' => by
          calc C' * R⁻¹ ^ n ≤ C' * (2 * b) ^ n := by gcongr
            _ = 2 ^ n * (C' * b ^ n) := by rw [mul_pow]; ring
            _ ≤ 2 ^ 3 * (C' * b ^ n) := by
              gcongr
              · norm_num
            _ = _ := by ring
        refine ⟨fun m hm => ?_, ?_, ?_⟩
        · refine ((b1 m hm).trans (e8 (m + 1) (by omega) C₁ hC₁)).trans ?_
          gcongr
          linarith
        · refine (b2.trans (e8 3 le_rfl C₁ hC₁)).trans ?_
          gcongr
          linarith
        · refine (b3.trans (e8 3 le_rfl C₂ hC₂)).trans ?_
          gcongr
          linarith
  · have hpos : 0 ≤ (K + C₀ + 8 * C₁ + C₁ ^ 2 + 8 * C₂) * R⁻¹ ^ 3 := by positivity
    rcases lt_or_ge ‖x‖ (R / 2) with hx | hx
    · rw [tin x hx, profileCut_lap_congr (ein t x hx), profileCut_adv_congr (ein t x hx),
        pin t x hx, h.eq t ht x, norm_zero]
      exact hpos
    · rcases lt_or_ge (3 / 4 * R) ‖x‖ with hx' | hx'
      · have e1 : lap (fun _ : E => (0 : E)) x = 0 := by simp [lap]
        have e2 : adv (fun _ : E => (0 : E)) (fun _ => 0) x = 0 := by simp [adv]
        rw [tout x hx', profileCut_lap_congr (eout t x hx'), profileCut_adv_congr (eout t x hx'),
          pout t x hx', deriv_const, e1, e2]
        simpa using hpos
      · have hxR : ‖x‖ ≤ R := by linarith
        obtain ⟨b1, b2⟩ := hb t ht x hx hxR
        have b3 := h₂ R hR t ht x hx hxR
        have has : ContDiff ℝ ∞ (a t) :=
          profileCut_slice (profileCut_field_contDiffOn h.smooth hA R) ht
        have c0 := b1 0 (by norm_num)
        have c1 := b1 1 (by norm_num)
        have c2 := b1 2 le_rfl
        rw [norm_iteratedFDeriv_zero, zero_add, pow_one] at c0
        rw [norm_iteratedFDeriv_one] at c1
        rw [profileCut_norm_two] at c2
        have d2 : ‖lap (a t) x‖ ≤ 3 * (C₁ * R⁻¹ ^ 3) :=
          (profileCut_lap_norm_le has x).trans (by gcongr)
        have d3 : ‖adv (a t) (a t) x‖ ≤ C₁ * R⁻¹ ^ 2 * (C₁ * R⁻¹) :=
          (profileCut_adv_norm_le _ _).trans (by gcongr)
        have d4 := (norm_add_le (deriv (fun s => a s x) t - lap (a t) x + adv (a t) (a t) x)
          (gradient (profileCut_press R (p t)) x)).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((norm_sub_le _ _).trans (add_le_add b2 d2)) d3)) b3)
        refine d4.trans ?_
        have e : C₁ * R⁻¹ ^ 3 + 3 * (C₁ * R⁻¹ ^ 3) + C₁ * R⁻¹ ^ 2 * (C₁ * R⁻¹) + C₂ * R⁻¹ ^ 3
            = (4 * C₁ + C₁ ^ 2 + C₂) * R⁻¹ ^ 3 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end ClosedNS.Flat
