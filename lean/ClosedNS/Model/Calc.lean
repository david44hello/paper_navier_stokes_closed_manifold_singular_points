-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.FormFlow
public import ClosedNS.Levels

/-!
# The heat flow of the inverse of an injective positive operator

For a self-adjoint injective `R` with `0 ≤ R ≤ 1` put `L = R⁻¹`. The operators `e^{-tL}`,
`L e^{-tL}`, `L^(1/2) e^{-tL}` and `L^(-1/2)` are continuous functions of `R`. This file proves
their rules and bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ClosedNS

open Flat

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The square root on `[0,1]`. -/
def model_sqrt : C(formFlow_I, ℝ) := ⟨fun r => √(r : ℝ), by fun_prop⟩

/-- The fourth root on `[0,1]`. -/
def model_fourth : C(formFlow_I, ℝ) := ⟨fun r => √(√(r : ℝ)), by fun_prop⟩

theorem model_sqrt_mul : model_sqrt * model_sqrt = formFlow_id := by
  ext r
  exact Real.mul_self_sqrt r.2.1

theorem model_fourth_mul : model_fourth * model_fourth = model_sqrt := by
  ext r
  exact Real.mul_self_sqrt (Real.sqrt_nonneg _)

theorem model_sqrt_norm : ‖model_sqrt‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro r
  change ‖√(r : ℝ)‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr r.2.2

/-- `e^{-tL}`. -/
def model_S (R : X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X := Real.exp (-t) • formFlow_E R t

/-- `L e^{-tL}`. -/
def model_D (R : X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X :=
  Real.exp (-t) • formFlow_calc R (formFlow_g t)

/-- `L^(-1/2)`. -/
def model_J (R : X →L[ℝ] X) : X →L[ℝ] X := formFlow_calc R model_sqrt

/-- `L^(1/2) e^{-tL}`. -/
def model_N (R : X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X :=
  Real.exp (-t) • formFlow_calc R (model_sqrt * formFlow_g t)

theorem model_S_apply (R : X →L[ℝ] X) (t : ℝ) (x : X) :
    model_S R t x = Real.exp (-t) • formFlow_E R t x := rfl

theorem model_D_apply (R : X →L[ℝ] X) (t : ℝ) (x : X) :
    model_D R t x = Real.exp (-t) • formFlow_calc R (formFlow_g t) x := rfl

theorem model_N_apply (R : X →L[ℝ] X) (t : ℝ) (x : X) :
    model_N R t x = Real.exp (-t) • formFlow_calc R (model_sqrt * formFlow_g t) x := rfl

theorem model_g_exp {t : ℝ} (ht : 0 < t) (r : formFlow_I) :
    Real.exp (-t) * formFlow_g t r = (r : ℝ)⁻¹ * Real.exp (-t * (r : ℝ)⁻¹) := by
  rw [formFlow_g_apply ht, formFlow_gfun, mul_left_comm, ← Real.exp_add]
  ring_nf

theorem model_D_fun_norm {t : ℝ} (ht : 0 < t) : ‖Real.exp (-t) • formFlow_g t‖ ≤ t⁻¹ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro r
  have h0 : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr r.2.1
  rw [_root_.smul_apply, smul_eq_mul, model_g_exp ht, Real.norm_of_nonneg (by positivity)]
  exact formFlow_exp_bound ht

theorem model_rpow_sq {t : ℝ} (ht : 0 < t) : (t ^ (-(1 / 2) : ℝ)) ^ 2 = t⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg_one]; norm_num

theorem model_N_fun_norm {t : ℝ} (ht : 0 < t) :
    ‖Real.exp (-t) • (model_sqrt * formFlow_g t)‖ ≤ t ^ (-(1 / 2) : ℝ) := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro r
  have h0 : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr r.2.1
  have h1 : (Real.exp (-t) • (model_sqrt * formFlow_g t)) r
      = √(r : ℝ) * ((r : ℝ)⁻¹ * Real.exp (-t * (r : ℝ)⁻¹)) := by
    rw [← model_g_exp ht]
    change Real.exp (-t) * (√(r : ℝ) * formFlow_g t r) = _
    ring
  rw [h1, Real.norm_of_nonneg (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [model_rpow_sq ht, mul_pow, Real.sq_sqrt r.2.1]
  have h2 : Real.exp (-t * (r : ℝ)⁻¹) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have h3 := formFlow_exp_bound (a := (r : ℝ)⁻¹) ht
  have h4 : (r : ℝ) * ((r : ℝ)⁻¹ * Real.exp (-t * (r : ℝ)⁻¹)) ^ 2
      = ((r : ℝ) * (r : ℝ)⁻¹) * ((r : ℝ)⁻¹ * Real.exp (-t * (r : ℝ)⁻¹))
        * Real.exp (-t * (r : ℝ)⁻¹) := by ring
  have h5 : (r : ℝ) * (r : ℝ)⁻¹ ≤ 1 := mul_inv_le_one
  have h6 : 0 ≤ (r : ℝ) * (r : ℝ)⁻¹ := mul_nonneg r.2.1 h0
  rw [h4]
  calc _ ≤ 1 * ((r : ℝ)⁻¹ * Real.exp (-t * (r : ℝ)⁻¹)) * 1 := by gcongr
    _ ≤ t⁻¹ := by linarith

section Rules

variable {R : X →L[ℝ] X}

theorem model_S_zero (hker : ∀ x, R x = 0 → x = 0) : model_S R 0 = 1 := by
  ext x
  rw [model_S_apply, formFlow_E_nonpos R le_rfl, formFlow_P_eq R x fun y hy => by
    rw [hker y hy, inner_zero_left]]
  simp

theorem model_S_pos {t : ℝ} (ht : 0 < t) (x : X) :
    model_S R t x = Real.exp (-t) • formFlow_calc R (formFlow_f t) x := by
  rw [model_S_apply, formFlow_E_pos R ht]

theorem model_D_cont (x : X) : ContinuousOn (fun t => model_D R t x) (Ioi 0) := by
  have h1 : ContinuousOn (fun t => formFlow_calc R (formFlow_g t)) (Ioi 0) :=
    (formFlow_calc R).continuous.comp_continuousOn formFlow_g_cont
  have h2 : ContinuousOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by fun_prop
  exact h2.smul (h1.clm_apply continuousOn_const)

theorem model_N_cont (x : X) : ContinuousOn (fun t => model_N R t x) (Ioi 0) := by
  have h1 : ContinuousOn (fun t => formFlow_calc R (model_sqrt * formFlow_g t)) (Ioi 0) :=
    (formFlow_calc R).continuous.comp_continuousOn (continuousOn_const.mul formFlow_g_cont)
  have h2 : ContinuousOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by fun_prop
  exact h2.smul (h1.clm_apply continuousOn_const)

variable (hR : formFlow_IsRes R)

include hR

theorem model_S_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    model_S R (s + t) = model_S R s ∘L model_S R t := by
  ext x
  rw [ContinuousLinearMap.comp_apply, model_S_apply, model_S_apply, model_S_apply, map_smul,
    smul_smul, ← Real.exp_add, formFlow_E_add hR hs ht, ContinuousLinearMap.comp_apply]
  ring_nf

theorem model_S_norm {t : ℝ} (ht : 0 ≤ t) : ‖model_S R t‖ ≤ 1 := by
  rw [model_S, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h2 := formFlow_E_norm hR t
  calc Real.exp (-t) * ‖formFlow_E R t‖ ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

theorem model_S_norm' {t : ℝ} (ht : 0 < t) : ‖model_S R t‖ ≤ t ^ (-(1 / 2) : ℝ) := by
  have h1 : ‖model_S R t‖ ≤ Real.exp (-t) := by
    rw [model_S, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (formFlow_E_norm hR t)
  refine h1.trans (le_of_sq_le_sq ?_ (by positivity))
  rw [model_rpow_sq ht]
  have h2 : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h3 : Real.exp (-t) ≤ t⁻¹ := by
    rw [Real.exp_neg]
    gcongr
    linarith [Real.add_one_le_exp t]
  nlinarith [Real.exp_pos (-t)]

theorem model_S_cont (x : X) : ContinuousOn (fun t => model_S R t x) (Ici 0) := by
  have h2 : ContinuousOn (fun t : ℝ => Real.exp (-t)) (Ici 0) := by fun_prop
  exact h2.smul (formFlow_E_cont hR x)

theorem model_S_symm (t : ℝ) (x y : X) : ⟪model_S R t x, y⟫_ℝ = ⟪x, model_S R t y⟫_ℝ := by
  rw [model_S_apply, model_S_apply, real_inner_smul_left, real_inner_smul_right,
    formFlow_E_symm hR]

theorem model_D_symm (t : ℝ) (x y : X) : ⟪model_D R t x, y⟫_ℝ = ⟪x, model_D R t y⟫_ℝ := by
  rw [model_D_apply, model_D_apply, real_inner_smul_left, real_inner_smul_right,
    formFlow_calc_symm hR]

theorem model_D_norm {t : ℝ} (ht : 0 < t) : ‖model_D R t‖ ≤ t⁻¹ := by
  rw [model_D, ← map_smul]
  exact (formFlow_calc_norm hR _).trans (model_D_fun_norm ht)

theorem model_N_norm {t : ℝ} (ht : 0 < t) : ‖model_N R t‖ ≤ t ^ (-(1 / 2) : ℝ) := by
  rw [model_N, ← map_smul]
  exact (formFlow_calc_norm hR _).trans (model_N_fun_norm ht)

theorem model_R_D {t : ℝ} (ht : 0 < t) (x : X) : R (model_D R t x) = model_S R t x := by
  rw [model_D_apply, map_smul, model_S_pos ht, formFlow_calc_f' hR]

theorem model_D_R {t : ℝ} (ht : 0 < t) (x : X) : model_D R t (R x) = model_S R t x := by
  rw [model_D_apply, model_S_pos ht, formFlow_calc_f hR]

theorem model_D_add (hker : ∀ x, R x = 0 → x = 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    model_D R (s + t) = model_S R s ∘L model_D R t := by
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0, zero_add, model_S_zero hker]; rfl
  · ext x
    rw [ContinuousLinearMap.comp_apply, model_D_apply, model_D_apply, model_S_pos h0, map_smul,
      smul_smul, ← Real.exp_add, ← formFlow_calc_mul_apply hR, formFlow_f_mul_g h0 ht]
    ring_nf

omit hR in
theorem model_S_deriv {t : ℝ} (ht : 0 < t) (x : X) :
    HasDerivAt (fun s => model_S R s x) (-(model_D R t x)) t := by
  have h1 := (formFlow_E_deriv (R := R) ht).clm_apply (hasDerivAt_const t x)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_id t).neg.exp
  refine (h2.smul h1).congr_deriv ?_
  rw [map_zero, add_zero, map_neg, neg_apply, sub_mul, one_mul, map_sub,
    sub_apply, formFlow_E_pos R ht, model_D_apply]
  change _ + (Real.exp (-t) * -1) • formFlow_calc R (formFlow_id * formFlow_g t) x = _
  module

/-- The heat flow on the domain of `L`, written as an integral. -/
theorem model_S_R (hker : ∀ x, R x = 0 → x = 0) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    model_S R t (R x) = R x - ∫ s in (0 : ℝ)..t, model_S R s x := by
  have h1 : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r => model_S R r (R x)) (-(model_S R s x)) s :=
    fun s hs => by
      have := model_S_deriv (R := R) hs.1 (R x)
      rwa [model_D_R hR hs.1] at this
  have hi : IntervalIntegrable (fun s => -(model_S R s x)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact ((model_S_cont hR x).mono Icc_subset_Ici_self).neg
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((model_S_cont hR (R x)).mono Icc_subset_Ici_self) h1 hi
  rw [intervalIntegral.integral_neg, model_S_zero hker] at h2
  rw [sub_eq_add_neg, h2]
  simp

theorem model_S_R_deriv (hker : ∀ x, R x = 0 → x = 0) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    HasDerivWithinAt (fun s => model_S R s (R x)) (-(model_S R t x)) (Ici 0) t := by
  rcases ht.eq_or_lt with h0 | h0
  · subst h0
    have hc := model_S_cont hR x
    have h1 : HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, model_S R s x) (model_S R 0 x)
        (Ici 0) 0 := by
      refine intervalIntegral.integral_hasDerivWithinAt_right (by simp) ?_
        ((hc 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      exact ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi 0)
    refine (h1.const_sub (R x)).congr (fun s hs => model_S_R hR hker hs x) ?_
    exact model_S_R hR hker le_rfl x
  · have := model_S_deriv (R := R) h0 (R x)
    rw [model_D_R hR h0] at this
    exact this.hasDerivWithinAt

theorem model_J_J (x : X) : model_J R (model_J R x) = R x := by
  rw [model_J, ← formFlow_calc_mul_apply hR, model_sqrt_mul, formFlow_calc_id hR]

theorem model_J_symm (x y : X) : ⟪model_J R x, y⟫_ℝ = ⟪x, model_J R y⟫_ℝ :=
  formFlow_calc_symm hR _ _ _

theorem model_J_injective (hker : ∀ x, R x = 0 → x = 0) : Function.Injective (model_J R) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => hker x ?_
  rw [← model_J_J hR, hx, map_zero]

/-- The square root of `R`, with its flows. -/
theorem model_rootFlow (hker : ∀ x, R x = 0 → x = 0) :
    IsRootFlow (model_J R) (model_S R) (model_N R) (model_D R) where
  J_symm := model_J_symm hR
  J_pos x := by
    rw [model_J, ← model_fourth_mul, formFlow_calc_mul_apply hR, formFlow_calc_symm hR,
      real_inner_self_eq_norm_sq]
    positivity
  J_injective := model_J_injective hR hker
  J_norm := (formFlow_calc_norm hR _).trans model_sqrt_norm
  T_zero := model_S_zero hker
  T_add s t hs ht := model_S_add hR hs ht
  T_norm t ht := model_S_norm hR ht
  T_cont := model_S_cont hR
  T_comm t ht := by
    rcases ht.eq_or_lt with h0 | h0
    · rw [← h0, model_S_zero hker]; rfl
    · ext x
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, model_S_pos h0,
        model_S_pos h0, map_smul, model_J, ← formFlow_calc_mul_apply hR,
        ← formFlow_calc_mul_apply hR, mul_comm]
  N_left t ht := by
    ext x
    rw [ContinuousLinearMap.comp_apply, model_N_apply, map_smul, model_J,
      ← formFlow_calc_mul_apply hR, ← mul_assoc, model_sqrt_mul, model_S_pos ht]
    rfl
  N_right t ht := by
    ext x
    rw [ContinuousLinearMap.comp_apply, model_N_apply, model_J, ← formFlow_calc_mul_apply hR,
      mul_right_comm, model_sqrt_mul, model_S_pos ht]
    rfl
  N_norm t ht := model_N_norm hR ht
  N_cont := model_N_cont
  D_left t ht := by
    ext x
    rw [ContinuousLinearMap.comp_apply, model_D_apply, map_smul, model_J,
      ← formFlow_calc_mul_apply hR, model_N_apply]
  D_right t ht := by
    ext x
    rw [ContinuousLinearMap.comp_apply, model_D_apply, model_J, ← formFlow_calc_mul_apply hR,
      mul_comm, model_N_apply]
  D_norm t ht := model_D_norm hR ht
  D_cont := model_D_cont
  T_deriv x t ht := by
    simp only [model_J_J hR]
    exact model_S_R_deriv hR hker ht x

end Rules

section Intertwine

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {R : X →L[ℝ] X} {R' : Y →L[ℝ] Y}

theorem model_D_comm (hR : formFlow_IsRes R) (hR' : formFlow_IsRes R') (B : X →L[ℝ] Y)
    (hB : B ∘L R = R' ∘L B) (t : ℝ) (x : X) : B (model_D R t x) = model_D R' t (B x) := by
  rw [model_D_apply, map_smul, model_D_apply]
  exact congrArg _ (DFunLike.congr_fun (formFlow_calc_comm hR hR' B hB (formFlow_g t)) x)

theorem model_S_comm (hR : formFlow_IsRes R) (hR' : formFlow_IsRes R')
    (hker : ∀ x, R x = 0 → x = 0) (hker' : ∀ x, R' x = 0 → x = 0) (B : X →L[ℝ] Y)
    (hB : B ∘L R = R' ∘L B) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    B (model_S R t x) = model_S R' t (B x) := by
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0, model_S_zero hker, model_S_zero hker']; rfl
  · rw [model_S_pos h0, map_smul, model_S_pos h0]
    exact congrArg _ (DFunLike.congr_fun (formFlow_calc_comm hR hR' B hB (formFlow_f t)) x)

end Intertwine

end ClosedNS
