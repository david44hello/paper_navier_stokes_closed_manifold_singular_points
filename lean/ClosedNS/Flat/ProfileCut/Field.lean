-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.ProfileCut.Potential

/-!
# The cutoff field and the cutoff pressure

The field `ζ(x/R) U + R⁻¹ (∇ζ)(x/R) × A` with the potential `A` at the scale `R`, and the pressure
`ζ(x/R) (p(t,x) - p(t, R e₁))`. Both agree with the solution (up to a constant in the pressure) for
`|x| ≤ R/2`, vanish for `|x| ≥ 3R/4`, and have the critical size in between.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

/-! ### The localized field for a general potential -/

/-- The localization of a field `u` with the potential `A` at radius `R`. -/
def profileCut_field (R : ℝ) (u A : E → E) (x : E) : E :=
  cutoff_zeta R x • u x + cutoff_cross (cutoff_zetaGrad R x) (A x)

theorem profileCut_field_inner {R : ℝ} (hR : 0 < R) (u A : E → E) {x : E} (hx : ‖x‖ ≤ R / 2) :
    profileCut_field R u A x = u x := by
  simp [profileCut_field, cutoff_zeta_inner hR hx]

theorem profileCut_field_outer {R : ℝ} (hR : 0 < R) (u A : E → E) {x : E}
    (hx : 3 / 4 * R ≤ ‖x‖) : profileCut_field R u A x = 0 := by
  simp [profileCut_field, cutoff_zeta_outer hR hx]

theorem profileCut_field_tsupport {R : ℝ} (hR : 0 < R) (u A : E → E) :
    tsupport (profileCut_field R u A) ⊆ closedBall 0 (3 / 4 * R) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra hc
  exact hx (profileCut_field_outer hR u A (not_le.1 hc).le)

/-- The localized field is solenoidal if the curl of `A` is `u`. -/
theorem profileCut_field_divg {u A : E → E} (hu : ContDiff ℝ ∞ u) (hA : ContDiff ℝ ∞ A)
    (hdiv : ∀ x, divg u x = 0) (hcurl : ∀ x, cutoff_curl (fderiv ℝ A x) = u x) (R : ℝ) (x : E) :
    divg (profileCut_field R u A) x = 0 := by
  have h1 := (cutoff_zeta_hasFDerivAt R x).smul (hu.differentiable (by simp) x).hasFDerivAt
  have h2 := cutoff_cross.hasFDerivAt_of_bilinear
    (cutoff_zetaGrad_hasFDerivAt R x).differentiableAt.hasFDerivAt
    (hA.differentiable (by simp) x).hasFDerivAt
  have h3 : HasFDerivAt (profileCut_field R u A) _ x := h1.add h2
  have h4 : ∀ v, fderiv ℝ (profileCut_field R u A) x v
      = cutoff_zeta R x • fderiv ℝ u x v + inner ℝ (cutoff_zetaGrad R x) v • u x
        + cutoff_cross (cutoff_zetaGrad R x) (fderiv ℝ A x v)
        + cutoff_cross (fderiv ℝ (cutoff_zetaGrad R) x v) (A x) := fun v => by
    rw [h3.fderiv]
    simp [add_assoc]
  have hd := hdiv x
  have hw := hcurl x
  have hs := cutoff_zetaGrad_symm R x
  simp only [divg, Fin.sum_univ_three, h4] at hd ⊢
  generalize fderiv ℝ A x = N at *
  generalize fderiv ℝ (cutoff_zetaGrad R) x = S at *
  generalize fderiv ℝ u x = D at *
  generalize cutoff_zetaGrad R x = g at *
  generalize A x = a at *
  generalize cutoff_zeta R x = z at *
  have h0 := congrArg (fun v : E => v 0) hw
  have h1 := congrArg (fun v : E => v 1) hw
  have h2 := congrArg (fun v : E => v 2) hw
  have hg : ∀ i, inner ℝ g (ee i) = g i := fun i => by
    simp [ee, EuclideanSpace.inner_single_right]
  simp only [cutoff_curl_apply] at h0 h1 h2
  simp [cutoff_cross_apply, hg] at h0 h1 h2 ⊢
  linear_combination z * hd - g 0 * h0 - g 1 * h1 - g 2 * h2 + a 2 * hs 0 1 - a 1 * hs 0 2
    + a 0 * hs 1 2

theorem profileCut_field_contDiffOn {U A : ℝ → E → E}
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × E => U z.1 z.2) (Iio 1 ×ˢ univ))
    (hA : ContDiffOn ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (Iio 1 ×ˢ univ)) (R : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => profileCut_field R (U z.1) (A z.1) z.2)
      (Iio 1 ×ˢ univ) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × E => cutoff_zeta R z.2) :=
    (cutoff_zeta_contDiff R).comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun z : ℝ × E => cutoff_cross (cutoff_zetaGrad R z.2)) :=
    cutoff_cross.contDiff.comp ((cutoff_zetaGrad_contDiff R).comp contDiff_snd)
  exact (h1.contDiffOn.smul hU).add (h2.contDiffOn.clm_apply hA)

/-- The scaled cutoff function and its gradient have the sizes `1` and `R⁻¹`. -/
theorem profileCut_zeta_Sc : ∃ M : ℝ, 0 < M ∧ ∀ R, 0 < R → ∀ x,
    profileCut_Sc M R 0 (cutoff_zeta R) x ∧ profileCut_Sc M R 1 (cutoff_zetaGrad R) x := by
  obtain ⟨M₁, hM₁, h₁⟩ := profileCut_exists_Sc cutoff_bump_contDiff cutoff_bump.hasCompactSupport
  obtain ⟨M₂, hM₂, h₂⟩ := profileCut_exists_Sc cutoff_bumpGrad_contDiff cutoff_bumpGrad_compact
  refine ⟨M₁ + M₂, by positivity, fun R hR x => ⟨(h₁ R hR x).mono hR (by linarith), ?_⟩⟩
  intro m hm
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  have hs : ContDiff ℝ ∞ fun y : E => cutoff_bumpGrad (R⁻¹ • y) :=
    cutoff_bumpGrad_contDiff.comp (contDiff_const_smul _)
  have h : iteratedFDeriv ℝ m (cutoff_zetaGrad R) x
      = R⁻¹ • iteratedFDeriv ℝ m (fun y => cutoff_bumpGrad (R⁻¹ • y)) x := by
    rw [show cutoff_zetaGrad R = fun y => R⁻¹ • cutoff_bumpGrad (R⁻¹ • y) from rfl]
    exact iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := R⁻¹)
      (f := fun y : E => cutoff_bumpGrad (R⁻¹ • y))
      (hs.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [h, norm_smul, Real.norm_of_nonneg hr.le]
  calc _ ≤ R⁻¹ * (M₂ * R⁻¹ ^ (m + 0)) := by gcongr; exact h₂ R hR x m hm
    _ = M₂ * R⁻¹ ^ (m + 1) := by ring
    _ ≤ _ := by gcongr; linarith

section Crit

variable {K : ℝ} {U : ℝ → E → E} {p : ℝ → E → ℝ}

/-- On the annulus the field has the size `R⁻¹` at the scale `R`. -/
theorem profileCut_Crit.sc (h : profileCut_Crit K U p) {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t < 1)
    {x : E} (hx : R / 2 ≤ ‖x‖) : profileCut_Sc (8 * K) R 1 (U t) x := fun m hm => by
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hK := h.pos
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  have h1 : (√(1 - t) + ‖x‖)⁻¹ ≤ 2 * R⁻¹ :=
    (inv_anti₀ (show 0 < R / 2 by positivity) (by linarith)).trans (le_of_eq (by field_simp))
  refine (h.bound t ht x m hm).trans ?_
  have h2 : (2 : ℝ) ^ (m + 1) ≤ 8 := by
    calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 8 := by norm_num
  calc _ ≤ K * (2 * R⁻¹) ^ (m + 1) := by gcongr
    _ = K * (2 ^ (m + 1) * R⁻¹ ^ (m + 1)) := by rw [mul_pow]
    _ ≤ K * (8 * R⁻¹ ^ (m + 1)) := by gcongr
    _ = _ := by ring

/-- The localized field on the annulus. -/
theorem profileCut_exists_field (h : profileCut_Crit K U p) : ∃ C : ℝ, 0 < C ∧ ∀ R, 0 < R →
    ∃ A : ℝ → E → E, ContDiffOn ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (Iio 1 ×ˢ univ) ∧
      (∀ t < 1, ∀ x, cutoff_curl (fderiv ℝ (A t) x) = U t x) ∧
      ∀ t < 1, ∀ x, R / 2 ≤ ‖x‖ → ‖x‖ ≤ R →
        profileCut_Sc C R 1 (profileCut_field R (U t) (A t)) x ∧
        ‖deriv (fun s => profileCut_field R (U s) (A s) x) t‖ ≤ C * R⁻¹ ^ 3 := by
  obtain ⟨M, hM, hz⟩ := profileCut_zeta_Sc
  obtain ⟨C₀, hC₀, h₀⟩ := profileCut_pressure h
  obtain ⟨C₁, hC₁, h₁⟩ := profileCut_exists_potential h
  have hK := h.pos
  set B := ‖cutoff_cross‖ with hB
  have hB0 : 0 ≤ B := norm_nonneg cutoff_cross
  set B' := ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖ with hB'
  have hB'0 : 0 ≤ B' := norm_nonneg (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
  refine ⟨(4 * B' * M * (8 * K) + 4 * B * M * C₁) + (8 * C₀ + B * M * C₁), by positivity,
    fun R hR => ?_⟩
  obtain ⟨A, hA, hcurl, hb⟩ := h₁ R hR
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  refine ⟨A, hA, hcurl, fun t ht x hx hx' => ⟨?_, ?_⟩⟩
  · have hu := h.slice ht
    have hAt := profileCut_slice hA ht
    have s1 := (hz R hR x).1.bilin (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
      (h.sc hR ht hx) (cutoff_zeta_contDiff R) hu hR
    have s2 := (hz R hR x).2.bilin cutoff_cross (hb t ht x hx hx').1
      (cutoff_zetaGrad_contDiff R) hAt hR
    rw [zero_add] at s1
    rw [add_zero] at s2
    refine (s1.add s2 ((cutoff_zeta_contDiff R).smul hu)
      ((cutoff_cross.contDiff.comp (cutoff_zetaGrad_contDiff R)).clm_apply hAt)).mono hR ?_
    have : 0 ≤ 8 * C₀ + B * M * C₁ := by positivity
    linarith
  · have hdU := (profileCut_path_differentiableAt h.smooth x ht).hasDerivAt
    have hdA := (profileCut_path_differentiableAt hA x ht).hasDerivAt
    have hd : HasDerivAt (fun s => profileCut_field R (U s) (A s) x)
        (cutoff_zeta R x • deriv (fun s => U s x) t
          + cutoff_cross (cutoff_zetaGrad R x) (deriv (fun s => A s x) t)) t :=
      (hdU.const_smul (cutoff_zeta R x)).add
        ((cutoff_cross (cutoff_zetaGrad R x)).hasFDerivAt.comp_hasDerivAt t hdA)
    rw [hd.deriv]
    have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
    have e1 : (√(1 - t) + ‖x‖)⁻¹ ≤ 2 * R⁻¹ :=
      (inv_anti₀ (show 0 < R / 2 by positivity) (by linarith)).trans (le_of_eq (by field_simp))
    have b1 : ‖cutoff_zeta R x • deriv (fun s => U s x) t‖ ≤ 8 * C₀ * R⁻¹ ^ 3 := by
      rw [norm_smul]
      calc _ ≤ 1 * (C₀ * (2 * R⁻¹) ^ 3) := by
            gcongr
            · exact cutoff_zeta_abs_le R x
            · exact ((h₀ t ht x).2).trans (by gcongr)
        _ = _ := by ring
    have b2 : ‖cutoff_cross (cutoff_zetaGrad R x) (deriv (fun s => A s x) t)‖
        ≤ B * M * C₁ * R⁻¹ ^ 3 := by
      have hg := (hz R hR x).2 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero, zero_add, pow_one] at hg
      refine (cutoff_cross.le_opNorm₂ _ _).trans ?_
      calc _ ≤ B * (M * R⁻¹) * (C₁ * R⁻¹ ^ 2) := by gcongr; exact (hb t ht x hx hx').2
        _ = _ := by ring
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
    have : 0 ≤ (4 * B' * M * (8 * K) + 4 * B * M * C₁) * R⁻¹ ^ 3 := by positivity
    linarith

/-! ### The cutoff of the pressure -/

theorem profileCut_norm_gradient (f : E → ℝ) (x : E) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map _

/-- Two points of the annulus with nonnegative inner product are joined by a segment away from the
origin, so the pressures differ little. -/
theorem profileCut_pressure_step {q : E → ℝ} (hq : ContDiff ℝ ∞ q) {R N : ℝ} (hR : 0 < R)
    (hN : ∀ y, R / 4 ≤ ‖y‖ → ‖fderiv ℝ q y‖ ≤ N) {a b : E} (ha : R / 2 ≤ ‖a‖) (ha' : ‖a‖ ≤ R)
    (hb : R / 2 ≤ ‖b‖) (hb' : ‖b‖ ≤ R) (hab : 0 ≤ inner ℝ a b) : |q b - q a| ≤ N * (2 * R) := by
  have hseg : ∀ y ∈ segment ℝ a b, ‖fderiv ℝ q y‖ ≤ N := fun y hy => by
    obtain ⟨s, r, hs, hr, hsr, rfl⟩ := hy
    refine hN _ ?_
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      Real.norm_of_nonneg hs, Real.norm_of_nonneg hr]
    have h1 : (R / 2) ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
    have h2 : (R / 2) ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
    have h3 : s ^ 2 * (R / 2) ^ 2 ≤ s ^ 2 * ‖a‖ ^ 2 := by gcongr
    have h4 : r ^ 2 * (R / 2) ^ 2 ≤ r ^ 2 * ‖b‖ ^ 2 := by gcongr
    have h5 : 0 ≤ s * (r * inner ℝ a b) := by positivity
    have h6 : 1 / 2 ≤ s ^ 2 + r ^ 2 := by nlinarith [sq_nonneg (s - r)]
    have h7 : (1 / 2) * (R / 2) ^ 2 ≤ (s ^ 2 + r ^ 2) * (R / 2) ^ 2 := by gcongr
    simp only [conj_trivial]
    nlinarith [sq_nonneg R]
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hseg a (left_mem_segment ℝ a b))
  have h := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := q)
    (fun y _ => hq.differentiable (by simp) y) hseg (left_mem_segment ℝ a b)
    (right_mem_segment ℝ a b)
  refine h.trans ?_
  gcongr
  linarith [norm_sub_le b a]

/-- The oscillation of the pressure on the annulus. -/
theorem profileCut_pressure_osc (h : profileCut_Crit K U p) : ∃ C : ℝ, 0 < C ∧ ∀ R, 0 < R →
    ∀ t < 1, ∀ x, R / 2 ≤ ‖x‖ → ‖x‖ ≤ R → |p t x - p t (R • ee 0)| ≤ C * R⁻¹ ^ 2 := by
  obtain ⟨C₀, hC₀, h₀⟩ := profileCut_pressure h
  refine ⟨256 * C₀, by positivity, fun R hR t ht x hx hx' => ?_⟩
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  have hq := h.slice_p ht
  have hN : ∀ y, R / 4 ≤ ‖y‖ → ‖fderiv ℝ (p t) y‖ ≤ 64 * C₀ * R⁻¹ ^ 3 := fun y hy => by
    rw [← profileCut_norm_gradient]
    refine (h₀ t ht y).1.trans ?_
    have h1 : (√(1 - t) + ‖y‖)⁻¹ ≤ 4 * R⁻¹ :=
      (inv_anti₀ (show 0 < R / 4 by positivity) (by linarith)).trans (le_of_eq (by field_simp))
    calc _ ≤ C₀ * (4 * R⁻¹) ^ 3 := by gcongr
      _ = _ := by ring
  have hee : ∀ (c : ℝ) (i : Fin 3), |c| = R → ‖c • ee i‖ = R := fun c i hc => by
    rw [norm_smul, cutoff_norm_ee, mul_one, Real.norm_eq_abs, hc]
  have hin : ∀ (w : E) (c : ℝ) (i : Fin 3), inner ℝ w (c • ee i) = c * w i := fun w c i => by
    rw [inner_smul_right]
    simp [ee, EuclideanSpace.inner_single_right]
  have h0 : ‖R • ee 0‖ = R := hee R 0 (abs_of_pos hR)
  -- the intermediate point
  obtain ⟨c, hc, hcx⟩ : ∃ c : ℝ, |c| = R ∧ 0 ≤ c * x 1 := by
    rcases le_total 0 (x 1) with hx1 | hx1
    · exact ⟨R, abs_of_pos hR, mul_nonneg hR.le hx1⟩
    · exact ⟨-R, by rw [abs_neg, abs_of_pos hR], by nlinarith⟩
  have h1 : ‖c • ee 1‖ = R := hee c 1 hc
  have s1 := profileCut_pressure_step hq hR hN (a := c • ee 1) (b := x) (by linarith) h1.le hx hx'
    (by rw [real_inner_comm, hin]; exact hcx)
  have s2 := profileCut_pressure_step hq hR hN (a := R • ee 0) (b := c • ee 1) (by linarith) h0.le
    (by linarith) h1.le (by rw [hin]; simp [ee])
  have e : p t x - p t (R • ee 0) = (p t x - p t (c • ee 1)) + (p t (c • ee 1) - p t (R • ee 0)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add s1 s2).trans (le_of_eq ?_))
  field_simp
  norm_num

/-- The cutoff of the pressure at radius `R`. -/
def profileCut_press (R : ℝ) (q : E → ℝ) (x : E) : ℝ :=
  cutoff_zeta R x * (q x - q (R • ee 0))

theorem profileCut_press_contDiffOn
    (hp : ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Iio 1 ×ˢ univ)) (R : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => profileCut_press R (p z.1) z.2) (Iio 1 ×ˢ univ) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × E => cutoff_zeta R z.2) :=
    (cutoff_zeta_contDiff R).comp contDiff_snd
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 (R • ee 0)) (Iio 1 ×ˢ univ) :=
    (profileCut_path hp (R • ee 0)).comp contDiff_fst.contDiffOn fun z hz => hz.1
  exact h1.contDiffOn.mul (hp.sub h2)

theorem profileCut_press_outer {R : ℝ} (hR : 0 < R) (q : E → ℝ) {x : E}
    (hx : 3 / 4 * R ≤ ‖x‖) : profileCut_press R q x = 0 := by
  simp [profileCut_press, cutoff_zeta_outer hR hx]

theorem profileCut_press_tsupport {R : ℝ} (hR : 0 < R) (q : E → ℝ) :
    tsupport (profileCut_press R q) ⊆ closedBall 0 (3 / 4 * R) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra hc
  exact hx (profileCut_press_outer hR q (not_le.1 hc).le)

/-- The gradient of the cutoff pressure on the annulus. -/
theorem profileCut_press_bound (h : profileCut_Crit K U p) : ∃ C : ℝ, 0 < C ∧ ∀ R, 0 < R →
    ∀ t < 1, ∀ x, R / 2 ≤ ‖x‖ → ‖x‖ ≤ R →
      ‖gradient (profileCut_press R (p t)) x‖ ≤ C * R⁻¹ ^ 3 := by
  obtain ⟨C₀, hC₀, h₀⟩ := profileCut_pressure h
  obtain ⟨C₁, hC₁, h₁⟩ := profileCut_pressure_osc h
  obtain ⟨M, hM, hz⟩ := profileCut_zeta_Sc
  refine ⟨8 * C₀ + C₁ * M, by positivity, fun R hR t ht x hx hx' => ?_⟩
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  have hq := h.slice_p ht
  have h2 : HasFDerivAt (fun y => p t y - p t (R • ee 0)) (fderiv ℝ (p t) x) x :=
    (hq.differentiable (by simp) x).hasFDerivAt.sub_const _
  have h3 := ((cutoff_zeta_contDiff R).differentiable (by simp) x).hasFDerivAt.mul h2
  have h4 : fderiv ℝ (profileCut_press R (p t)) x = _ := h3.fderiv
  have e1 : (√(1 - t) + ‖x‖)⁻¹ ≤ 2 * R⁻¹ :=
    (inv_anti₀ (show 0 < R / 2 by positivity) (by linarith)).trans (le_of_eq (by field_simp))
  have hg := (hz R hR x).1 1 (by norm_num)
  rw [norm_iteratedFDeriv_one, add_zero, pow_one] at hg
  rw [profileCut_norm_gradient, h4]
  have b1 : ‖cutoff_zeta R x • fderiv ℝ (p t) x‖ ≤ 8 * C₀ * R⁻¹ ^ 3 := by
    rw [norm_smul, ← profileCut_norm_gradient]
    calc _ ≤ 1 * (C₀ * (2 * R⁻¹) ^ 3) := by
          gcongr
          · exact cutoff_zeta_abs_le R x
          · exact ((h₀ t ht x).1).trans (by gcongr)
      _ = _ := by ring
  have b2 : ‖(p t x - p t (R • ee 0)) • fderiv ℝ (cutoff_zeta R) x‖ ≤ C₁ * M * R⁻¹ ^ 3 := by
    rw [norm_smul]
    calc _ ≤ C₁ * R⁻¹ ^ 2 * (M * R⁻¹) := by gcongr; exact h₁ R hR t ht x hx hx'
      _ = _ := by ring
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  ring

end Crit

end ClosedNS.Flat
