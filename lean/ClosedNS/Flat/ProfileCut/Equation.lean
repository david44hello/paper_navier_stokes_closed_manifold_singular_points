-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Inputs
public import ClosedNS.Flat.Cutoff

/-!
# The equation of the profile in the original variables, and the second derivatives

The field `U(t,x) = (1-t)^(-1/2) W(-log(1-t), x/√(1-t))` and the pressure
`(1-t)^(-1) q(-log(1-t), x/√(1-t))` solve the Navier-Stokes equations for `t < 1`. The interior
estimate in backward cylinders of radius `d/4`, `d = √(1-t) + |x|`, bounds the second derivatives.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

/-! ### Small facts on gradients and second derivatives -/

theorem profileCut_gradient_apply (f : E → ℝ) (x : E) (i : Fin 3) :
    gradient f x i = fderiv ℝ f x (ee i) := by
  have h : inner ℝ (gradient f x) (ee i) = fderiv ℝ f x (ee i) :=
    InnerProductSpace.toDual_symm_apply
  have h' : ∀ w : E, inner ℝ w (ee i) = w i := fun w => by
    simp [ee, EuclideanSpace.inner_single_right]
  rw [← h', h]

theorem profileCut_norm_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (x : E) : ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

/-- The derivative of a function after a scaling of the variable. -/
theorem profileCut_hasFDerivAt_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} (hu : ContDiff ℝ ∞ u) (x : E) (l : ℝ) :
    HasFDerivAt (fun y : E => u (l • y)) (l • fderiv ℝ u (l • x)) x := by
  have h1 : HasFDerivAt (fun y : E => l • y) (l • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul l
  have h2 : HasFDerivAt u (fderiv ℝ u (l • x)) (l • x) :=
    (hu.differentiable (by simp) _).hasFDerivAt
  refine (h2.comp x h1).congr_fderiv ?_
  ext v : 1
  simp

/-- A slice of a function that is smooth in time and space. -/
theorem profileCut_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ → E → F}
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E => a z.1 z.2) (Iio 1 ×ˢ univ)) {t : ℝ} (ht : t < 1) :
    ContDiff ℝ ∞ (a t) :=
  contDiffOn_univ.1 (ha.comp (contDiff_prodMk_right t).contDiffOn fun x _ => ⟨ht, mem_univ x⟩)

/-- The path at a fixed point of a function that is smooth in time and space. -/
theorem profileCut_path {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ → E → F}
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E => a z.1 z.2) (Iio 1 ×ˢ univ)) (x : E) :
    ContDiffOn ℝ ∞ (fun t => a t x) (Iio 1) :=
  ha.comp (contDiff_prodMk_left x).contDiffOn fun _ ht => ⟨ht, mem_univ x⟩

theorem profileCut_path_differentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ → E → F}
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E => a z.1 z.2) (Iio 1 ×ˢ univ)) (x : E) {t : ℝ}
    (ht : t < 1) : DifferentiableAt ℝ (fun t => a t x) t :=
  ((profileCut_path ha x).contDiffAt (isOpen_Iio.mem_nhds ht)).differentiableAt (by simp)

/-! ### The equation -/

/-- The pressure of a profile in the original variables. -/
def profileCut_pr (P : Profile) (t : ℝ) (x : E) : ℝ :=
  (√(1 - t))⁻¹ ^ 2 * P.q (-Real.log (1 - t)) ((√(1 - t))⁻¹ • x)

theorem profileCut_pr_smooth (P : Profile) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => profileCut_pr P z.1 z.2) (Iio 1 ×ˢ univ) := by
  have h0 : ContDiffOn ℝ ∞ (fun z : ℝ × E => 1 - z.1) (Iio 1 ×ˢ univ) := by fun_prop
  have hpos : ∀ z ∈ (Iio (1 : ℝ) ×ˢ (univ : Set E)), 0 < 1 - z.1 := fun z hz =>
    sub_pos.2 hz.1
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × E => (√(1 - z.1))⁻¹) (Iio 1 ×ˢ univ) :=
    (h0.sqrt fun z hz => (hpos z hz).ne').inv fun z hz =>
      (Real.sqrt_pos.2 (hpos z hz)).ne'
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × E => -Real.log (1 - z.1)) (Iio 1 ×ˢ univ) :=
    (h0.log fun z hz => (hpos z hz).ne').neg
  exact (h1.pow 2).mul
    (P.smooth_q.comp_contDiffOn (h2.prodMk (h1.smul contDiff_snd.contDiffOn)))

/-- The derivative of a function of two variables along a curve. -/
theorem profileCut_hasDerivAt_curve {W : ℝ → E → E}
    (hW : ContDiff ℝ ∞ (fun z : ℝ × E => W z.1 z.2)) {σ : ℝ → ℝ} {y : ℝ → E} {t σ' : ℝ} {y' : E}
    (hσ : HasDerivAt σ σ' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => W (σ s) (y s))
      (σ' • deriv (fun s => W s (y t)) (σ t) + fderiv ℝ (W (σ t)) (y t) y') t := by
  set L := fderiv ℝ (fun z : ℝ × E => W z.1 z.2) (σ t, y t) with hL
  have hd : HasFDerivAt (fun z : ℝ × E => W z.1 z.2) L (σ t, y t) :=
    (hW.differentiable (by simp) _).hasFDerivAt
  have h1 : deriv (fun s => W s (y t)) (σ t) = L (1, 0) := by
    have h : HasDerivAt (fun s : ℝ => (s, y t)) ((1 : ℝ), (0 : E)) (σ t) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    exact (hd.comp_hasDerivAt (σ t) h).deriv
  have h2 : fderiv ℝ (W (σ t)) (y t) y' = L (0, y') := by
    have h : HasFDerivAt (fun z : E => (σ t, z)) (ContinuousLinearMap.inr ℝ ℝ E) (y t) :=
      hasFDerivAt_prodMk_right _ _
    have h3 : HasFDerivAt (W (σ t)) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) (y t) :=
      hd.comp (y t) h
    rw [h3.fderiv]
    simp
  have h3 := hd.comp_hasDerivAt t (hσ.prodMk hy)
  refine h3.congr_deriv ?_
  rw [h1, h2, ← map_smul, ← map_add]
  simp

theorem profileCut_hasDerivAt_scale {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s => (√(1 - s))⁻¹) ((1 / 2 : ℝ) * (√(1 - t))⁻¹ ^ 3) t := by
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h2 := (h1.sqrt (by linarith)).inv hs.ne'
  refine h2.congr_deriv ?_
  field_simp

theorem profileCut_hasDerivAt_log {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s => -Real.log (1 - s)) ((√(1 - t))⁻¹ ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  refine (h1.log (by linarith)).neg.congr_deriv ?_
  rw [inv_pow, Real.sq_sqrt (by linarith)]
  ring

/-- The field of a profile solves the Navier-Stokes equations before time one. -/
theorem profileCut_equation (P : Profile) {t : ℝ} (ht : t < 1) (x : E) :
    deriv (fun s => P.U s x) t - lap (P.U t) x + adv (P.U t) (P.U t) x
      + gradient (profileCut_pr P t) x = 0 := by
  set l := (√(1 - t))⁻¹ with hl
  set σ := -Real.log (1 - t) with hσ
  have hW := cutoff_profile_slice P σ
  have hq : ContDiff ℝ ∞ (P.q σ) := P.smooth_q.comp (contDiff_prodMk_right σ)
  have htime : deriv (fun s => P.U s x) t = l ^ 3 • (deriv (fun s => P.W s (l • x)) σ
      + (1 / 2 : ℝ) • P.W σ (l • x) + (1 / 2 : ℝ) • fderiv ℝ (P.W σ) (l • x) (l • x)) := by
    have h1 := profileCut_hasDerivAt_curve P.smooth_W (profileCut_hasDerivAt_log ht)
      ((profileCut_hasDerivAt_scale ht).smul_const x)
    have h2 := (profileCut_hasDerivAt_scale ht).smul h1
    have h3 : deriv (fun s => P.U s x) t = _ := h2.deriv
    rw [h3]
    simp only [← hl, ← hσ, map_smul]
    module
  have hlap : lap (P.U t) x = l ^ 3 • lap (P.W σ) (l • x) := by
    simp only [lap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg : ContDiff ℝ ∞ (fun y => fderiv ℝ (P.W σ) y (ee i)) :=
      (hW.fderiv_right (by simp)).clm_apply contDiff_const
    have h1 : (fun y => fderiv ℝ (P.U t) y (ee i))
        = fun y => l ^ 2 • (fun y => fderiv ℝ (P.W σ) y (ee i)) (l • y) := by
      funext y
      rw [cutoff_fderiv_U]
      rfl
    have h2 := ((profileCut_hasFDerivAt_scale hg x l).const_smul (l ^ 2)).fderiv
    rw [h1]
    refine (congrArg (fun L : E →L[ℝ] E => L (ee i)) h2).trans ?_
    show l ^ 2 • l • fderiv ℝ (fun y => fderiv ℝ (P.W σ) y (ee i)) (l • x) (ee i) = _
    module
  have hadv : adv (P.U t) (P.U t) x = l ^ 3 • adv (P.W σ) (P.W σ) (l • x) := by
    simp only [adv]
    rw [cutoff_fderiv_U]
    show l ^ 2 • fderiv ℝ (P.W σ) (l • x) (l • P.W σ (l • x)) = _
    rw [map_smul]
    module
  have hgrad : gradient (profileCut_pr P t) x = l ^ 3 • gradient (P.q σ) (l • x) := by
    ext i
    have h2 := ((profileCut_hasFDerivAt_scale hq x l).const_mul (l ^ 2)).fderiv
    have h3 : fderiv ℝ (profileCut_pr P t) x = _ := h2
    rw [PiLp.smul_apply, profileCut_gradient_apply, profileCut_gradient_apply, h3]
    show l ^ 2 * (l * fderiv ℝ (P.q σ) (l • x) (ee i)) = l ^ 3 * _
    ring
  have hm := P.momentum σ (l • x)
  have h := congrArg (fun v : E => l ^ 3 • v) hm
  simp only [smul_zero] at h
  rw [htime, hlap, hadv, hgrad]
  refine Eq.trans ?_ h
  module

/-! ### Second derivatives -/

/-- The second derivatives of the field of a profile, from the interior estimate. -/
theorem profileCut_bound_two (hPV : PineauVicol_9_1) (P : Profile) : ∃ C : ℝ, 0 < C ∧
    ∀ t < 1, ∀ x, ‖iteratedFDeriv ℝ 2 (P.U t) x‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 3 := by
  obtain ⟨C, hC, hb⟩ := profile_bound P
  obtain ⟨hsm, hdiv⟩ := profile_smooth P
  obtain ⟨D, hD⟩ := interiorEstimate_of_pineauVicol hPV 2 (1 / 2) (2 * C) (by norm_num)
    (by norm_num) (by positivity)
  refine ⟨64 * |D| + 1, by positivity, fun t ht x => ?_⟩
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hs2 : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  set s := √(1 - t) with hsdef
  set d := s + ‖x‖ with hd
  have hd0 : 0 < d := by positivity
  set r := d / 4 with hr
  have hr0 : 0 < r := by positivity
  -- the top of the cylinder
  set t₀ := t + min (r ^ 2 / 8) ((1 - t) / 2) with ht₀
  have hm0 : 0 < min (r ^ 2 / 8) ((1 - t) / 2) := lt_min (by positivity) (by linarith)
  have hm1 : min (r ^ 2 / 8) ((1 - t) / 2) ≤ r ^ 2 / 8 := min_le_left _ _
  have hm2 : min (r ^ 2 / 8) ((1 - t) / 2) ≤ (1 - t) / 2 := min_le_right _ _
  have hlt : ∀ τ ∈ Ioo (t₀ - r ^ 2) t₀, τ < 1 := fun τ hτ => by
    have := hτ.2
    linarith
  have hsub : Ioo (t₀ - r ^ 2) t₀ ×ˢ ball x r ⊆ Iio 1 ×ˢ (univ : Set E) := fun z hz =>
    ⟨hlt z.1 hz.1, mem_univ _⟩
  have key := hD r t₀ x P.U (profileCut_pr P) hr0 (hsm.mono hsub)
    ((profileCut_pr_smooth P).mono hsub) ?_ (fun τ hτ y _ => hdiv τ (hlt τ hτ) y) ?_ t ?_ x
    (mem_ball_self (by positivity))
  · refine key.trans ?_
    have h1 : r⁻¹ ^ (2 + 1) = 64 * d⁻¹ ^ 3 := by
      rw [hr, show (d / 4)⁻¹ = 4 * d⁻¹ by field_simp]; ring
    rw [h1]
    have h2 : 0 ≤ d⁻¹ ^ 3 := by positivity
    nlinarith [le_abs_self D]
  · intro τ hτ y _
    have h := profileCut_equation P (hlt τ hτ) y
    rw [← h]
    abel
  · intro τ hτ y hy
    refine (hb τ (hlt τ hτ) y).1.trans ?_
    rw [show 2 * C / r = C * (2 / r) by ring]
    have hτ1 := hlt τ hτ
    have hq0 : 0 < √(1 - τ) := Real.sqrt_pos.2 (by linarith)
    have hle : r / 2 ≤ √(1 - τ) + ‖y‖ := by
      rw [mem_ball, dist_eq_norm] at hy
      have hxy : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
        have := norm_sub_norm_le x y
        rw [norm_sub_rev] at this
        linarith
      rcases le_total (d / 2) ‖x‖ with h | h
      · linarith
      · have h1 : d / 2 ≤ s := by linarith
        have h2 : r / 2 ≤ √(1 - τ) := by
          refine Real.le_sqrt_of_sq_le ?_
          have h3 : 1 - τ ≥ (1 - t) / 2 := by have := hτ.2; linarith
          have h4 : (d / 2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          rw [hs2] at h4
          have h5 : (r / 2) ^ 2 = (d / 2) ^ 2 / 16 := by rw [hr]; ring
          nlinarith [sq_nonneg (d / 2)]
        linarith [norm_nonneg y]
    gcongr
    calc (√(1 - τ) + ‖y‖)⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) hle
      _ = 2 / r := by field_simp
  · constructor
    · have : ((1 - 1 / 2) * r) ^ 2 = r ^ 2 / 4 := by ring
      rw [this]
      have : 0 < r ^ 2 := by positivity
      linarith
    · linarith

/-! ### Fields with the critical bounds -/

/-- A smooth solenoidal solution before time one, with pressure `p`, for which the field and its
first two derivatives have the critical bounds. -/
structure profileCut_Crit (K : ℝ) (U : ℝ → E → E) (p : ℝ → E → ℝ) : Prop where
  pos : 0 < K
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × E => U z.1 z.2) (Iio 1 ×ˢ univ)
  smooth_p : ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Iio 1 ×ˢ univ)
  div_free : ∀ t < 1, ∀ x, divg (U t) x = 0
  eq : ∀ t < 1, ∀ x,
    deriv (fun s => U s x) t - lap (U t) x + adv (U t) (U t) x + gradient (p t) x = 0
  bound : ∀ t < 1, ∀ x, ∀ n ≤ 2,
    ‖iteratedFDeriv ℝ n (U t) x‖ ≤ K * (√(1 - t) + ‖x‖)⁻¹ ^ (n + 1)

/-- The field of a profile has the critical bounds. -/
theorem profileCut_exists_crit (hPV : PineauVicol_9_1) (P : Profile) :
    ∃ K : ℝ, profileCut_Crit K P.U (profileCut_pr P) := by
  obtain ⟨C, hC, hb⟩ := profile_bound P
  obtain ⟨hsm, hdiv⟩ := profile_smooth P
  obtain ⟨D, hD, h2⟩ := profileCut_bound_two hPV P
  refine ⟨3 * C + D, by positivity, hsm, profileCut_pr_smooth P, hdiv,
    fun t ht x => profileCut_equation P ht x, fun t ht x n hn => ?_⟩
  have hd : 0 ≤ (√(1 - t) + ‖x‖)⁻¹ := by positivity
  interval_cases n
  · rw [norm_iteratedFDeriv_zero, zero_add, pow_one]
    refine (hb t ht x).1.trans ?_
    gcongr
    linarith
  · rw [norm_iteratedFDeriv_one]
    refine (cutoff_le_grad _ _).trans ?_
    have h := (hb t ht x).2
    calc 3 * ‖grad (P.U t) x‖ ≤ 3 * (C * (√(1 - t) + ‖x‖)⁻¹ ^ 2) := by gcongr
      _ = 3 * C * (√(1 - t) + ‖x‖)⁻¹ ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · refine (h2 t ht x).trans ?_
    gcongr
    linarith

end ClosedNS.Flat
