-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.FlatBound

/-!
# All bounds of the localized flat field in one statement

For a smooth source in the ball of radius `R` the localized field, its derivatives, its time
derivative and its residual are bounded by the norm of the source in `L^{3/2}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace ClosedNS.Flat

/-- The bounds of the localized field of a source `f` in the ball of radius `R`, where `A` is the
vector potential and `N` is the norm of the source. The constant `C` belongs to the bounds that do
not depend on the radius. -/
structure pulse_IsFlat (C CR R : ℝ) (f : E → E) (A : ℝ → E → E) (N : ℝ) : Prop where
  b_grad : ∀ s ∈ Ioc (0 : ℝ) 1,
    pulse_n (3 * R) (grad (pulse_V (A s) 0 R)) ≤ C * s ^ (-(3 / 4) : ℝ) * N
  b_zero : ∀ s ∈ Ioc (0 : ℝ) 1,
    pulse_n (3 * R) (pulse_V (A s) 0 R) ≤ CR * s ^ (-(3 / 4) : ℝ) * N
  b_two : ∀ s ∈ Ioc (0 : ℝ) 1,
    pulse_n (3 * R) (iteratedFDeriv ℝ 2 (pulse_V (A s) 0 R)) ≤ CR * s ^ (-(5 / 4) : ℝ) * N
  b_time : ∀ s ∈ Ioc (0 : ℝ) 1,
    pulse_n (3 * R) (pulse_Vt A 0 R s) ≤ CR * s ^ (-(5 / 4) : ℝ) * N
  b_lap : ∀ s ∈ Ioc (0 : ℝ) 1, pulse_n (3 * R) (lap (A s)) ≤ C * s ^ (-(3 / 4) : ℝ) * N
  b_res : ∀ s ∈ Icc (0 : ℝ) 1, pulse_n (3 * R) (fun x => pulse_Vt A 0 R s x
    - lap (pulse_V (A s) 0 R) x) ≤ C * R ^ (-(5 / 2) : ℝ) * N
  b_init : ∃ q : E → ℝ, ContDiff ℝ ∞ q ∧ pulse_n (3 * R) (fun x => pulse_V (A 0) 0 R x - f x
    - heatPot_gradS (fun z => pulse_chi 0 R z • q z) x) ≤ C * R ^ (-(1 / 2) : ℝ) * N

theorem pulse_half_pow {t : ℝ} (ht : 0 < t) :
    (t / 2) ^ (-(1 / 2) : ℝ) * (t / 2) ^ (-(3 / 4) : ℝ) ≤ 4 * t ^ (-(5 / 4) : ℝ) := by
  have h3 : (2 : ℝ)⁻¹ ^ (-(5 / 4) : ℝ) ≤ 4 := by
    rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    calc (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  rw [← Real.rpow_add (half_pos ht), show (-(1 / 2) + -(3 / 4) : ℝ) = -(5 / 4) by norm_num,
    div_eq_inv_mul, Real.mul_rpow (by norm_num) ht.le]
  gcongr

section Flow

variable {CS : ℝ} {vel : L2G →L[ℝ] L6} {S' : ℝ → Xs univ →L[ℝ] Xs univ}
  {N' : ℝ → L2 →L[ℝ] Xs univ} {K' : ℝ → L32 →L[ℝ] Xs univ}

theorem pulse_CS_nonneg (h' : IsStokesFlow CS univ vel S' N' K') : 0 ≤ CS := by
  simpa using (norm_nonneg (K' 1)).trans (h'.K_norm 1 one_pos)

/-- The heat flow of the curl of the source. -/
theorem pulse_heat_bound (hvel : IsVelocityMap vel) (h' : IsStokesFlow CS univ vel S' N' K')
    {CA : ℝ} (hCA : 0 < CA) {R : ℝ} (hR : 0 < R) (φ : pulse_F 0 R)
    (hA : IsHeatPotential CA φ.1 (pulse_pot φ.1)) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖bridge_cls (heat t (curl φ.1))‖
      ≤ 3 * ‖pulse_curlL‖ * CS * t ^ (-(3 / 4) : ℝ) * ‖pulse_toLp 0 R φ‖ := by
  have hc := pulse_curl_field φ.2.1 φ.2.2.1
  have hcoe := bridge_cls_coe ((bridge_heat_facts hc ht.1.le).2.1 2 (by simp))
  have h1 : ‖bridge_cls (heat t (curl φ.1))‖
      ≤ (3 * ‖pulse_curlL‖) * ‖(K' t (pulse_toLp 0 R φ) : L2G)‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hcoe, pulse_K_eq hvel h' hCA hR φ hA ht] with x e1 e2
    rw [e1, e2, ← pulse_pot_curl_curl φ.2.1 φ.2.2.1 ht.1.le, pulse_curl_eq]
    refine (pulse_curlL.le_opNorm _).trans ?_
    calc _ ≤ ‖pulse_curlL‖ * (3 * ‖grad (curl (pulse_pot φ.1 t)) x‖) := by
          gcongr; exact flow_norm_fderiv_le _ x
      _ = _ := by ring
  have h2 : ‖(K' t (pulse_toLp 0 R φ) : L2G)‖ ≤ CS * t ^ (-(3 / 4) : ℝ) * ‖pulse_toLp 0 R φ‖ :=
    ((K' t).le_opNorm _).trans (by gcongr; exact h'.K_norm t ht.1)
  calc _ ≤ (3 * ‖pulse_curlL‖) * (CS * t ^ (-(3 / 4) : ℝ) * ‖pulse_toLp 0 R φ‖) :=
        h1.trans (by gcongr)
    _ = _ := by ring

/-- The localized field as an element of the energy space of three-space. -/
theorem pulse_grad_bound (h' : IsStokesFlow CS univ vel S' N' K') {CA : ℝ} (hCA : 0 < CA) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ φ : pulse_F 0 R, IsHeatPotential CA φ.1 (pulse_pot φ.1) →
      ∀ t ∈ Ioc (0 : ℝ) 1, ‖pulse_cls univ (pulse_V (pulse_pot φ.1 t) 0 R)‖
        ≤ C * t ^ (-(3 / 4) : ℝ) * ‖pulse_toLp 0 R φ‖ := by
  obtain ⟨C, hC, hbd⟩ := pulse_bounds hCA
  have hCS := pulse_CS_nonneg h'
  refine ⟨C + CS, by positivity, fun R hR φ hA t ht => ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 := (hbd h' hR (subset_univ _)).1 φ hA t ht _
    (pulse_cls_coe (pulse_V_test (hA.smooth t ht.1.le) hR0 (subset_univ (closedBall (0 : E) _))))
  have h2 : ‖K' t (pulse_toLp 0 R φ)‖ ≤ CS * t ^ (-(3 / 4) : ℝ) * ‖pulse_toLp 0 R φ‖ :=
    ((K' t).le_opNorm _).trans (by gcongr; exact h'.K_norm t ht.1)
  have p1 : R ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  have p2 : t ^ (-(1 / 2) : ℝ) ≤ t ^ (-(3 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num)
  have p3 : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ht.1.le _
  set F := ‖pulse_toLp 0 R φ‖
  have hF : 0 ≤ F := norm_nonneg _
  have h3 : C * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) * F ≤ C * 1 * t ^ (-(3 / 4) : ℝ) * F := by
    gcongr
  have h4 := norm_add_le (pulse_cls univ (pulse_V (pulse_pot φ.1 t) 0 R) - K' t (pulse_toLp 0 R φ))
    (K' t (pulse_toLp 0 R φ))
  rw [sub_add_cancel] at h4
  linarith

/-- The cutoff ball is inside the ball of radius `3R`. -/
theorem pulse_sub_ball {R : ℝ} (hR : 0 < R) : closedBall (0 : E) (5 / 2 * R) ⊆ ball 0 (3 * R) :=
  closedBall_subset_ball (by linarith)

theorem pulse_Vt_cont {CA : ℝ} {f : E → E} {A : ℝ → E → E} (hA : IsHeatPotential CA f A) (R s : ℝ) :
    Continuous (pulse_Vt A 0 R s) :=
  (pulse_contDiff_curl (pulse_contDiff_smul (pulse_chi_smooth 0 R)
    (pulse_contDiff_lap (pulse_B_smooth hA s)))).continuous

/-- The Laplacian of the potential and its gradient. -/
theorem pulse_lap_bound (hvel : IsVelocityMap vel) (h' : IsStokesFlow CS univ vel S' N' K')
    {CA : ℝ} (hCA : 0 < CA) (hP : ∀ f : E → E, ContDiff ℝ ∞ f → HasCompactSupport f →
      IsHeatPotential CA f (pulse_pot f)) {R : ℝ} (hR : 0 < R) (φ : pulse_F 0 R) (r : ℝ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    pulse_n r (lap (pulse_pot φ.1 s))
        ≤ 3 * ‖pulse_curlL‖ * CS * s ^ (-(3 / 4) : ℝ) * ‖pulse_toLp 0 R φ‖ ∧
      pulse_n r (grad (lap (pulse_pot φ.1 s)))
        ≤ 4 * (3 * ‖pulse_curlL‖ * CS) * s ^ (-(5 / 4) : ℝ) * ‖pulse_toLp 0 R φ‖ := by
  have hct := pulse_curl_field φ.2.1 φ.2.2.1
  have hA := hP φ.1 φ.2.1 φ.2.2.1
  have hfacts := bridge_heat_facts hct hs.1.le
  have hl := pulse_pot_lap φ.2.1 φ.2.2.1 hs.1.le
  have hCS := pulse_CS_nonneg h'
  constructor
  · have e1 : pulse_n r (lap (pulse_pot φ.1 s)) = pulse_n r (heat s (curl φ.1)) := by
      rw [hl]; simp [pulse_n]
    rw [e1]
    exact (pulse_n_le_norm (bridge_cls_coe (hfacts.2.1 2 (by simp)))).trans
      (pulse_heat_bound hvel h' hCA hR φ hA hs)
  · have e1 : pulse_n r (grad (lap (pulse_pot φ.1 s))) = pulse_n r (grad (heat s (curl φ.1))) := by
      rw [hl]
      simp only [pulse_n, pulse_grad_eq, fderiv_fun_neg, map_neg, norm_neg]
    rw [e1]
    refine (pulse_n_le_norm (bridge_cls_coe hfacts.2.2.1)).trans ?_
    refine (pulse_heat_grad h' hct hCA.le (hP _ hct.smooth hct.compact) hs.1).trans ?_
    have hs2 : s / 2 ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hs.1, by linarith [hs.1, hs.2]⟩
    have e2 := pulse_heat_bound hvel h' hCA hR φ hA hs2
    have e3 := pulse_half_pow hs.1
    have e4 : 0 ≤ (s / 2) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hs2.1.le _
    have e5 : 0 ≤ 3 * ‖pulse_curlL‖ * CS := by
      have := norm_nonneg pulse_curlL
      positivity
    have e6 := norm_nonneg (pulse_toLp 0 R φ)
    generalize 3 * ‖pulse_curlL‖ * CS = H at e2 e5 ⊢
    generalize ‖pulse_toLp 0 R φ‖ = F at e2 e6 ⊢
    calc _ ≤ (s / 2) ^ (-(1 / 2) : ℝ) * (H * (s / 2) ^ (-(3 / 4) : ℝ) * F) :=
          mul_le_mul_of_nonneg_left e2 e4
      _ = H * ((s / 2) ^ (-(1 / 2) : ℝ) * (s / 2) ^ (-(3 / 4) : ℝ)) * F := by ring
      _ ≤ H * (4 * s ^ (-(5 / 4) : ℝ)) * F := by gcongr
      _ = _ := by ring

/-- The time derivative of the localized field. -/
theorem pulse_time_bound (hvel : IsVelocityMap vel) (h' : IsStokesFlow CS univ vel S' N' K')
    {CA : ℝ} (hCA : 0 < CA) (hP : ∀ f : E → E, ContDiff ℝ ∞ f → HasCompactSupport f →
      IsHeatPotential CA f (pulse_pot f)) {R : ℝ} (hR : 0 < R) : ∃ T : ℝ, 0 ≤ T ∧
    ∀ (φ : pulse_F 0 R), ∀ s ∈ Ioc (0 : ℝ) 1, pulse_n (3 * R) (pulse_Vt (pulse_pot φ.1) 0 R s)
      ≤ T * s ^ (-(5 / 4) : ℝ) * ‖pulse_toLp 0 R φ‖ := by
  obtain ⟨B, hB, hχ⟩ := pulse_chi_deriv hR
  have hCS := pulse_CS_nonneg h'
  have hL0 := norm_nonneg pulse_curlL
  refine ⟨‖pulse_curlL‖ * (3 + B) * (5 * (3 * ‖pulse_curlL‖ * CS)), by positivity,
    fun φ s hs => ?_⟩
  have hA := hP φ.1 φ.2.1 φ.2.2.1
  have hl := pulse_contDiff_lap (hA.smooth s hs.1.le)
  have e1 := pulse_n_le₂ (r := 3 * R) (f := pulse_Vt (pulse_pot φ.1) 0 R s)
    (g := grad (lap (pulse_pot φ.1 s))) (h := lap (pulse_pot φ.1 s))
    (pulse_Vt_cont hA R s).continuousOn (pulse_contDiff_grad hl).continuous.continuousOn
    hl.continuous.continuousOn (a := ‖pulse_curlL‖ * (3 + B)) (by positivity) fun y _ => by
      rw [pulse_Vt, pulse_B_eq _ hs.1.le]
      exact pulse_curl_cut hχ hl y
  obtain ⟨e2, e3⟩ := pulse_lap_bound hvel h' hCA hP hR φ (3 * R) hs
  have hpow : s ^ (-(3 / 4) : ℝ) ≤ s ^ (-(5 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by norm_num)
  have e5 : 0 ≤ 3 * ‖pulse_curlL‖ * CS := by positivity
  have e6 := norm_nonneg (pulse_toLp 0 R φ)
  generalize 3 * ‖pulse_curlL‖ * CS = H at e2 e3 e5 ⊢
  generalize ‖pulse_toLp 0 R φ‖ = F at e2 e3 e6 ⊢
  have e4 : H * s ^ (-(3 / 4) : ℝ) * F ≤ H * s ^ (-(5 / 4) : ℝ) * F := by gcongr
  calc _ ≤ ‖pulse_curlL‖ * (3 + B) * (4 * H * s ^ (-(5 / 4) : ℝ) * F
        + H * s ^ (-(5 / 4) : ℝ) * F) :=
        e1.trans (mul_le_mul_of_nonneg_left (add_le_add e3 (e2.trans e4)) (by positivity))
    _ = _ := by ring

theorem pulse_pow_one {R a : ℝ} (hR : 0 < R) : R ^ (a - 1) * R = R ^ a := by
  nth_rewrite 2 [← Real.rpow_one R]
  rw [← Real.rpow_add hR, sub_add_cancel]

/-- The residual of the flat heat equation. -/
theorem pulse_res_bound {CA : ℝ} (hCA : 0 < CA) (hP : ∀ f : E → E, ContDiff ℝ ∞ f →
    HasCompactSupport f → IsHeatPotential CA f (pulse_pot f)) : ∃ C : ℝ, 0 < C ∧
    ∀ R : ℝ, 0 < R → ∀ (φ : pulse_F 0 R), ∀ s ∈ Icc (0 : ℝ) 1,
      pulse_n (3 * R) (fun x => pulse_Vt (pulse_pot φ.1) 0 R s x
        - lap (pulse_V (pulse_pot φ.1 s) 0 R) x)
        ≤ C * R ^ (-(5 / 2) : ℝ) * ‖pulse_toLp 0 R φ‖ := by
  obtain ⟨C₂, hC₂, herr⟩ := pulse_errors
  obtain ⟨c, hc, hhol⟩ := pulse_holder
  refine ⟨C₂ * CA * c, by positivity, fun R hR φ s hs => ?_⟩
  have hA := hP φ.1 φ.2.1 φ.2.2.1
  have hAs := hA.smooth s hs.1
  have hI0 : 0 ≤ ∫ z, ‖φ.1 z‖ := integral_nonneg fun _ => norm_nonneg _
  have e1 := (herr (pulse_pot φ.1 s) 0 R (CA * ∫ z, ‖φ.1 z‖) hAs hR (by positivity)
    fun x hx => pulse_pot_dec hA hR (φ.2.2.2.trans ball_subset_closedBall) hs.1 hx).2.2
  have e2 := pulse_n_of_eLpNorm (r := 3 * R) (((pulse_contDiff_curl (pulse_contDiff_smul
    (pulse_chi_smooth 0 R) (pulse_contDiff_lap hAs))).sub (pulse_contDiff_lap
      (pulse_V_smooth hAs 0 R))).continuous.aestronglyMeasurable) (by positivity) e1
  have e3 : R ^ (-(7 / 2) : ℝ) * R = R ^ (-(5 / 2) : ℝ) := by
    have h := pulse_pow_one (a := (-(5 / 2) : ℝ)) hR
    norm_num at h ⊢
    exact h
  have e4 := hhol 0 R φ hR
  rw [show pulse_Vt (pulse_pot φ.1) 0 R s = curl fun x => pulse_chi 0 R x • lap (pulse_pot φ.1 s) x
    by rw [pulse_Vt, pulse_B_eq _ hs.1]]
  generalize ‖pulse_toLp 0 R φ‖ = F at e4 ⊢
  calc _ ≤ C₂ * R ^ (-(7 / 2) : ℝ) * (CA * ∫ z, ‖φ.1 z‖) := e2
    _ ≤ C₂ * R ^ (-(7 / 2) : ℝ) * (CA * (c * R * F)) := by gcongr
    _ = C₂ * CA * c * (R ^ (-(7 / 2) : ℝ) * R) * F := by ring
    _ = _ := by rw [e3]

/-- The source and the field at time zero. -/
theorem pulse_init_bound {CA : ℝ} (hCA : 0 < CA) (hP : ∀ f : E → E, ContDiff ℝ ∞ f →
    HasCompactSupport f → IsHeatPotential CA f (pulse_pot f)) : ∃ C : ℝ, 0 < C ∧
    ∀ R : ℝ, 0 < R → ∀ (φ : pulse_F 0 R), ∃ q : E → ℝ, ContDiff ℝ ∞ q ∧
      pulse_n (3 * R) (fun x => pulse_V (pulse_pot φ.1 0) 0 R x - φ.1 x
        - heatPot_gradS (fun z => pulse_chi 0 R z • q z) x)
        ≤ C * R ^ (-(1 / 2) : ℝ) * ‖pulse_toLp 0 R φ‖ := by
  obtain ⟨C₃, hC₃, hinit⟩ := pulse_init
  obtain ⟨c, hc, hhol⟩ := pulse_holder
  refine ⟨C₃ * (CA + 1) * c, by positivity, fun R hR φ => ?_⟩
  obtain ⟨q, hq, hb⟩ := hinit hCA.le φ.2.1 φ.2.2.1 (hP φ.1 φ.2.1 φ.2.2.1) hR
    (φ.2.2.2.trans ball_subset_closedBall)
  refine ⟨q, hq, (hb (3 * R)).trans ?_⟩
  have e3 : R ^ (-(3 / 2) : ℝ) * R = R ^ (-(1 / 2) : ℝ) := by
    have h := pulse_pow_one (a := (-(1 / 2) : ℝ)) hR
    norm_num at h ⊢
    exact h
  have e4 := hhol 0 R φ hR
  generalize ‖pulse_toLp 0 R φ‖ = F at e4 ⊢
  calc _ ≤ C₃ * R ^ (-(3 / 2) : ℝ) * ((CA + 1) * (c * R * F)) := by gcongr
    _ = C₃ * (CA + 1) * c * (R ^ (-(3 / 2) : ℝ) * R) * F := by ring
    _ = _ := by rw [e3]

/-- The localized field is a test field of three-space. -/
theorem pulse_V_univ {u : E → E} (hu : ContDiff ℝ ∞ u) {R : ℝ} (hR : 0 < R) :
    IsTestField univ (pulse_V u 0 R) := pulse_V_test hu hR (subset_univ _)

/-- The second derivatives, from the time derivative and the residual. -/
theorem pulse_second_bound {CA : ℝ} {f : E → E} {A : ℝ → E → E} (hA : IsHeatPotential CA f A)
    {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) :
    pulse_n (3 * R) (iteratedFDeriv ℝ 2 (pulse_V (A s) 0 R))
      ≤ 9 * (pulse_n (3 * R) (pulse_Vt A 0 R s)
        + pulse_n (3 * R) (fun x => pulse_Vt A 0 R s x - lap (pulse_V (A s) 0 R) x)) := by
  have hAs := hA.smooth s hs
  have hV := pulse_V_smooth hAs 0 R
  have hlc := (pulse_contDiff_lap hV).continuous
  have hc := pulse_Vt_cont hA R s
  have e1 := pulse_two_n hV (pulse_V_univ hAs hR).compact (r := 3 * R) fun x hx =>
    pulse_lap_off hV fun h => hx (pulse_sub_ball hR (pulse_V_support _ hR h))
  have e2 := pulse_n_le₂ (r := 3 * R) (f := lap (pulse_V (A s) 0 R)) (g := pulse_Vt A 0 R s)
    (h := fun x => pulse_Vt A 0 R s x - lap (pulse_V (A s) 0 R) x) hlc.continuousOn
    hc.continuousOn (hc.sub hlc).continuousOn zero_le_one fun y _ => by
      rw [one_mul]
      calc _ = ‖pulse_Vt A 0 R s y - (pulse_Vt A 0 R s y - lap (pulse_V (A s) 0 R) y)‖ := by
            rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
  linarith

/-- All bounds hold for the smooth sources in the ball of radius `R`. -/
theorem pulse_flat (hvel : IsVelocityMap vel) (h' : IsStokesFlow CS univ vel S' N' K') {CA : ℝ}
    (hCA : 0 < CA) (hP : ∀ f : E → E, ContDiff ℝ ∞ f → HasCompactSupport f →
      IsHeatPotential CA f (pulse_pot f)) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∃ CR : ℝ, 0 < CR ∧
    ∀ φ : pulse_F 0 R, pulse_IsFlat C CR R φ.1 (pulse_pot φ.1) ‖pulse_toLp 0 R φ‖ := by
  obtain ⟨C₁, hC₁, hgrad⟩ := pulse_grad_bound h' hCA
  obtain ⟨C₂, hC₂, hres⟩ := pulse_res_bound hCA hP
  obtain ⟨C₃, hC₃, hinit⟩ := pulse_init_bound hCA hP
  have hCS := pulse_CS_nonneg h'
  obtain ⟨H, hH, hH0⟩ : ∃ H, H = 3 * ‖pulse_curlL‖ * CS ∧ 0 ≤ H :=
    ⟨_, rfl, by have := norm_nonneg pulse_curlL; positivity⟩
  refine ⟨C₁ + H + C₂ + C₃, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨K, hK, hsix⟩ := pulse_n_six (F := E) (3 * R)
  obtain ⟨T, hT, htime⟩ := pulse_time_bound hvel h' hCA hP hR0
  have hv0 := norm_nonneg vel
  refine ⟨K * (‖vel‖ * C₁) + 9 * (T + C₂) + 1, by positivity, fun φ => ?_⟩
  have hA := hP φ.1 φ.2.1 φ.2.2.1
  have hcls : ∀ s, 0 ≤ s → ⇑(pulse_cls univ (pulse_V (pulse_pot φ.1 s) 0 R) : L2G)
      =ᵐ[volume] grad (pulse_V (pulse_pot φ.1 s) 0 R) := fun s hs =>
    pulse_cls_coe (pulse_V_univ (hA.smooth s hs) hR0)
  have hg := hgrad R hR φ hA
  have hr := hres R hR0 φ
  have ht := htime φ
  have hlap := fun s hs => (pulse_lap_bound hvel h' hCA hP hR0 φ (3 * R) (s := s) hs).1
  rw [← hH] at hlap
  have hF0 := norm_nonneg (pulse_toLp 0 R φ)
  obtain ⟨q, hq, hqb⟩ := hinit R hR0 φ
  generalize ‖pulse_toLp 0 R φ‖ = F at hg hr ht hlap hF0 hqb ⊢
  have hle : ∀ {a b x : ℝ}, a ≤ b → 0 ≤ x → a * x * F ≤ b * x * F := fun h1 h2 => by gcongr
  have hp0 : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ p : ℝ, 0 ≤ s ^ p := fun s hs p => Real.rpow_nonneg hs.1.le p
  have hq1 : 0 ≤ K * (‖vel‖ * C₁) := by positivity
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, q, hq, ?_⟩
  · exact ((pulse_n_le_norm (hcls s hs.1.le)).trans (hg s hs)).trans
      (hle (by linarith) (hp0 s hs _))
  · have hV := pulse_V_univ (hA.smooth s hs.1.le) hR0
    have e1 := hsix (vel (pulse_cls univ (pulse_V (pulse_pot φ.1 s) 0 R))) _
      hV.smooth.continuous (hvel.1 _ hV _ (hcls s hs.1.le))
    have e2 := (vel.le_opNorm (pulse_cls univ (pulse_V (pulse_pot φ.1 s) 0 R))).trans
      (mul_le_mul_of_nonneg_left (hg s hs) hv0)
    calc _ ≤ K * (‖vel‖ * (C₁ * s ^ (-(3 / 4) : ℝ) * F)) :=
          e1.trans (mul_le_mul_of_nonneg_left e2 hK)
      _ = K * (‖vel‖ * C₁) * s ^ (-(3 / 4) : ℝ) * F := by ring
      _ ≤ _ := hle (by linarith) (hp0 s hs _)
  · have e1 := pulse_second_bound hA hR0 hs.1.le
    have e2 := ht s hs
    have e3 := hr s (Ioc_subset_Icc_self hs)
    have e4 : R ^ (-(5 / 2) : ℝ) ≤ s ^ (-(5 / 4) : ℝ) :=
      (Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)).trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs.2 (by norm_num))
    have e5 : C₂ * R ^ (-(5 / 2) : ℝ) * F ≤ C₂ * s ^ (-(5 / 4) : ℝ) * F := by gcongr
    calc _ ≤ 9 * (T * s ^ (-(5 / 4) : ℝ) * F + C₂ * s ^ (-(5 / 4) : ℝ) * F) := by linarith
      _ = 9 * (T + C₂) * s ^ (-(5 / 4) : ℝ) * F := by ring
      _ ≤ _ := hle (by linarith) (hp0 s hs _)
  · exact (ht s hs).trans (hle (by linarith) (hp0 s hs _))
  · exact (hlap s hs).trans (hle (by linarith) (hp0 s hs _))
  · exact (hr s hs).trans (hle (by linarith) (Real.rpow_nonneg hR0.le _))
  · exact hqb.trans (hle (by linarith) (Real.rpow_nonneg hR0.le _))

end Flow

end ClosedNS.Flat
