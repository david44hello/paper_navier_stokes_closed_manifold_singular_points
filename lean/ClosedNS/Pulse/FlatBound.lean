-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.Norm
public import ClosedNS.Pulse.Pot
public import ClosedNS.Flat.Flow

/-!
# Bounds of the localized flat field

Square integral bounds over the ball of radius `3R` for the localized field `V(t)`, its
derivatives, its time derivative and its residual, in terms of the norm of the source in
`L^{3/2}`, and the comparison of `V(0)` with the source up to a gradient.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace ClosedNS.Flat

/-! ### Second derivatives -/

/-- The second derivative by the gradients of the partial derivatives. -/
theorem pulse_two_le {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) :
    ‖iteratedFDeriv ℝ 2 u x‖ ≤ 3 * (‖grad (fun y => fderiv ℝ u y (ee 0)) x‖
      + ‖grad (fun y => fderiv ℝ u y (ee 1)) x‖ + ‖grad (fun y => fderiv ℝ u y (ee 2)) x‖) := by
  rw [← bridge_norm_fderiv2]
  set L := fderiv ℝ (fderiv ℝ u) x with hL
  have h1 : ∀ i, ‖L (ee i)‖ ≤ 3 * ‖grad (fun y => fderiv ℝ u y (ee i)) x‖ := fun i => by
    have h2 : L (ee i) = fderiv ℝ (fun y => fderiv ℝ u y (ee i)) x := by
      ext1 w
      rw [pulse_fderiv_dir hu, hL, pulse_symm hu]
    rw [h2]
    exact flow_norm_fderiv_le _ x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : L v = ∑ i, v i • L (ee i) := by
    conv_lhs => rw [← heatPot_sum_ee v]
    simp
  rw [hv, Fin.sum_univ_three]
  have h3 : ∀ i, ‖v i • L (ee i)‖ ≤ ‖v‖ * (3 * ‖grad (fun y => fderiv ℝ u y (ee i)) x‖) := fun i => by
    rw [norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le v i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  calc _ ≤ ‖v 0 • L (ee 0)‖ + ‖v 1 • L (ee 1)‖ + ‖v 2 • L (ee 2)‖ := norm_add₃_le
    _ ≤ _ := add_le_add (add_le_add (h3 0) (h3 1)) (h3 2)
    _ = _ := by ring

/-- For a smooth field with compact support the Laplacian controls all second derivatives. -/
theorem pulse_two_sum {u : E → E} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∑ i, ∫ x, ‖grad (fun y => fderiv ℝ u y (ee i)) x‖ ^ 2 = ∫ x, ‖lap u x‖ ^ 2 := by
  have h1 : ∀ i, ∫ x, ‖grad (fun y => fderiv ℝ u y (ee i)) x‖ ^ 2
      = - ∫ x, inner ℝ (fderiv ℝ (lap u) x (ee i)) (fderiv ℝ u x (ee i)) := fun i => by
    have h := flow_parts_lap (flow_smooth_partial hu i) (flow_compact_partial hc i)
      (flow_smooth_partial hu i)
    simp only [real_inner_self_eq_norm_sq] at h
    rw [h]
    simp only [bridge_lap_partial hu]
  have hl := bridge_lap_smooth hu
  have h2 := flow_parts_lap hu hc hl
  simp only [real_inner_self_eq_norm_sq] at h2
  have h3 : ∀ x, inner ℝ (grad u x) (grad (lap u) x)
      = ∑ i, inner ℝ (fderiv ℝ (lap u) x (ee i)) (fderiv ℝ u x (ee i)) := fun x => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  simp only [h1, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ => ?_]
  · simp only [← h3]
    rw [h2, neg_neg]
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (flow_smooth_partial hl i).continuous.inner (flow_smooth_partial hu i).continuous
    · exact (flow_compact_partial hc i).mono fun x hx h0 => hx (by
        have h4 : fderiv ℝ u x (ee i) = 0 := h0
        simp [h4])

theorem pulse_cont_iter {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {u : E → H}
    (hu : ContDiff ℝ ∞ u) (j : ℕ) : Continuous (iteratedFDeriv ℝ j u) :=
  hu.continuous_iteratedFDeriv (by exact_mod_cast le_top)

theorem pulse_two_n {u : E → E} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) {r : ℝ}
    (h0 : ∀ x ∉ ball (0 : E) r, lap u x = 0) :
    pulse_n r (iteratedFDeriv ℝ 2 u) ≤ 9 * pulse_n r (lap u) := by
  have hg : ∀ i, ContDiff ℝ ∞ (grad fun y => fderiv ℝ u y (ee i)) := fun i =>
    pulse_contDiff_grad (flow_smooth_partial hu i)
  have h1 : ∀ i, pulse_n r (grad fun y => fderiv ℝ u y (ee i)) ≤ pulse_n r (lap u) := fun i => by
    refine Real.sqrt_le_sqrt ?_
    have hint : ∀ j, Integrable (fun x => ‖grad (fun y => fderiv ℝ u y (ee j)) x‖ ^ 2)
        (volume : Measure E) := fun j => by
      refine ((hg j).continuous.norm.pow 2).integrable_of_hasCompactSupport ?_
      exact (flow_compact_grad (flow_compact_partial hc j)).mono fun x hx h0 => hx (by
        change ‖_‖ ^ 2 = 0
        rw [h0]; simp)
    calc _ ≤ ∫ x, ‖grad (fun y => fderiv ℝ u y (ee i)) x‖ ^ 2 :=
          setIntegral_le_integral (hint i) (Eventually.of_forall fun _ => by positivity)
      _ ≤ ∑ j, ∫ x, ‖grad (fun y => fderiv ℝ u y (ee j)) x‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ∫ x, ‖grad (fun y => fderiv ℝ u y (ee j)) x‖ ^ 2)
            (fun j _ => integral_nonneg fun _ => by positivity) (Finset.mem_univ i)
      _ = ∫ x, ‖lap u x‖ ^ 2 := pulse_two_sum hu hc
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [h0 x hx]).symm
  have h2 := pulse_n_le₃ (r := r) (f := iteratedFDeriv ℝ 2 u) (pulse_cont_iter hu 2).continuousOn
    (hg 0).continuous.continuousOn (hg 1).continuous.continuousOn (hg 2).continuous.continuousOn
    (by norm_num : (0 : ℝ) ≤ 3) fun y _ => pulse_two_le hu y
  linarith [h1 0, h1 1, h1 2]

/-! ### The cutoff -/

theorem pulse_chi_le (y : E) (ρ : ℝ) (x : E) : |pulse_chi y ρ x| ≤ 1 := by
  rw [pulse_chi, abs_of_nonneg pulse_bump.nonneg]
  exact pulse_bump.le_one

theorem pulse_chi_deriv {R : ℝ} (hR : 0 < R) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ x, ‖fderiv ℝ (pulse_chi 0 R) x‖ ≤ B := by
  have hs := pulse_chi_smooth 0 R
  have hc : HasCompactSupport (pulse_chi 0 R) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) (5 / 2 * R)) fun x hx =>
      pulse_chi_zero hR (by
        rw [mem_closedBall, dist_eq_norm, not_le] at hx
        exact hx.le)
  obtain ⟨B, hB⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hs.continuous_fderiv (by simp))
  exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩

/-- The curl of a truncated field. -/
theorem pulse_curl_cut {R B : ℝ} (hB : ∀ x, ‖fderiv ℝ (pulse_chi 0 R) x‖ ≤ B) {u : E → E}
    (hu : ContDiff ℝ ∞ u) (x : E) : ‖curl (fun z => pulse_chi 0 R z • u z) x‖
      ≤ ‖pulse_curlL‖ * (3 + B) * (‖grad u x‖ + ‖u x‖) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [pulse_curl_eq, mul_assoc]
  refine (pulse_curlL.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [fderiv_fun_smul ((pulse_chi_smooth 0 R).differentiable (by simp) x)
    (hu.differentiable (by simp) x)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
  have h1 := pulse_chi_le 0 R x
  have h2 := flow_norm_fderiv_le u x
  have h3 := hB x
  calc _ ≤ 1 * (3 * ‖grad u x‖) + B * ‖u x‖ := by gcongr
    _ ≤ _ := by nlinarith [norm_nonneg (grad u x), norm_nonneg (u x),
        mul_nonneg hB0 (norm_nonneg (grad u x))]

/-! ### The source and the field at time zero -/

theorem pulse_gradS_add {p q : E → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (x : E) :
    heatPot_gradS (fun z => p z + q z) x = heatPot_gradS p x + heatPot_gradS q x := by
  simp only [heatPot_gradS_eq]
  rw [fderiv_fun_add (hp.differentiable (by simp) x) (hq.differentiable (by simp) x), map_add]

/-- At time zero the localized field is the source up to the gradient of a function with
support in the ball of radius `5R/2` and a tail. -/
theorem pulse_init : ∃ C : ℝ, 0 < C ∧ ∀ {CA : ℝ} {f : E → E} (_ : 0 ≤ CA) (_ : ContDiff ℝ ∞ f)
    (_ : HasCompactSupport f) (_ : IsHeatPotential CA f (pulse_pot f)) {R : ℝ} (_ : 0 < R)
    (_ : tsupport f ⊆ closedBall 0 R), ∃ q : E → ℝ, ContDiff ℝ ∞ q ∧
    ∀ r, pulse_n r (fun x => pulse_V (pulse_pot f 0) 0 R x - f x
      - heatPot_gradS (fun z => pulse_chi 0 R z • q z) x)
        ≤ C * R ^ (-(3 / 2) : ℝ) * ((CA + 1) * ∫ z, ‖f z‖) := by
  obtain ⟨c, hc, hfar⟩ := pulse_far
  obtain ⟨a, ha, hchi⟩ := pulse_chi_dec 1
  obtain ⟨C₁, hC₁, h₁⟩ := heatPot_newton_decay (F := E) 1
  obtain ⟨C₂, hC₂, h₂⟩ := heatPot_newton_decay (F := E) 2
  obtain ⟨T, hT, htail⟩ := pulse_tail (H := E) (k := 3) le_rfl
  set d := ‖heatPot_divL‖ with hd
  set g := ‖heatPot_gradL‖ with hg
  have hd0 : 0 ≤ d := norm_nonneg heatPot_divL
  have hg0 : 0 ≤ g := norm_nonneg heatPot_gradL
  set K := g * (2 ^ 1 * ((a + 1) * (d * (C₁ + C₂)))) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨T * (c + K), by positivity, ?_⟩
  intro CA f hCA hfs hfc hA R hR hsupp
  set I := ∫ z, ‖f z‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hf : heatPot_Test f := ⟨hfs, hfc⟩
  set q := heatPot_newton (divg f) 0 with hq
  have hqs : ContDiff ℝ ∞ q := heatPot_newton_contDiff hf.divg le_rfl
  have hχ := pulse_chi_smooth 0 R
  have hA0 := hA.smooth 0 le_rfl
  have hζ : ContDiff ℝ ∞ fun z => pulse_chi 0 R z + (-1 : ℝ) := hχ.add contDiff_const
  set p : E → ℝ := fun z => (pulse_chi 0 R z + (-1 : ℝ)) • q z with hp
  have hps : ContDiff ℝ ∞ p := pulse_contDiff_smul hζ hqs
  refine ⟨q, hqs, fun r => ?_⟩
  -- the error is the truncation error of the field and of the gradient
  have he : ∀ x, pulse_V (pulse_pot f 0) 0 R x - f x
      - heatPot_gradS (fun z => pulse_chi 0 R z • q z) x
      = (pulse_V (pulse_pot f 0) 0 R x - curl (pulse_pot f 0) x) - heatPot_gradS p x := fun x => by
    have e1 : curl (pulse_pot f 0) x = heatPot_gradS q x + f x := by
      rw [pulse_pot, heatPot_curl_potential hf le_rfl, heatPot_flow_zero]
    have e2 : (fun z => pulse_chi 0 R z • q z) = fun z => p z + q z := by
      funext z; simp only [hp, smul_eq_mul]; ring
    rw [e1, e2, pulse_gradS_add hps hqs]
    abel
  simp only [he]
  -- the function `q` decays with its gradient
  have hqL : q = fun x => heatPot_divL (fderiv ℝ (heatPot_newton f 0) x) := by
    funext x
    have := heatPot_completeSpace_clm (F := E)
    rw [heatPot_newton_fderiv hf le_rfl, ← heatPot_newton_clm hf.fderiv heatPot_divL le_rfl]
    rfl
  have hqd : ∀ x : E, 2 * R ≤ ‖x - 0‖ → pulse_Dec 1 2 (d * (C₁ + C₂) * I) ‖x - 0‖ q x := by
    intro x hx j hj
    have h3 : ‖iteratedFDeriv ℝ j q x‖ ≤ d * ‖iteratedFDeriv ℝ (j + 1) (heatPot_newton f 0) x‖ := by
      rw [hqL, ← norm_iteratedFDeriv_fderiv]
      exact heatPot_divL.norm_iteratedFDeriv_comp_left ((heatPot_newton_contDiff hf
        le_rfl).fderiv_right (m := ∞) (by simp)).contDiffAt (by exact_mod_cast le_top)
    refine h3.trans ?_
    have hr0 : 0 ≤ ‖x - 0‖⁻¹ := by positivity
    interval_cases j
    · calc _ ≤ d * (C₁ * ‖x - 0‖⁻¹ ^ (1 + 1) * I) := by
            gcongr; exact h₁ f hf 0 R hR hsupp 0 le_rfl x hx
        _ ≤ d * ((C₁ + C₂) * ‖x - 0‖⁻¹ ^ (1 + 1) * I) := by gcongr; linarith
        _ = _ := by ring
    · calc _ ≤ d * (C₂ * ‖x - 0‖⁻¹ ^ (2 + 1) * I) := by
            gcongr; exact h₂ f hf 0 R hR hsupp 0 le_rfl x hx
        _ ≤ d * ((C₁ + C₂) * ‖x - 0‖⁻¹ ^ (2 + 1) * I) := by gcongr; linarith
        _ = _ := by ring
  have hpc : Continuous (heatPot_gradS p) :=
    heatPot_gradL.continuous.comp (hps.continuous_fderiv (by simp))
  have hsm : Continuous fun x => (pulse_V (pulse_pot f 0) 0 R x - curl (pulse_pot f 0) x)
      - heatPot_gradS p x :=
    ((pulse_V_smooth hA0 0 R).continuous.sub (pulse_contDiff_curl hA0).continuous).sub hpc
  have hM : 0 ≤ (CA + 1) * I := by positivity
  refine pulse_n_of_eLpNorm hsm.aestronglyMeasurable (by positivity) ?_
  refine (htail 0 R ((c + K) * ((CA + 1) * I)) _ hsm.aestronglyMeasurable hR (by positivity)
    (fun x hx => ?_) fun x hx => ?_).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  · have h3 : p =ᶠ[𝓝 x] fun _ => 0 := by
      have : ∀ᶠ z in 𝓝 x, ‖z - 0‖ < 2 * R :=
        (continuous_id.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds hx)
      filter_upwards [this] with z hz
      simp only [hp, pulse_chi_one hR hz.le]
      simp
    have h4 : heatPot_gradS p x = 0 := by
      rw [heatPot_gradS_eq, h3.fderiv_eq]; simp
    rw [(pulse_near hA0 hx).1, h4, sub_zero]
  · have hr : 0 < ‖x - 0‖ := by linarith
    have hx0 : x ≠ 0 := fun h => by simp [h] at hr
    have e1 := (hfar (pulse_pot f 0) 0 R (CA * I) hA0 hR (by positivity)
      (fun z hz => pulse_pot_dec hA hR hsupp le_rfl hz) x hx).1
    have hone : pulse_Dec 1 0 1 ‖x - 0‖ (fun _ : E => (-1 : ℝ)) x := by
      intro j _
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · rw [iteratedFDeriv_const_of_ne hj.ne']
        simp only [Pi.zero_apply, norm_zero]
        positivity
    have hζd := pulse_dec_add hχ contDiff_const (hchi 0 R x hR hx0) hone
    have hpd := pulse_dec_smul hr (by positivity) (by positivity) hζ hqs hζd (hqd x hx)
    have e2 : ‖heatPot_gradS p x‖ ≤ K * I * ‖x - 0‖⁻¹ ^ 3 := by
      rw [heatPot_gradS_eq]
      refine (heatPot_gradL.le_opNorm _).trans ?_
      have e3 := hpd 1 le_rfl
      rw [norm_iteratedFDeriv_one] at e3
      calc _ ≤ g * (2 ^ 1 * ((a + 1) * (d * (C₁ + C₂) * I)) * ‖x - 0‖⁻¹ ^ (0 + 2 + 1)) := by
            gcongr
        _ = _ := by rw [hK]; ring
    refine (norm_sub_le _ _).trans ((add_le_add e1 e2).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg hc.le hI0, mul_nonneg hK0 hI0, mul_nonneg hCA (mul_nonneg hK0 hI0)]
  · rw [show (3 / 2 - ((3 : ℕ) : ℝ)) = -(3 / 2) by norm_num]
    ring

end ClosedNS.Flat
