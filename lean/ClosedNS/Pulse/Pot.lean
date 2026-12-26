-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.Pulse
public import ClosedNS.Flat.HeatBridge

/-!
# The vector potential and its derivatives in square integral norms

The potential of a smooth field in a ball, given as a Newton potential. The gradient of its curl is
the response `K' t f` of three-space, its Laplacian is minus the heat flow of the curl of the
field, and one more derivative of this flow costs the power `t^(-1/2)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace ClosedNS.Flat

/-- The vector potential of the projected heat flow of `f`. -/
def pulse_pot (f : E → E) (t : ℝ) : E → E := heatPot_newton (curl f) t

/-- The potential `pulse_pot` has all properties of a vector potential, with one decay constant,
and it is linear in the field. -/
theorem pulse_pot_facts : ∃ C : ℝ, 0 < C ∧
    (∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → IsHeatPotential C f (pulse_pot f)) ∧
    ∀ (c : ℝ) (f g : E → E), ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ g →
      HasCompactSupport g → ∀ t, 0 ≤ t →
        pulse_pot (c • f + g) t = c • pulse_pot f t + pulse_pot g t := by
  obtain ⟨C₁, hC₁, h₁⟩ := heatPot_newton_decay (F := E) 1
  obtain ⟨C₂, hC₂, h₂⟩ := heatPot_newton_decay (F := E) 2
  obtain ⟨C₃, hC₃, h₃⟩ := heatPot_newton_decay (F := E) 3
  set L := ‖heatPot_curlL‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg heatPot_curlL
  refine ⟨L * (C₁ + C₂ + C₃) + 1, by positivity, ?_, ?_⟩
  · intro f hs hc
    have hf : heatPot_Test f := ⟨hs, hc⟩
    refine ⟨fun t ht => heatPot_newton_contDiff hf.curl ht,
      fun n => heatPot_newton_joint n hf.curl, fun t ht x => ?_, fun ψ hψ => ?_,
      fun hdiv t ht x => ?_, fun y R hR hsupp t ht x hx => ?_⟩
    · have h := heatPot_newton_lap hf.curl ht x
      change lap (heatPot_newton (curl f) t) x = _ at h
      change HasDerivWithinAt _ (lap (heatPot_newton (curl f) t) x) _ _
      rw [h, heatPot_newton_of_lap hf.curl ht]
      exact heatPot_newton_hasDerivWithinAt hf.curl ht x
    · have hP := heatPot_newton_contDiff hf.divg le_rfl
      have hψc := hψ.smooth.continuous
      have hi : ∀ g : E → E, Continuous g →
          Integrable (fun x => inner ℝ (g x) (ψ x)) (volume : Measure E) := fun g hg =>
        (hg.inner hψc).integrable_of_hasCompactSupport
          (hψ.compact.mono fun x hx h0 => hx (by simp [h0]))
      have hgc : Continuous (heatPot_gradS (heatPot_newton (divg f) 0)) :=
        heatPot_gradL.continuous.comp (hP.continuous_fderiv (by simp))
      simp only [pulse_pot, heatPot_curl_potential hf le_rfl, heatPot_flow_zero, inner_add_left]
      rw [integral_add (hi _ hgc) (hi f hs.continuous), heatPot_gradS_orthogonal hP hψ, zero_add]
    · have h0 : heatPot_newton (divg f) t = 0 := by
        funext z
        simp [heatPot_newton, heatPot_flow, hdiv]
      rw [pulse_pot, heatPot_curl_potential hf ht, h0, heatPot_flow_eq_heat ht]
      ext i
      simp [heatPot_gradS]
    · have hI : 0 ≤ ∫ z, ‖f z‖ := integral_nonneg fun z => norm_nonneg _
      have hmain : ∀ (k : ℕ) (C : ℝ), C ≤ C₁ + C₂ + C₃ →
          ‖iteratedFDeriv ℝ (k + 1) (heatPot_newton f t) x‖ ≤
            C * ‖x - y‖⁻¹ ^ (k + 1 + 1) * ∫ z, ‖f z‖ →
          ‖iteratedFDeriv ℝ k (heatPot_newton (curl f) t) x‖ ≤
            (L * (C₁ + C₂ + C₃) + 1) * ‖x - y‖⁻¹ ^ (k + 2) * ∫ z, ‖f z‖ := by
        intro k C hC h
        calc ‖iteratedFDeriv ℝ k (heatPot_newton (curl f) t) x‖
            ≤ L * (C * ‖x - y‖⁻¹ ^ (k + 1 + 1) * ∫ z, ‖f z‖) :=
              (heatPot_curl_decay hf ht k x).trans (by gcongr)
          _ = L * C * (‖x - y‖⁻¹ ^ (k + 2) * ∫ z, ‖f z‖) := by ring
          _ ≤ (L * (C₁ + C₂ + C₃) + 1) * (‖x - y‖⁻¹ ^ (k + 2) * ∫ z, ‖f z‖) := by
              gcongr
              nlinarith [mul_le_mul_of_nonneg_left hC hL0]
          _ = _ := by ring
      refine ⟨?_, ?_, ?_⟩
      · have h := hmain 0 C₁ (by linarith) (h₁ f hf y R hR hsupp t ht x hx)
        rwa [norm_iteratedFDeriv_zero] at h
      · exact hmain 1 C₂ (by linarith) (h₂ f hf y R hR hsupp t ht x hx)
      · exact hmain 2 C₃ (by linarith) (h₃ f hf y R hR hsupp t ht x hx)
  · intro c f g hf hfc hg hgc t ht
    have hF : heatPot_Test f := ⟨hf, hfc⟩
    have hG : heatPot_Test g := ⟨hg, hgc⟩
    have hcurl : curl (c • f + g) = fun x => c • curl f x + curl g x := by
      funext x
      have h := (((hf.differentiable (by simp) x).hasFDerivAt.const_smul c).add
        (hg.differentiable (by simp) x).hasFDerivAt).fderiv
      rw [heatPot_curl_eq, heatPot_curl_eq, heatPot_curl_eq, h, map_add, map_smul]
    funext x
    simp only [pulse_pot, hcurl, Pi.add_apply, Pi.smul_apply]
    rw [heatPot_newton_add (hF.curl.const_smul c) hG.curl ht]
    congr 1
    exact heatPot_newton_clm hF.curl (c • ContinuousLinearMap.id ℝ E) ht x

/-- The curl of a smooth field with compact support is a solenoidal test field. -/
theorem pulse_curl_field {f : E → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    IsTestField univ (curl f) :=
  bridge_curl_test hf hc (subset_univ _)

/-- The Laplacian of the potential. -/
theorem pulse_pot_lap {f : E → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {t : ℝ}
    (ht : 0 ≤ t) : lap (pulse_pot f t) = fun x => -heat t (curl f) x := by
  have hF : heatPot_Test f := ⟨hf, hc⟩
  funext x
  have h := heatPot_newton_lap hF.curl ht x
  change lap (pulse_pot f t) x = _ at h
  rw [h, heatPot_newton_of_lap hF.curl ht, heatPot_flow_eq_heat ht]

/-- The curl of the curl of the potential. -/
theorem pulse_pot_curl_curl {f : E → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {t : ℝ}
    (ht : 0 ≤ t) (x : E) : curl (curl (pulse_pot f t)) x = heat t (curl f) x := by
  have hF : heatPot_Test f := ⟨hf, hc⟩
  have h1 : curl (pulse_pot f t) = heatPot_newton (curl (curl f)) t :=
    funext fun y => heatPot_curl_newton hF.curl ht y
  have h2 : curl (curl (curl f)) = fun y => (-1 : ℝ) • heatPot_lap (curl f) y := by
    funext y
    rw [heatPot_curl_curl hF.curl, show divg (curl f) = fun _ => 0 from
      funext fun z => pulse_divg_curl hf z]
    have h3 : heatPot_gradS (fun _ : E => (0 : ℝ)) y = 0 := by
      rw [heatPot_gradS_eq]; simp
    rw [h3, zero_add]
  rw [h1, heatPot_curl_newton hF.curl.curl ht, h2]
  have h4 := heatPot_newton_clm hF.curl.lap ((-1 : ℝ) • ContinuousLinearMap.id ℝ E) ht x
  simp only [_root_.smul_apply, ContinuousLinearMap.id_apply] at h4
  rw [h4, heatPot_newton_of_lap hF.curl ht, heatPot_flow_eq_heat ht]
  simp

section Flow

variable {CS : ℝ} {vel : L2G →L[ℝ] L6} {S' : ℝ → Xs univ →L[ℝ] Xs univ}
  {N' : ℝ → L2 →L[ℝ] Xs univ} {K' : ℝ → L32 →L[ℝ] Xs univ}

/-- The response of three-space is the gradient of the curl of the potential. -/
theorem pulse_K_eq (hvel : IsVelocityMap vel) (h' : IsStokesFlow CS univ vel S' N' K') {CA : ℝ}
    (hCA : 0 < CA) {R : ℝ} (hR : 0 < R) (φ : pulse_F 0 R)
    (hA : IsHeatPotential CA φ.1 (pulse_pot φ.1)) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ⇑(K' t (pulse_toLp 0 R φ) : L2G) =ᵐ[volume] grad (curl (pulse_pot φ.1 t)) := by
  have hsm := hA.smooth t ht.1.le
  have key : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E), x ∈ ball (0 : E) (2 * (R + n)) →
      (K' t (pulse_toLp 0 R φ) : L2G) x = grad (curl (pulse_pot φ.1 t)) x := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hRn : 0 < R + n := by linarith
    have hmem : φ.1 ∈ pulse_F 0 (R + n) :=
      ⟨φ.2.1, φ.2.2.1, φ.2.2.2.trans (ball_subset_ball (by linarith))⟩
    have hcls := pulse_cls_coe (pulse_V_test hsm hRn (subset_univ (closedBall (0 : E) _)))
    have h1 := (pulse_center hCA hvel h' hRn (subset_univ _)).1 ⟨φ.1, hmem⟩ hA t ht _ hcls
    have h2 : pulse_toLp 0 (R + n) ⟨φ.1, hmem⟩ = pulse_toLp 0 R φ := rfl
    rw [h2] at h1
    filter_upwards [h1, hcls] with x h3 h4 hx
    rw [← (h3 hx).1, h4]
    exact pulse_grad_congr (pulse_V_inner _ (by rw [← dist_eq_norm]; exact hx))
  filter_upwards [ae_all_iff.2 key] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  refine hx n ?_
  rw [mem_ball_zero_iff]
  linarith [norm_nonneg x]

/-- The smoothing flow and the flow on gradients agree on the heat flow of a test field. -/
theorem pulse_N_heat (h' : IsStokesFlow CS univ vel S' N' K') {c : E → E} (hc : IsTestField univ c)
    {CA : ℝ} (hCA : 0 ≤ CA) {A : ℝ → E → E} (hA : IsHeatPotential CA c A) {τ t : ℝ} (hτ : 0 < τ)
    (ht : 0 ≤ t) : N' τ (bridge_cls (heat t c)) = bridge_xcls (heat (τ + t) c) := by
  have h1 : bridge_xcls (heat (τ + t) c) = S' τ (bridge_xcls (heat t c)) := by
    rw [← bridge_flow_heat h' hCA hc hA (by positivity), ← bridge_flow_heat h' hCA hc hA ht,
      h'.S_add τ t hτ.le ht]
    rfl
  rw [h1]
  obtain ⟨C, ρ, χ, ε, hε, hχ, hb⟩ := bridge_exists_approx hCA hc.compact hA
  have hV : ∀ n, IsTestField univ (curl fun y => χ n y • A t y) := fun n =>
    (hχ n).test (hA.smooth t ht) (subset_univ _)
  have he : heat t c = curl (A t) := funext fun x => (hA.solenoidal hc.div_free t ht x).symm
  have l1 : Tendsto (fun n => bridge_cls (curl fun y => χ n y • A t y)) atTop
      (𝓝 (bridge_cls (heat t c))) := by
    rw [he]
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hb n t ht).1) hε)
  have l2 : Tendsto (fun n => bridge_xcls (curl fun y => χ n y • A t y)) atTop
      (𝓝 (bridge_xcls (heat t c))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hε
    change ‖((bridge_xcls (curl fun y => χ n y • A t y) : Xs univ) : L2G)
      - (bridge_xcls (heat t c) : L2G)‖ ≤ ε n
    rw [bridge_xcls_val (bridge_cls_grad_mem (hV n)),
      bridge_xcls_val (bridge_heat_mem hCA hc hA ht).2, he]
    exact (hb n t ht).2.1
  refine tendsto_nhds_unique (((N' τ).continuous.tendsto _).comp l1) ?_
  refine (((S' τ).continuous.tendsto _).comp l2).congr fun n => ?_
  exact (h'.N_test τ hτ _ (hV n) _ _ (bridge_cls_coe (bridge_test_memLp (hV n) 2))
    (bridge_xcls_coe (hV n))).symm

/-- One derivative of the heat flow of a test field costs the power `-1/2` of the time. -/
theorem pulse_heat_grad (h' : IsStokesFlow CS univ vel S' N' K') {c : E → E}
    (hc : IsTestField univ c) {CA : ℝ} (hCA : 0 ≤ CA) {A : ℝ → E → E}
    (hA : IsHeatPotential CA c A) {t : ℝ} (ht : 0 < t) :
    ‖bridge_cls (grad (heat t c))‖
      ≤ (t / 2) ^ (-(1 / 2) : ℝ) * ‖bridge_cls (heat (t / 2) c)‖ := by
  have h1 := pulse_N_heat h' hc hCA hA (half_pos ht) (half_pos ht).le
  rw [add_halves] at h1
  have h2 : ‖bridge_cls (grad (heat t c))‖ = ‖bridge_xcls (heat t c)‖ := by
    rw [← bridge_xcls_val (bridge_heat_mem hCA hc hA ht.le).2]
    rfl
  rw [h2, ← h1]
  exact ((N' (t / 2)).le_opNorm _).trans (by gcongr; exact h'.N_norm _ (half_pos ht))

end Flow

end ClosedNS.Flat
