-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.Smooth

/-!
# The energy of a field in a chart and the residual, with small factors

In the norm of `V` the value of a field that is moved from the chart has a small factor, only its
gradient counts. The residual of the localized field is bounded in the norm of `H` alone.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable (𝓜 : EnergyModel M) {p : M} {ℓ ρ A₀ κ R B : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- The norm in `V` of a field that is moved from the chart. Only the gradient has a factor that
is not small. -/
theorem dataPulse_energy (h : IsScaledChart p ℓ ρ A₀ Φ G)
    (hs : pulse_Size ℓ ρ κ R B (mat G) fun y => (dens G y)⁻¹) {V : E → E} (hV : pulse_In R V) :
    ‖𝓜.ofField (push ℓ ρ Φ G V)‖
      ≤ (1 + B) * (3 * ‖Flat.pulse_curlL‖ * pulse_n (3 * R) (Flat.grad V)
        + 12 * ‖Flat.pulse_curlL‖ * (κ * (3 * R))
          * (pulse_n (3 * R) V + pulse_n (3 * R) (Flat.grad V)) + ℓ * pulse_n (3 * R) V) := by
  have hR := hs.hR0
  have hℓ := hs.hℓ
  have hB0 := hs.hB0
  have hκR : 0 ≤ κ * (3 * R) := mul_nonneg hs.hκ (by linarith)
  have hT := hV.ball hR hs.hρ
  have hL := norm_nonneg Flat.pulse_curlL
  have hVs := hV.test.smooth
  have hWc := hs.hW.smooth_W.continuousOn.mono hs.closed
  have hVc : ContinuousOn V (closedBall 0 (3 * R)) := hVs.continuous.continuousOn
  have hgc : ContinuousOn (Flat.grad V) (closedBall 0 (3 * R)) :=
    (Flat.pulse_contDiff_grad hVs).continuous.continuousOn
  have hWV : ContDiffOn ℝ ∞ (fun z => (mat G z - 1) (V z)) (ball 0 ρ) :=
    (hs.hW.smooth_W.sub contDiffOn_const).clm_apply hVs.contDiffOn
  set w : E → E := Flat.curl fun z => (mat G z - 1) (V z) with hw
  have hwc : ContinuousOn w (closedBall 0 (3 * R)) :=
    (pulse_curl_smoothOn hWV).continuousOn.mono hs.closed
  set c := chartCurl G V with hc
  have hcc : ContinuousOn c (closedBall 0 (3 * R)) :=
    (defect_chartCurl_smooth h hVs.contDiffOn).continuousOn.mono hs.closed
  have hc0 : ∀ y ∉ ball (0 : E) (3 * R), c y = 0 := fun y hy => defect_chartCurl_zero fun h' =>
    hy (closedBall_subset_ball (by linarith) (hV.sub h'))
  have hcV : ContinuousOn (Flat.curl V) (closedBall 0 (3 * R)) :=
    (Flat.pulse_contDiff_curl hVs).continuous.continuousOn
  -- the curl in the chart
  have a1 : pulse_n (3 * R) (Flat.curl V)
      ≤ 3 * ‖Flat.pulse_curlL‖ * pulse_n (3 * R) (Flat.grad V) :=
    pulse_n_mono hcV hgc (by positivity) fun y _ => by
      rw [Flat.pulse_curl_eq]
      refine (Flat.pulse_curlL.le_opNorm _).trans ?_
      calc _ ≤ ‖Flat.pulse_curlL‖ * (3 * ‖Flat.grad V y‖) := by
            gcongr; exact Flat.flow_norm_fderiv_le V y
        _ = _ := by ring
  have a2 : pulse_n (3 * R) w ≤ 12 * ‖Flat.pulse_curlL‖ * (κ * (3 * R))
      * (pulse_n (3 * R) V + pulse_n (3 * R) (Flat.grad V)) :=
    pulse_n_le₂ hwc hVc hgc (by positivity) fun y hy =>
      (pulse_metric_point hs.hW hs.hκ (hs.mem hy) (hs.le hy) hs.hD hs.hB hVs.contDiffOn).2.2
  have a3 : pulse_n (3 * R) c ≤ 1 * (pulse_n (3 * R) (Flat.curl V) + pulse_n (3 * R) w) :=
    pulse_n_le₂ hcc hcV hwc zero_le_one fun y hy => by
      have e3 : (fun z => mat G z (V z)) = fun z => V z + (mat G z - 1) (V z) := by
        funext z; simp
      have e2 : c y = Flat.curl V y + w y := by
        rw [hc, chartCurl, e3]
        exact defect_curl_add (hVs.differentiable (by simp) y)
          ((hWV.contDiffAt (isOpen_ball.mem_nhds (hs.mem hy))).differentiableAt (by simp))
      rw [e2, one_mul]
      exact norm_add_le _ _
  -- the two pairings
  have h2 : ∀ f : E → E, ContinuousOn f (closedBall 0 (3 * R)) →
      (∀ y ∉ ball (0 : E) (3 * R), f y = 0) →
      ∫ y in ball (0 : E) ρ, ⟪mat G y (f y), f y⟫_ℝ ≤ (1 + B) * pulse_n (3 * R) f ^ 2 := by
    intro f hf hf0
    have hWf : ContinuousOn (fun y => mat G y (f y)) (closedBall 0 (3 * R)) := hWc.clm_apply hf
    have e1 := pulse_n_pair hs.h3 hWf hf fun y hy => by rw [hf0 y hy, map_zero]
    have e2 : pulse_n (3 * R) (fun y => mat G y (f y)) ≤ (1 + B) * pulse_n (3 * R) f :=
      pulse_n_mono hWf hf (by positivity) fun y hy =>
        (pulse_W_point hs.hW hs.hκ (hs.mem hy) (hs.le hy) hs.hB (f y)).2
    refine (le_abs_self _).trans (e1.trans ?_)
    calc _ ≤ (1 + B) * pulse_n (3 * R) f * pulse_n (3 * R) f := by
          gcongr; exact pulse_n_nonneg _
      _ = _ := by ring
  have h3 := h2 c hcc hc0
  have h4 := h2 V hVc fun y hy => hV.off hR hy
  have h5 := defect_ofField_norm 𝓜 h hT
  have n1 := pulse_n_nonneg (r := 3 * R) V
  have n2 := pulse_n_nonneg (r := 3 * R) c
  have hX : ‖𝓜.ofField (push ℓ ρ Φ G V)‖
      ≤ (1 + B) * (pulse_n (3 * R) c + ℓ * pulse_n (3 * R) V) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h6 : 0 ≤ pulse_n (3 * R) c * (ℓ * pulse_n (3 * R) V) := by positivity
    calc ‖𝓜.ofField (push ℓ ρ Φ G V)‖ ^ 2
        ≤ (1 + B) * pulse_n (3 * R) c ^ 2 + ℓ ^ 2 * ((1 + B) * pulse_n (3 * R) V ^ 2) := by
          rw [h5]
          exact add_le_add h3 (mul_le_mul_of_nonneg_left h4 (sq_nonneg ℓ))
      _ ≤ (1 + B) * (pulse_n (3 * R) c + ℓ * pulse_n (3 * R) V) ^ 2 := by
          nlinarith [mul_nonneg hB0 h6]
      _ ≤ (1 + B) ^ 2 * (pulse_n (3 * R) c + ℓ * pulse_n (3 * R) V) ^ 2 := by
          gcongr
          nlinarith
      _ = _ := by ring
  refine hX.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  linarith

/-- The residual of the localized field in the scaled equation of the manifold, in the norm of
`H`. -/
theorem dataPulse_weak (h : IsScaledChart p ℓ ρ A₀ Φ G)
    (hs : pulse_Size ℓ ρ κ R B (mat G) fun y => (dens G y)⁻¹) {CA : ℝ} {f : E → E}
    {A : ℝ → E → E} (hA : Flat.IsHeatPotential CA f A) {σ : ℝ} (hσ : 0 ≤ σ) (χ : Sol M) :
    |(ℓ ^ 2)⁻¹ * ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G (Flat.pulse_Vt A 0 R σ))), 𝓜.toH χ⟫_ℝ
      + ⟪pulse_field 𝓜 ℓ ρ Φ G R (A σ), 𝓜.toV χ⟫_ℝ|
      ≤ ℓ⁻¹ * (2 * (1 + B) * (pulse_n (3 * R) (fun x => Flat.pulse_Vt A 0 R σ x
          - Flat.lap (Flat.pulse_V (A σ) 0 R) x)
        + 3 * ‖Flat.pulse_curlL‖ * pulse_K B * (κ * (3 * R))
          * (pulse_n (3 * R) (Flat.pulse_V (A σ) 0 R)
            + pulse_n (3 * R) (Flat.grad (Flat.pulse_V (A σ) 0 R))
            + pulse_n (3 * R) (iteratedFDeriv ℝ 2 (Flat.pulse_V (A σ) 0 R)))
        + ℓ * pulse_n (3 * R) (Flat.pulse_V (A σ) 0 R))) * ‖𝓜.toH χ‖ := by
  have hR := hs.hR0
  have hℓ := hs.hℓ
  have hB0 := hs.hB0
  have hκR : 0 ≤ κ * (3 * R) := mul_nonneg hs.hκ (by linarith)
  have hK0 := pulse_K_nonneg hB0
  have hL0 := norm_nonneg Flat.pulse_curlL
  have hV := pulse_in_V (hA.smooth σ hσ) hR
  have hVt : pulse_In R (Flat.pulse_Vt A 0 R σ) :=
    pulse_in_V (Flat.pulse_contDiff_lap (Flat.pulse_B_smooth hA σ)) hR
  have hph := chart_hat_smooth h χ.2.1
  set ph := hat ℓ Φ G χ.1 with hphd
  set V := Flat.pulse_V (A σ) 0 R with hVd
  have e1 := defect_ofField_l2 𝓜 h (hVt.ball hR hs.hρ) χ
  have e2 := defect_ofField_h1 𝓜 h (hV.ball hR hs.hρ) χ
  have e3 : (ℓ ^ 2)⁻¹ * ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G (Flat.pulse_Vt A 0 R σ))), 𝓜.toH χ⟫_ℝ
      + ⟪pulse_field 𝓜 ℓ ρ Φ G R (A σ), 𝓜.toV χ⟫_ℝ
      = ((∫ y in ball (0 : E) ρ, ⟪mat G y (Flat.pulse_Vt A 0 R σ y), ph y⟫_ℝ)
        + ∫ y in ball (0 : E) ρ, ⟪mat G y (Flat.curl (fun x => mat G x (V x)) y),
          Flat.curl (fun x => mat G x (ph x)) y⟫_ℝ)
        + ℓ ^ 2 * ∫ y in ball (0 : E) ρ, ⟪mat G y (V y), ph y⟫_ℝ := by
    rw [pulse_field, e1, e2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, ← add_assoc]
    rfl
  have w2 := (pulse_weak_bound hs hph hV hVt.test.smooth.continuous
    fun y hy => hVt.off hR hy).2
  have w3 := pulse_pair_W hs hph hV.test.smooth.continuous.continuousOn fun y hy => hV.off hR hy
  have n1 : pulse_n (3 * R) ph ≤ 2 * ℓ⁻¹ * ‖𝓜.toH χ‖ := pulse_test_zero 𝓜 h hs.h3 χ
  have z1 := pulse_n_nonneg (r := 3 * R) ph
  have z2 := pulse_n_nonneg (r := 3 * R) V
  have z3 := pulse_n_nonneg (r := 3 * R) (Flat.grad V)
  have z4 := pulse_n_nonneg (r := 3 * R) (iteratedFDeriv ℝ 2 V)
  have z5 := pulse_n_nonneg (r := 3 * R) (fun x => Flat.pulse_Vt A 0 R σ x - Flat.lap V x)
  rw [e3]
  generalize pulse_n (3 * R) ph = a at w2 w3 n1 z1
  generalize pulse_n (3 * R) (fun x => Flat.pulse_Vt A 0 R σ x - Flat.lap V x) = g at w2 z5 ⊢
  generalize pulse_n (3 * R) V = v at w2 w3 z2 ⊢
  generalize pulse_n (3 * R) (Flat.grad V) = d at w2 z3 ⊢
  generalize pulse_n (3 * R) (iteratedFDeriv ℝ 2 V) = e at w2 z4 ⊢
  generalize κ * (3 * R) = k at w2 hκR ⊢
  have hsplit : ∀ x y : ℝ, |x + ℓ ^ 2 * y| ≤ |x| + ℓ ^ 2 * |y| := fun x y => by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ℓ)]
  have hq : ℓ ^ 2 ≤ ℓ := by nlinarith [hs.hℓ1]
  set Y := 3 * ‖Flat.pulse_curlL‖ * pulse_K B * k * (v + d + e) with hY
  have hY0 : 0 ≤ Y := by positivity
  refine (hsplit _ _).trans ((add_le_add w2 (mul_le_mul_of_nonneg_left w3 (sq_nonneg ℓ))).trans ?_)
  have t1 : (1 + B) * g * a + (1 + B) * Y * a + ℓ ^ 2 * ((1 + B) * v * a)
      = (1 + B) * (g + Y + ℓ ^ 2 * v) * a := by ring
  rw [t1]
  calc _ ≤ (1 + B) * (g + Y + ℓ * v) * (2 * ℓ⁻¹ * ‖𝓜.toH χ‖) := by gcongr
    _ = _ := by ring

end ClosedNS
