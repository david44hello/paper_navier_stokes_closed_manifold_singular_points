-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.Abstract
public import ClosedNS.Pulse.Weak
public import ClosedNS.Pulse.Zero

/-!
# The comparison for smooth sources

For a smooth source in the ball of radius `R` the localized flat response, moved to the manifold, is
close to the response of the heat flow of the manifold.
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

variable (𝓜 : EnergyModel M) {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V} {p : M} {ℓ ρ A₀ κ R B : ℝ} {Φ : E → M}
  {G : E → E →L[ℝ] E}

/-- The localized field moved to the manifold, as an element of `V`. -/
def pulse_field (ℓ ρ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (R : ℝ) (u : E → E) : 𝓜.V :=
  𝓜.ofField (push ℓ ρ Φ G (Flat.pulse_V u 0 R))

/-- The constant of the metric error in the equation. -/
def pulse_Kw (B C CR : ℝ) : ℝ := 6 * pulse_K B * (CR + C)
  + 6 * (1 + B) * ‖Flat.pulse_curlL‖ * pulse_K B * (2 * CR + C)

theorem pulse_Kw_nonneg {C CR : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hCR : 0 ≤ CR) :
    0 ≤ pulse_Kw B C CR := by
  have h1 := pulse_K_nonneg hB
  have h2 := norm_nonneg Flat.pulse_curlL
  unfold pulse_Kw
  positivity

/-- The residual of the localized field in the scaled equation of the manifold. -/
theorem pulse_smooth_weak (h : IsScaledChart p ℓ ρ A₀ Φ G)
    (hs : pulse_Size ℓ ρ κ R B (mat G) fun y => (dens G y)⁻¹) {CA C CR N : ℝ} {f : E → E}
    {A : ℝ → E → E} (hA : Flat.IsHeatPotential CA f A) (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hN : 0 ≤ N)
    (hf : Flat.pulse_IsFlat C CR R f A N) {σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1) (χ : Sol M) :
    |(ℓ ^ 2)⁻¹ * ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G (Flat.pulse_Vt A 0 R σ))), 𝓜.toH χ⟫_ℝ
      + ⟪pulse_field 𝓜 ℓ ρ Φ G R (A σ), 𝓜.toV χ⟫_ℝ|
      ≤ ℓ⁻¹ * (2 * (1 + B) * C * R ^ (-(5 / 2) : ℝ) * N) * ‖𝓜.toH χ‖
        + (κ * (3 * R) * pulse_Kw B C CR + ℓ * (2 * (1 + B) * CR)) * N * σ ^ (-(3 / 4) : ℝ)
          * ‖𝓜.toV χ‖ ∧
    |(ℓ ^ 2)⁻¹ * ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G (Flat.pulse_Vt A 0 R σ))), 𝓜.toH χ⟫_ℝ
      + ⟪pulse_field 𝓜 ℓ ρ Φ G R (A σ), 𝓜.toV χ⟫_ℝ|
      ≤ ℓ⁻¹ * (2 * (1 + B) * C * R ^ (-(5 / 2) : ℝ) * N
        + (κ * (3 * R) * pulse_Kw B C CR + ℓ * (2 * (1 + B) * CR)) * N * σ ^ (-(5 / 4) : ℝ))
          * ‖𝓜.toH χ‖ := by
  have hR := hs.hR0
  have hℓ := hs.hℓ
  have hB0 := hs.hB0
  have hκR : 0 ≤ κ * (3 * R) := mul_nonneg hs.hκ (by linarith)
  have hK0 := pulse_K_nonneg hB0
  have hL0 := norm_nonneg Flat.pulse_curlL
  have hV := pulse_in_V (hA.smooth σ hσ.1.le) hR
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
  obtain ⟨w1, w2⟩ := pulse_weak_bound hs hph hV hVt.test.smooth.continuous
    fun y hy => hVt.off hR hy
  have w3 := pulse_pair_W hs hph hV.test.smooth.continuous.continuousOn fun y hy => hV.off hR hy
  have n1 : pulse_n (3 * R) ph ≤ 2 * ℓ⁻¹ * ‖𝓜.toH χ‖ := pulse_test_zero 𝓜 h hs.h3 χ
  have n2 : pulse_n (3 * R) (Flat.curl fun x => mat G x (ph x)) ≤ 2 * ‖𝓜.toV χ‖ :=
    pulse_test_curl 𝓜 h hs.h3 χ
  have n3 := hf.b_res σ (Ioc_subset_Icc_self hσ)
  have n4 := hf.b_zero σ hσ
  have n5 := hf.b_grad σ hσ
  have n6 := hf.b_two σ hσ
  rw [← hVd] at n3 n4 n5 n6
  have hle : ‖𝓜.toH χ‖ ≤ ‖𝓜.toV χ‖ := model_toH_le 𝓜 χ
  have p1 : 0 ≤ σ ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hσ.1.le _
  have p2 : σ ^ (-(3 / 4) : ℝ) ≤ σ ^ (-(5 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hσ.1 hσ.2 (by norm_num)
  have p3 : 0 ≤ R ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hR.le _
  have z1 := pulse_n_nonneg (r := 3 * R) ph
  have z2 := pulse_n_nonneg (r := 3 * R) V
  have z3 := pulse_n_nonneg (r := 3 * R) (Flat.grad V)
  have z4 := pulse_n_nonneg (r := 3 * R) (iteratedFDeriv ℝ 2 V)
  have z5 := pulse_n_nonneg (r := 3 * R) (fun x => Flat.pulse_Vt A 0 R σ x - Flat.lap V x)
  have z6 := pulse_n_nonneg (r := 3 * R) (Flat.curl fun x => mat G x (ph x))
  rw [e3]
  generalize pulse_n (3 * R) (Flat.curl fun x => mat G x (ph x)) = c at w1 n2 z6
  generalize pulse_n (3 * R) ph = a at w1 w2 w3 n1 z1
  generalize pulse_n (3 * R) (fun x => Flat.pulse_Vt A 0 R σ x - Flat.lap V x) = g at w1 w2 n3 z5
  generalize pulse_n (3 * R) V = v at w1 w2 w3 n4 z2
  generalize pulse_n (3 * R) (Flat.grad V) = d at w1 w2 n5 z3
  generalize pulse_n (3 * R) (iteratedFDeriv ℝ 2 V) = e at w2 n6 z4
  generalize σ ^ (-(3 / 4) : ℝ) = s at n4 n5 p1 p2 ⊢
  generalize σ ^ (-(5 / 4) : ℝ) = s' at n6 p2 ⊢
  generalize R ^ (-(5 / 2) : ℝ) = r at n3 p3 ⊢
  have hH := norm_nonneg (𝓜.toH χ)
  have hVn := norm_nonneg (𝓜.toV χ)
  generalize ‖𝓜.toH χ‖ = H at n1 hle hH ⊢
  generalize ‖𝓜.toV χ‖ = Y at n2 hle hVn ⊢
  generalize κ * (3 * R) = k at w1 w2 hκR ⊢
  have hs0 : 0 ≤ s' := p1.trans p2
  set K := pulse_K B with hK
  set L := ‖Flat.pulse_curlL‖ with hL
  have t1 : (1 + B) * g * a ≤ ℓ⁻¹ * (2 * (1 + B) * C * r * N) * H := by
    calc _ ≤ (1 + B) * (C * r * N) * (2 * ℓ⁻¹ * H) := by gcongr
      _ = _ := by ring
  have t2 : 3 * K * k * (v + d) * c ≤ k * (6 * K * (CR + C)) * N * s * Y := by
    calc _ ≤ 3 * K * k * (CR * s * N + C * s * N) * (2 * Y) := by gcongr
      _ = _ := by ring
  have t3 : ℓ ^ 2 * |∫ y in ball (0 : E) ρ, ⟪mat G y (V y), ph y⟫_ℝ|
      ≤ ℓ * (2 * (1 + B) * CR) * N * s * H := by
    calc _ ≤ ℓ ^ 2 * ((1 + B) * (CR * s * N) * (2 * ℓ⁻¹ * H)) := by
          refine mul_le_mul_of_nonneg_left (w3.trans ?_) (by positivity)
          gcongr
      _ = _ := by field_simp
  have t4 : (1 + B) * (3 * L * K * k * (v + d + e)) * a
      ≤ ℓ⁻¹ * (k * (6 * (1 + B) * L * K * (2 * CR + C)) * N * s') * H := by
    calc _ ≤ (1 + B) * (3 * L * K * k * (CR * s' * N + C * s' * N + CR * s' * N))
          * (2 * ℓ⁻¹ * H) := by
          have q1 : v ≤ CR * s' * N := n4.trans (by gcongr)
          have q2 : d ≤ C * s' * N := n5.trans (by gcongr)
          gcongr
      _ = _ := by ring
  have hsplit : ∀ x y : ℝ, |x + ℓ ^ 2 * y| ≤ |x| + ℓ ^ 2 * |y| := fun x y => by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ℓ)]
  have u1 : 0 ≤ k * (6 * K * (CR + C)) := by positivity
  have u2 : 0 ≤ k * (6 * (1 + B) * L * K * (2 * CR + C)) := by positivity
  have hKw : pulse_Kw B C CR = 6 * K * (CR + C) + 6 * (1 + B) * L * K * (2 * CR + C) := rfl
  constructor
  · refine (hsplit _ _).trans ((add_le_add (w1.trans (add_le_add t1 t2)) t3).trans ?_)
    have u3 : ℓ * (2 * (1 + B) * CR) * N * s * H ≤ ℓ * (2 * (1 + B) * CR) * N * s * Y := by gcongr
    have u4 : 0 ≤ k * (6 * (1 + B) * L * K * (2 * CR + C)) * N * s * Y := by positivity
    rw [hKw]
    linarith
  · refine (hsplit _ _).trans ((add_le_add (w2.trans (add_le_add t1 t4)) t3).trans ?_)
    have u3 : ℓ * (2 * (1 + B) * CR) * N * s * H
        ≤ ℓ⁻¹ * (ℓ * (2 * (1 + B) * CR) * N * s') * H := by
      have q1 : 1 ≤ ℓ⁻¹ := (one_le_inv₀ hℓ).2 hs.hℓ1
      have q2 : ℓ * (2 * (1 + B) * CR) * N * s ≤ ℓ⁻¹ * (ℓ * (2 * (1 + B) * CR) * N * s') := by
        calc _ ≤ ℓ * (2 * (1 + B) * CR) * N * s' := by gcongr
          _ ≤ _ := le_mul_of_one_le_left (by positivity) q1
      exact mul_le_mul_of_nonneg_right q2 hH
    have u4 : 0 ≤ ℓ⁻¹ * (k * (6 * K * (CR + C)) * N * s') * H := by positivity
    rw [hKw]
    linarith

/-- The localized field at time zero against the source. -/
theorem pulse_smooth_zero {Ct : ℝ} (hCt : 0 ≤ Ct)
    (hgrad : ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E),
      IsScaledChart p ℓ ρ A Φ G → A * ℓ ≤ 1 → ∀ r < ρ, ∀ φ : Sol M,
        pulse_n r (Flat.grad (hat ℓ Φ G φ.1)) ≤ Ct * (‖𝓜.toV φ‖ + ℓ⁻¹ * ‖𝓜.toH φ‖))
    (h : IsScaledChart p ℓ ρ A₀ Φ G) (hAℓ : A₀ * ℓ ≤ 1)
    (hs : pulse_Size ℓ ρ κ R B (mat G) fun y => (dens G y)⁻¹) {CA C CR N : ℝ} {f : E → E}
    {A : ℝ → E → E} (hA : Flat.IsHeatPotential CA f A) (hfs : ContDiff ℝ ∞ f)
    (hfR : tsupport f ⊆ ball 0 R) (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hN : 0 ≤ N)
    (hf : Flat.pulse_IsFlat C CR R f A N) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (q : 𝓜.V) (χ : Sol M)
    (hq : ⟪q, 𝓜.toV χ⟫_ℝ = ∫ y in ball (0 : E) R, ⟪f y, hat ℓ Φ G χ.1 y⟫_ℝ) :
    |⟪𝓜.j (pulse_field 𝓜 ℓ ρ Φ G R (A 0)), 𝓜.toH χ⟫_ℝ - ℓ ^ 2 * ⟪q, 𝓜.toV χ⟫_ℝ|
      ≤ ℓ * (2 * C * R ^ (-(1 / 2) : ℝ) * N + κ * (3 * R) * N
          * ((5 * CR + 48 * ‖Flat.pulse_curlL‖ * C) * (4 + Ct)) * t ^ (-(1 / 4) : ℝ)) * ‖𝓜.toH χ‖
        + ℓ ^ 2 * (κ * (3 * R) * N * ((5 * CR + 48 * ‖Flat.pulse_curlL‖ * C) * (4 + Ct))
          * t ^ (1 / 4 : ℝ)) * ‖𝓜.toV χ‖ := by
  have hR := hs.hR0
  have hℓ := hs.hℓ
  have hκR : 0 ≤ κ * (3 * R) := mul_nonneg hs.hκ (by linarith)
  have hL0 := norm_nonneg Flat.pulse_curlL
  have hA0 := hA.smooth 0 le_rfl
  have hV := pulse_in_V hA0 hR
  have hph := chart_hat_smooth h χ.2.1
  have hdiv : ∀ x ∈ ball (0 : E) ρ, Flat.divg (hat ℓ Φ G χ.1) x = 0 := fun x hx => by
    rw [chart_hat_divg h χ.2.1 hx, χ.2.2, mul_zero]
  set ph := hat ℓ Φ G χ.1 with hphd
  set V := Flat.pulse_V (A 0) 0 R with hVd
  have hphc := hph.continuousOn.mono hs.closed
  obtain ⟨P, hP, hPb⟩ := hf.b_init
  set w : E → ℝ := fun z => Flat.pulse_chi 0 R z • P z with hw
  have hws : ContDiff ℝ ∞ w := Flat.pulse_contDiff_smul (Flat.pulse_chi_smooth 0 R) hP
  have hwt : tsupport w ⊆ closedBall 0 (5 / 2 * R) := Flat.pulse_trunc_support P hR
  have hwρ : closedBall (0 : E) (5 / 2 * R) ⊆ ball 0 ρ :=
    closedBall_subset_ball (by linarith [hs.hρ])
  have hgw : Continuous (Flat.heatPot_gradS w) :=
    Flat.heatPot_gradL.continuous.comp (hws.continuous_fderiv (by simp))
  have hgw0 : ∀ y ∉ ball (0 : E) (3 * R), Flat.heatPot_gradS w y = 0 := fun y hy =>
    defect_gradS_zero fun h' => hy (closedBall_subset_ball (by linarith) (hwt h'))
  have hf0 : ∀ y ∉ ball (0 : E) R, f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h' => hy (hfR h')
  have hf0' : ∀ y ∉ ball (0 : E) (3 * R), f y = 0 := fun y hy =>
    hf0 y fun h' => hy (ball_subset_ball (by linarith) h')
  set e : E → E := fun x => V x - f x - Flat.heatPot_gradS w x with he
  have hec : Continuous e := (hV.test.smooth.continuous.sub hfs.continuous).sub hgw
  have he0 : ∀ y ∉ ball (0 : E) (3 * R), e y = 0 := fun y hy => by
    simp only [he]; rw [hV.off hR hy, hf0' y hy, hgw0 y hy]; simp
  -- the source is integrated over the larger ball
  have h1 : ⟪q, 𝓜.toV χ⟫_ℝ = ∫ y in ball (0 : E) ρ, ⟪f y, ph y⟫_ℝ := by
    rw [hq]
    symm
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
      (ball_subset_ball (by linarith [hs.hρ])) fun y hy => by rw [hf0 y hy.2, inner_zero_left]
  have hWc : ContinuousOn (fun y => mat G y - 1) (closedBall 0 (3 * R)) :=
    (hs.hW.smooth_W.sub contDiffOn_const).continuousOn.mono hs.closed
  have hE : ContinuousOn (fun y => (mat G y - 1) (V y)) (closedBall 0 (3 * R)) :=
    hWc.clm_apply hV.test.smooth.continuous.continuousOn
  have i1 := pulse_int_pair (ρ := ρ) hE hphc fun y hy => by rw [hV.off hR hy, map_zero]
  have i2 := pulse_int_pair (ρ := ρ) hec.continuousOn hphc he0
  have i3 := pulse_int_pair (ρ := ρ) hfs.continuous.continuousOn hphc hf0'
  have i4 := pulse_int_pair (ρ := ρ) hgw.continuousOn hphc hgw0
  have h2 : ∫ y in ball (0 : E) ρ, ⟪mat G y (V y), ph y⟫_ℝ
      = (∫ y in ball (0 : E) ρ, ⟪(mat G y - 1) (V y), ph y⟫_ℝ)
        + (∫ y in ball (0 : E) ρ, ⟪e y, ph y⟫_ℝ) + (∫ y in ball (0 : E) ρ, ⟪f y, ph y⟫_ℝ) := by
    have h3 := defect_grad_ball hws ((isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_tsupport _) hwt) (hwt.trans hwρ) hph hdiv
    have a1 := integral_add i1 i2
    have a2 := integral_add (i1.add i2) i3
    have a3 := integral_add ((i1.add i2).add i3) i4
    simp only [Pi.add_apply] at a1 a2 a3
    rw [h3, add_zero] at a3
    rw [← a1, ← a2, ← a3]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [← inner_add_left]
    congr 1
    simp only [he, _root_.sub_apply]
    change _ = mat G y (V y) - V y + _ + _ + _
    abel
  have h4 : ⟪𝓜.j (pulse_field 𝓜 ℓ ρ Φ G R (A 0)), 𝓜.toH χ⟫_ℝ - ℓ ^ 2 * ⟪q, 𝓜.toV χ⟫_ℝ
      = ℓ ^ 2 * ((∫ y in ball (0 : E) ρ, ⟪(mat G y - 1) (V y), ph y⟫_ℝ)
        + ∫ y in ball (0 : E) ρ, ⟪e y, ph y⟫_ℝ) := by
    rw [pulse_field, defect_ofField_l2 𝓜 h (hV.ball hR hs.hρ) χ, h1, ← hphd, h2]
    ring
  have b1 := pulse_zero_pair hs hph hA hC hCR hN hf ht
  have b2 := pulse_n_pair hs.h3 hec.continuousOn hphc he0
  have n1 : pulse_n (3 * R) ph ≤ 2 * ℓ⁻¹ * ‖𝓜.toH χ‖ := pulse_test_zero 𝓜 h hs.h3 χ
  have n2 : pulse_n (3 * R) (Flat.grad ph) ≤ Ct * (‖𝓜.toV χ‖ + ℓ⁻¹ * ‖𝓜.toH χ‖) :=
    hgrad p ℓ ρ A₀ Φ G h hAℓ (3 * R) hs.h3 χ
  have z1 := pulse_n_nonneg (r := 3 * R) ph
  have z2 := pulse_n_nonneg (r := 3 * R) (Flat.grad ph)
  have z3 := pulse_n_nonneg (r := 3 * R) e
  have p1 : 0 ≤ t ^ (1 / 4 : ℝ) := Real.rpow_nonneg ht.1.le _
  have p2 : t ^ (1 / 4 : ℝ) ≤ t ^ (-(1 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num)
  have p3 : 0 ≤ R ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hR.le _
  have hH := norm_nonneg (𝓜.toH χ)
  have hVn := norm_nonneg (𝓜.toV χ)
  have hK0 : 0 ≤ 5 * CR + 48 * ‖Flat.pulse_curlL‖ * C := by positivity
  rw [h4, abs_mul, abs_of_nonneg (sq_nonneg ℓ)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg ℓ)).trans ?_
  have hPb' : pulse_n (3 * R) e ≤ C * R ^ (-(1 / 2) : ℝ) * N := hPb
  generalize pulse_n (3 * R) e = g at b2 hPb' z3
  generalize pulse_n (3 * R) ph = a at b1 b2 n1 z1
  generalize pulse_n (3 * R) (Flat.grad ph) = d at b1 n2 z2
  generalize t ^ (1 / 4 : ℝ) = T' at b1 p1 p2 ⊢
  generalize t ^ (-(1 / 4) : ℝ) = T at b1 p2 ⊢
  generalize R ^ (-(1 / 2) : ℝ) = r at hPb' p3 ⊢
  generalize κ * (3 * R) = k at b1 hκR ⊢
  generalize 5 * CR + 48 * ‖Flat.pulse_curlL‖ * C = K at b1 hK0 ⊢
  generalize ‖𝓜.toH χ‖ = H at n1 n2 hH ⊢
  generalize ‖𝓜.toV χ‖ = Y at n2 hVn ⊢
  have hT : 0 ≤ T := p1.trans p2
  have hiH : 0 ≤ ℓ⁻¹ * H := by positivity
  have c1 : T * a + T' * (a + d) ≤ (4 + Ct) * (T * (ℓ⁻¹ * H) + T' * Y) := by
    have q1 : T * a ≤ T * (2 * (ℓ⁻¹ * H)) :=
      mul_le_mul_of_nonneg_left (n1.trans_eq (by ring)) hT
    have q2 : T' * (a + d) ≤ T' * ((2 + Ct) * (ℓ⁻¹ * H) + Ct * Y) :=
      mul_le_mul_of_nonneg_left (by linarith) p1
    have q3 : T' * ((2 + Ct) * (ℓ⁻¹ * H)) ≤ T * ((2 + Ct) * (ℓ⁻¹ * H)) :=
      mul_le_mul_of_nonneg_right p2 (by positivity)
    have q4 : 0 ≤ T' * Y := by positivity
    linarith
  have c2 : k * N * K * (T * a + T' * (a + d))
      ≤ k * N * K * ((4 + Ct) * (T * (ℓ⁻¹ * H) + T' * Y)) :=
    mul_le_mul_of_nonneg_left c1 (by positivity)
  have c3 : g * a ≤ C * r * N * (2 * ℓ⁻¹ * H) := by gcongr
  calc _ ≤ ℓ ^ 2 * (k * N * K * ((4 + Ct) * (T * (ℓ⁻¹ * H) + T' * Y))
        + C * r * N * (2 * ℓ⁻¹ * H)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (b1.trans c2) (b2.trans c3)) (sq_nonneg ℓ)
    _ = _ := by field_simp; ring

end ClosedNS
