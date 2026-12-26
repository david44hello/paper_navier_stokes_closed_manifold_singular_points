-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.DataPulse.Flat
public import ClosedNS.DataPulse.Energy
public import ClosedNS.Pulse.Assemble

/-!
# Comparison with the heat flow of the manifold for smooth data

The localized field of smooth solenoidal data, moved to the manifold, is close to the heat flow of
the data that are moved to the manifold, with a bound that holds down to time zero.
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

/-- The localized field against the heat flow of its initial value. -/
theorem dataPulse_flow (hS : IsHeat 𝓜 S D) (h : IsScaledChart p ℓ ρ A₀ Φ G)
    (hs : pulse_Size ℓ ρ κ R B (mat G) fun y => (dens G y)⁻¹) {CA C CR N : ℝ} {e : E → E}
    (hA : Flat.IsHeatPotential CA e (Flat.pulse_pot e)) (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hN : 0 ≤ N)
    (hf : Flat.dataPulse_IsFlat C CR R e N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot e t)
      - S (ℓ ^ 2 * t) (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot e 0))‖
      ≤ 4 * (1 + B) * (C * R ^ (-(5 / 2) : ℝ)
        + 9 * ‖Flat.pulse_curlL‖ * pulse_K B * (κ * (3 * R)) * CR + ℓ * CR) * N := by
  have hR := hs.hR0
  have hℓ := hs.hℓ
  have hB0 := hs.hB0
  have hκR : 0 ≤ κ * (3 * R) := mul_nonneg hs.hκ (by linarith)
  have hK0 := pulse_K_nonneg hB0
  have hL0 := norm_nonneg Flat.pulse_curlL
  have p1 : 0 ≤ R ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hR.le _
  set P := Flat.pulse_pot e with hP
  set b := 2 * (1 + B) * (C * R ^ (-(5 / 2) : ℝ)
    + 9 * ‖Flat.pulse_curlL‖ * pulse_K B * (κ * (3 * R)) * CR + ℓ * CR) * N with hb
  have hb0 : 0 ≤ b := by positivity
  rcases ht.1.eq_or_lt with h0 | h0
  · have e1 : ∀ x : 𝓜.V, S 0 x = x := fun x => by rw [hS.S_zero]; rfl
    rw [← h0, mul_zero, e1, sub_self, norm_zero]
    positivity
  obtain ⟨c1, c2⟩ := pulse_field_cont 𝓜 h hs hA
  have hα : ∀ s, 0 ≤ s → pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_B P s)
      = pulse_field 𝓜 ℓ ρ Φ G R (P s) := fun s hs => by rw [Flat.pulse_B_eq P hs]
  have hw : ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ χ : Sol M,
      |(ℓ ^ 2)⁻¹ * ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G (Flat.pulse_Vt P 0 R σ))), 𝓜.toH χ⟫_ℝ
        + ⟪pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_B P σ), 𝓜.toV χ⟫_ℝ|
        ≤ ℓ⁻¹ * b * ‖𝓜.toH χ‖ := fun σ hσ χ => by
    rw [hα σ hσ.1.le]
    have hσ' : σ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hσ
    refine (dataPulse_weak 𝓜 h hs hA hσ.1.le χ).trans ?_
    have m1 := hf.b_res σ hσ'
    have m2 := hf.b_zero σ hσ'
    have m3 := hf.b_grad σ hσ'
    have m4 := hf.b_two σ hσ'
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (norm_nonneg _)
    calc _ ≤ 2 * (1 + B) * (C * R ^ (-(5 / 2) : ℝ) * N
          + 3 * ‖Flat.pulse_curlL‖ * pulse_K B * (κ * (3 * R)) * (CR * N + CR * N + CR * N)
          + ℓ * (CR * N)) := by gcongr
      _ = _ := by rw [hb]; ring
  have hd := pulse_duhamel 𝓜 hS hℓ (b₁ := b) (b₂ := 0) hb0 le_rfl c1.continuousOn c2.continuousOn
    (fun s hs1 χ => pulse_field_deriv 𝓜 h hs hA hs1 χ)
    (fun σ hσ χ => by simpa using hw σ hσ χ)
    (fun σ hσ χ => by simpa using hw σ hσ χ) t ⟨h0, ht.2⟩
  rw [hα t ht.1, hα 0 le_rfl] at hd
  refine hd.trans (le_of_eq ?_)
  rw [hb]
  ring

/-- The localized field at time zero against the data. -/
theorem dataPulse_start (h : IsScaledChart p ℓ ρ A₀ Φ G)
    (hs : pulse_Size ℓ ρ κ R B (mat G) fun y => (dens G y)⁻¹) {CA C CR N : ℝ} {e : E → E}
    (hA : Flat.IsHeatPotential CA e (Flat.pulse_pot e)) (he : Flat.IsTestField (ball 0 R) e)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hf : Flat.dataPulse_IsFlat C CR R e N) :
    ‖pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot e 0) - 𝓜.ofField (push ℓ ρ Φ G e)‖
      ≤ (1 + B) * (3 * ‖Flat.pulse_curlL‖ * (C * R ^ (-(5 / 2) : ℝ))
        + 12 * ‖Flat.pulse_curlL‖ * (κ * (3 * R)) * (CR + C) + ℓ * CR) * N := by
  have hR := hs.hR0
  have hℓ := hs.hℓ
  have hB0 := hs.hB0
  have hκR : 0 ≤ κ * (3 * R) := mul_nonneg hs.hκ (by linarith)
  have hL0 := norm_nonneg Flat.pulse_curlL
  have hV := pulse_in_V (hA.smooth 0 le_rfl) hR
  have hE : pulse_In R e := ⟨Flat.pulse_test_univ he,
    he.support.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)⟩
  rw [pulse_field, defect_ofField_sub 𝓜 h (hV.ball hR hs.hρ) (hE.ball hR hs.hρ)]
  refine (dataPulse_energy 𝓜 h hs (hV.sub_field hE)).trans ?_
  have m1 := hf.b_init
  have m2 := hf.b_init_grad
  have p2 : R ^ (-(5 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs.hR (by norm_num)
  have m3 : C * R ^ (-(5 / 2) : ℝ) * N ≤ C * 1 * N := by gcongr
  have m4 := m2.trans m3
  calc _ ≤ (1 + B) * (3 * ‖Flat.pulse_curlL‖ * (C * R ^ (-(5 / 2) : ℝ) * N)
        + 12 * ‖Flat.pulse_curlL‖ * (κ * (3 * R)) * (CR * N + C * 1 * N) + ℓ * (CR * N)) := by
        gcongr
    _ = _ := by ring

/-- The comparison with the heat flow of the manifold, with all constants. -/
theorem dataPulse_smooth (hS : IsHeat 𝓜 S D) {CA : ℝ}
    {Es : Submodule ℝ (E → E)} {r : ℝ} (hEs : ∀ e ∈ Es, Flat.IsTestField (ball 0 r) e)
    {𝒥 : Es →ₗ[ℝ] Flat.Xs univ} (hP : ∀ f : E → E, ContDiff ℝ ∞ f → HasCompactSupport f →
      Flat.IsHeatPotential CA f (Flat.pulse_pot f)) {C : ℝ} (hC : 0 < C)
    (hflat : ∀ R : ℝ, 1 ≤ R → r ≤ R → ∃ CR : ℝ, 0 < CR ∧
      ∀ e : Es, Flat.dataPulse_IsFlat C CR R e ‖𝒥 e‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → r ≤ R → ∃ CR : ℝ, 0 < CR ∧
    ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E),
      IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → 4 * R ≤ ρ → A * ℓ * R ≤ 1 →
      ∀ e : Es, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot e t)
          - S (ℓ ^ 2 * t) (𝓜.ofField (push ℓ ρ Φ G e))‖
          ≤ (C * R ^ (-(5 / 2) : ℝ) + CR * ((A + 1) * ℓ)) * ‖𝒥 e‖ := by
  obtain ⟨Cm, hCm, hmet⟩ := defect_metric (M := M)
  have hL0 := norm_nonneg Flat.pulse_curlL
  obtain ⟨K, hK, hK0⟩ : ∃ K, K = pulse_K (3 * Cm) ∧ 0 ≤ K :=
    ⟨_, rfl, pulse_K_nonneg (by positivity)⟩
  refine ⟨(1 + 3 * Cm) * (4 + 3 * ‖Flat.pulse_curlL‖) * C, by positivity, fun R hR hr => ?_⟩
  obtain ⟨CR, hCR, hb⟩ := hflat R hR hr
  have hR0 : 0 < R := by linarith
  refine ⟨(1 + 3 * Cm) * (4 * (9 * ‖Flat.pulse_curlL‖ * K * (3 * Cm * R) * CR + CR)
    + (12 * ‖Flat.pulse_curlL‖ * (3 * Cm * R) * (CR + C) + CR)), by positivity, ?_⟩
  intro p ℓ ρ A Φ G h hℓ hρ hA e t ht
  obtain ⟨-, hs⟩ := pulse_size hCm hmet h hℓ hR hρ hA
  have he := hEs e e.2
  have hPe := hP e he.smooth he.compact
  have hℓ0 := h.scale_pos
  have hA0 := h.const_pos
  have hN := norm_nonneg (𝒥 e)
  have he' : Flat.IsTestField (ball 0 R) (e : E → E) :=
    ⟨he.smooth, he.compact, he.support.trans (ball_subset_ball hr), he.div_free⟩
  have h1 := dataPulse_flow 𝓜 hS h hs hPe hC.le hCR.le hN (hb e) ht
  have h2 := dataPulse_start 𝓜 h hs hPe he' hC.le hN (hb e)
  rw [← hK] at h1
  have h3 : ‖S (ℓ ^ 2 * t) (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot e 0))
      - S (ℓ ^ 2 * t) (𝓜.ofField (push ℓ ρ Φ G e))‖
      ≤ ‖pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot e 0) - 𝓜.ofField (push ℓ ρ Φ G e)‖ := by
    rw [← map_sub]
    refine ((S (ℓ ^ 2 * t)).le_opNorm _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (hS.S_norm _ (mul_nonneg (sq_nonneg ℓ) ht.1))
  have htri := norm_add_le (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot e t)
    - S (ℓ ^ 2 * t) (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot e 0)))
    (S (ℓ ^ 2 * t) (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot e 0))
      - S (ℓ ^ 2 * t) (𝓜.ofField (push ℓ ρ Φ G e)))
  rw [sub_add_sub_cancel] at htri
  refine htri.trans ((add_le_add h1 (h3.trans h2)).trans ?_)
  have q4 : A * ℓ ≤ (A + 1) * ℓ := by gcongr; linarith
  have q5 : ℓ ≤ (A + 1) * ℓ := le_mul_of_one_le_left hℓ0.le (by linarith)
  have q6 : 0 < A * ℓ := by positivity
  have q7 : Cm * (A * ℓ) * (3 * R) ≤ 3 * Cm * R * ((A + 1) * ℓ) := by
    calc _ = 3 * Cm * R * (A * ℓ) := by ring
      _ ≤ _ := by gcongr
  have q8 : 0 ≤ Cm * (A * ℓ) * (3 * R) := by positivity
  have p1 : 0 ≤ R ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hR0.le _
  generalize (A + 1) * ℓ = lam at q4 q5 q7 ⊢
  generalize Cm * (A * ℓ) * (3 * R) = k at q7 q8 ⊢
  generalize R ^ (-(5 / 2) : ℝ) = x at p1 ⊢
  generalize ‖𝒥 e‖ = N at hN ⊢
  generalize ‖Flat.pulse_curlL‖ = L at hL0 ⊢
  calc _ ≤ 4 * (1 + 3 * Cm) * (C * x + 9 * L * K * (3 * Cm * R * lam) * CR + lam * CR) * N
        + (1 + 3 * Cm) * (3 * L * (C * x) + 12 * L * (3 * Cm * R * lam) * (CR + C) + lam * CR)
          * N := by gcongr
    _ = _ := by ring

end ClosedNS
