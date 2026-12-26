-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect
public import ClosedNS.DataPulse
public import ClosedNS.AbstractGlue
public import ClosedNS.Scaled.Chart
public import ClosedNS.Scaled.Solve

/-!
# The flow near the sum of the shrinking profiles

What the proof uses of Proposition 5.2: for some arbitrarily large radius `R` and all small scales `ℓ` a
solution near the sum of the localized profiles, in the time variable `s = t / ℓ²` and for the field
multiplied by `ℓ^(1/2)`. Here `t` is the time at viscosity one.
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
  [MeasurableSpace M] [BorelSpace M]

variable [CompactSpace M] [T2Space M]

variable (𝓜 : EnergyModel M) {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V} {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V}
  {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {Z : 𝓜.V →L[ℝ] 𝓜.V}

/-- For every `η` there are a radius `R`, a cutoff of the profile and a scale `ℓ₀` such that for all
smaller scales and all separated centers there is a solution `α + z` of the scaled integral
equation, where `α` is the sum of the cut off profiles and `z` is small with a better rate. The
constants `κ`, `Cc` and the space `Es` do not depend on `η`. -/
theorem exists_scaled_solution (hAB1 : Flat.AlpogeBuckmaster_4_1_and_4_2)
    (hAB3 : Flat.AlpogeBuckmaster_4_3) (hPV : Flat.PineauVicol_9_1) (P : Flat.Profile)
    (hS : IsHeat 𝓜 S D) (hQ : IsSource 𝓜 Q) (hc : SmoothEndo c) (hZ : IsZeroOrder 𝓜 c Z) (N : ℕ)
    (hN : 1 ≤ N) {A : ℝ} (hA : 0 < A) :
    ∃ (κ Cc : ℝ) (Es : Submodule ℝ (E → E)), 0 < κ ∧ κ < 1 / 4 ∧ 0 < Cc ∧
      FiniteDimensional ℝ Es ∧ (∀ e ∈ Es, Flat.IsTestField univ e) ∧
      ∀ η R₁ : ℝ, 0 < η → ∃ (R ℓ₀ ε : ℝ) (a : ℝ → E → E) (ϖ : ℝ → E → ℝ), 1 ≤ R ∧ R₁ ≤ R ∧
        0 < ℓ₀ ∧ ℓ₀ ≤ 1 ∧ 0 < ε ∧ Flat.IsGoodCutoff P Cc R a ϖ ∧
        (∀ e ∈ Es, Flat.IsTestField (ball 0 R) e) ∧
        ∀ (p : Fin N → M) (ℓ ρ : ℝ) (Φ : Fin N → E → M) (G : Fin N → E → E →L[ℝ] E),
          (∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) → ℓ ≤ ℓ₀ → 4 * R ≤ ρ →
          (Pairwise fun i j => Disjoint (Φ i '' ball 0 (4 * R)) (Φ j '' ball 0 (4 * R))) →
          ∀ v₀ : 𝓜.V, ‖v₀‖ ≤ ε → ∃ (γ : Fin N → E → E) (z : ℝ → 𝓜.V), (∀ j, γ j ∈ Es) ∧
            (∀ j, (Flat.gradNorm (γ j)).toReal ≤ η) ∧ ContinuousOn z (Ico 0 1) ∧
            (∀ s ∈ Ico (0 : ℝ) 1, ‖z s‖ ≤ η * (1 - s) ^ (κ - 1 / 4)) ∧
            ∀ v : ℝ → 𝓜.V, (∀ s, v s = ∑ j, 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a s)) + z s) →
              v 0 = v₀ + ∑ j, 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a 0 + γ j)) ∧
              ∀ s ∈ Ico (0 : ℝ) 1, v s = S (ℓ ^ 2 * s) (v 0)
                + ∫ σ in (0 : ℝ)..s, (ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (v σ) (v σ))
                  + ℓ ^ 2 • D (ℓ ^ 2 * (s - σ)) (Z (v σ))) := by
  -- the bounds of `Q` and `Z`, which are determined by their values on smooth fields
  obtain ⟨Q', CQ, hQ', _, hQ'_bound⟩ := exists_source 𝓜 hS
  have hQ_eq : Q = Q' := scaled_isSource_eq 𝓜 hQ hQ'
  have hQ_bound : ∀ t, 0 < t → ∀ v w, ‖D t (Q v w)‖ ≤ CQ * t ^ (-(3 / 4) : ℝ) * ‖v‖ * ‖w‖ := by
    simpa [hQ_eq] using hQ'_bound
  obtain ⟨Z', _, CZ, hZ', hCZ, _, hZ'_bound⟩ := exists_zeroOrder 𝓜 hS hc
  have hZ_eq : Z = Z' := scaled_isZeroOrder_eq 𝓜 hZ hZ'
  have hZ_bound : ∀ t, 0 < t → ∀ v, ‖D t (Z v)‖ ≤ CZ * t ^ (-(1 / 2) : ℝ) * ‖v‖ := by
    simpa [hZ_eq] using hZ'_bound
  -- the flat data, and the right inverse of the linearized equation
  obtain ⟨vel, CS, S', N', K', hvel, h'⟩ := scaled_exists_flat_flow
  obtain ⟨Qf, hQf⟩ := Flat.exists_sourceMap vel
  obtain ⟨𝒰, Cu, hU, _, _, hU_bound⟩ := Flat.glue_exists_whole hAB1 hvel h' hQf P
  obtain ⟨κ, Es, 𝒥, Cz, R₀, hκ, hκ1, hEs_fd, hR₀_ge, h𝒥_inj, hinv⟩ :=
    Flat.glue_exists_inverse hAB3 hvel h' hQf hU
  obtain ⟨Cc, hCc, hgood⟩ := Flat.exists_goodCutoff hPV hAB1 P
  have hEs_R₀ : ∀ e ∈ Es, Flat.IsTestField (ball 0 R₀) e := fun e he =>
    scaled_testField_mono (Metric.ball_subset_ball (by linarith [hR₀_ge])) (hinv.test ⟨e, he⟩)
  have hEs_univ : ∀ e ∈ Es, Flat.IsTestField univ e := fun e he =>
    scaled_testField_mono (subset_univ _) (hEs_R₀ e he)
  obtain ⟨Γ, _, _, _, dX, e, inv, hdX, h𝒥_symm, hinv_norm, hinv_eq⟩ :=
    scaled_inv_props h𝒥_inj hinv
  -- the constants that do not depend on `η`, `R` and `ℓ`
  obtain ⟨Cτ, _, hτ_ex⟩ := exists_tau 𝓜 hS
  obtain ⟨CΘ, hCΘ, hΘ_ex⟩ := exists_theta 𝓜
  obtain ⟨C_dat, hC_dat, hdat_bound⟩ :=
    scaled_ofField_push_bound 𝓜 hvel hR₀_ge
  obtain ⟨C_def, hC_def, hdef_ex⟩ := profile_defect 𝓜 hS hQ P Cc N hN
  obtain ⟨C_VZ, hC_VZ, hVZ_ex⟩ := exists_pulse 𝓜 hS hvel h' hQf
  obtain ⟨C_VE, hC_VE, hVE_ex⟩ :=
    exists_dataPulse 𝓜 hS hvel h' hQf Es hEs_R₀ 𝒥 hinv.J_eq
  obtain ⟨A_log, hA_log0, hA_log⟩ := Flat.convolution_bound_log (X := 𝓜.V) hκ hκ1
  let Kα : ℝ := √Cc + Cu
  let C : ℝ := max 1 (max Cz (max CS (max (2 * ‖Qf‖ * Kα)
    (max Cτ (max (CΘ * Kα) (max C_dat CQ))))))
  have h1C : 1 ≤ C := le_max_left _ _
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h1C
  have hCzC : Cz ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCSC : CS ≤ C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hQfC : 2 * ‖Qf‖ * Kα ≤ C :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCτC : Cτ ≤ C :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hCΘC : CΘ * Kα ≤ C :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCdatC : C_dat ≤ C :=
    ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hCQC : CQ ≤ C :=
    ((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  -- the size of the errors that the abstract argument allows
  obtain ⟨err₀, herr₀, hglue⟩ := abstract_glue hκ hκ1 hC N
  refine ⟨κ, Cc, Es, hκ, hκ1, hCc, hEs_fd, hEs_univ, ?_⟩
  -- the choice of `ε`, of the radius and then of the scale
  intro η R₁ hη
  obtain ⟨ε_g, hε_g, hglue_η⟩ := hglue η hη
  let ε : ℝ := min (ε_g / 4) η
  have hε : 0 < ε := lt_min (by positivity) hη
  have hε_le_g : ε ≤ ε_g / 4 := min_le_left _ _
  have hε_le_η : ε ≤ η := min_le_right _ _
  let M_R : ℝ := max (2 * ‖Qf‖ * √Cc) (max C_VZ (max C_VE C_def))
  have hM_R : 0 < M_R :=
    lt_of_lt_of_le hC_VZ ((le_max_left _ _).trans (le_max_right _ _))
  let δ_R : ℝ := min (err₀ / 2) (ε_g / 4)
  have hδ_R : 0 < δ_R := lt_min (by positivity) (by positivity)
  let R : ℝ := max 1 (max R₁ (max R₀ ((M_R / δ_R) ^ 2)))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRR₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRR₀ : R₀ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hR_sq : (M_R / δ_R) ^ 2 ≤ R :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hR_inv_half : R ^ (-(1 / 2) : ℝ) ≤ δ_R / M_R := by
    have hsqrt : M_R / δ_R ≤ √R := Real.le_sqrt_of_sq_le hR_sq
    rw [Real.rpow_neg hR_pos.le, ← Real.sqrt_eq_rpow]
    calc (√R)⁻¹ ≤ (M_R / δ_R)⁻¹ := inv_anti₀ (div_pos hM_R hδ_R) hsqrt
      _ = δ_R / M_R := inv_div M_R δ_R
  have hR_err_close : 2 * ‖Qf‖ * √Cc * R ^ (-(1 / 2) : ℝ) ≤ err₀ :=
    (mul_le_mul (le_max_left _ _) hR_inv_half (Real.rpow_nonneg hR_pos.le _) hM_R.le).trans
      ((le_of_eq (mul_div_cancel₀ δ_R hM_R.ne')).trans
        ((min_le_left _ _).trans (half_le_self herr₀.le)))
  have hR_err_VZ : C_VZ * R ^ (-(1 / 2) : ℝ) ≤ err₀ / 2 :=
    (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hR_inv_half
      (Real.rpow_nonneg hR_pos.le _) hM_R.le).trans
      ((le_of_eq (mul_div_cancel₀ δ_R hM_R.ne')).trans (min_le_left _ _))
  have hR_err_VE : C_VE * R ^ (-(5 / 2) : ℝ) ≤ err₀ / 2 := by
    have hpow : R ^ (-(5 / 2) : ℝ) ≤ R ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    exact (mul_le_mul_of_nonneg_left hpow hC_VE.le).trans
      ((mul_le_mul (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        hR_inv_half (Real.rpow_nonneg hR_pos.le _) hM_R.le).trans
        ((le_of_eq (mul_div_cancel₀ δ_R hM_R.ne')).trans (min_le_left _ _)))
  have hR_err_def : C_def * R ^ (-(3 / 2) : ℝ) ≤ ε_g / 4 := by
    have hpow : R ^ (-(3 / 2) : ℝ) ≤ R ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    exact (mul_le_mul_of_nonneg_left hpow hC_def.le).trans
      ((mul_le_mul (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        hR_inv_half (Real.rpow_nonneg hR_pos.le _) hM_R.le).trans
        ((le_of_eq (mul_div_cancel₀ δ_R hM_R.ne')).trans (min_le_right _ _)))
  obtain ⟨a, ϖ, ha⟩ := hgood R hR1
  obtain ⟨CR_def, hCR_def, hdef_R⟩ := hdef_ex R hR1
  obtain ⟨CR_VZ, hCR_VZ, hVZ_R⟩ := hVZ_ex R hR1
  obtain ⟨CR_VE, hCR_VE, hVE_R⟩ := hVE_ex R hR1 hRR₀
  let K_ℓ : ℝ := max 1 (max (A * R) (max (CR_VZ * (A + 1))
    (max (CR_VZ * Kα * (A + 1)) (max (CR_VE * (A + 1))
      (max (CR_VE * Kα * (A + 1)) (max CZ
        (max (CR_def * (A + 1)) (A_log * CZ * C_def))))))))
  have h1K_ℓ : 1 ≤ K_ℓ := le_max_left _ _
  have hK_ℓ : 0 < K_ℓ := lt_of_lt_of_le zero_lt_one h1K_ℓ
  let δ_ℓ : ℝ := min 1 (min (err₀ / 2) (ε_g / 4))
  have hδ_ℓ : 0 < δ_ℓ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ_ℓ1 : δ_ℓ ≤ 1 := min_le_left _ _
  let ℓ₀ : ℝ := δ_ℓ / K_ℓ
  have hℓ₀_pos : 0 < ℓ₀ := div_pos hδ_ℓ hK_ℓ
  have hℓ₀_le : ℓ₀ ≤ 1 := (div_le_one hK_ℓ).mpr (hδ_ℓ1.trans h1K_ℓ)
  have hEs_R : ∀ e ∈ Es, Flat.IsTestField (ball 0 R) e := fun e he =>
    scaled_testField_mono (Metric.ball_subset_ball hRR₀) (hEs_R₀ e he)
  obtain ⟨αf, ΘU, ΘX, hΘU_eq, hαf0, hαf_cont, hαf_bound, hΘX_van, hΘU_cont, hΘU_norm,
      hΘX_cont, hΘX_norm, hΘ_close, hΘX_apply⟩ :=
    scaled_flat_theta hvel hQf hU hU_bound hCc hR1 ha.cutoff hQfC hR_err_close
  refine ⟨R, ℓ₀, ε, a, ϖ, hR1, hRR₁, hℓ₀_pos, hℓ₀_le, hε, ha, hEs_R, ?_⟩
  -- the centers, the scale and the initial value
  intro p ℓ ρ Φ G hchart hℓ_le h4Rρ hdisj v₀ hv₀
  have hℓ_le_1 : ℓ ≤ 1 := hℓ_le.trans hℓ₀_le
  have hRρ : R ≤ ρ := by linarith [h4Rρ, hR_pos]
  have hℓ_pos : 0 < ℓ := (hchart ⟨0, hN⟩).scale_pos
  have hscale : ∀ K : ℝ, K ≤ K_ℓ → K * ℓ ≤ δ_ℓ := fun K hK =>
    (mul_le_mul hK hℓ_le hℓ_pos.le hK_ℓ.le).trans (le_of_eq (mul_div_cancel₀ δ_ℓ hK_ℓ.ne'))
  have hAℓR : A * ℓ * R ≤ 1 := by
    rw [mul_right_comm]
    exact (hscale (A * R) ((le_max_left _ _).trans (le_max_right _ _))).trans hδ_ℓ1
  have hℓ_VZ : CR_VZ * ((A + 1) * ℓ) ≤ err₀ / 2 := by
    rw [← mul_assoc]
    exact (hscale (CR_VZ * (A + 1))
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have hℓ_VZ_ag : CR_VZ * Kα * ((A + 1) * ℓ) ≤ err₀ := by
    rw [← mul_assoc]
    exact ((hscale (CR_VZ * Kα * (A + 1))
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _))).trans
      ((min_le_right _ _).trans (min_le_left _ _))).trans (half_le_self herr₀.le)
  have hℓ_VE : CR_VE * ((A + 1) * ℓ) ≤ err₀ / 2 := by
    rw [← mul_assoc]
    exact (hscale (CR_VE * (A + 1))
      (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _))).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have hℓ_VE_ag : CR_VE * Kα * ((A + 1) * ℓ) ≤ err₀ := by
    rw [← mul_assoc]
    exact ((hscale (CR_VE * Kα * (A + 1))
      ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))).trans
      ((min_le_right _ _).trans (min_le_left _ _))).trans (half_le_self herr₀.le)
  have hℓ_CZ : CZ * ℓ ≤ err₀ :=
    ((hscale CZ
      (((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _))).trans
      ((min_le_right _ _).trans (min_le_left _ _))).trans (half_le_self herr₀.le)
  have hℓ_def : CR_def * ((A + 1) * ℓ) ≤ ε_g / 4 := by
    rw [← mul_assoc]
    exact (hscale (CR_def * (A + 1))
      ((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _))).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  have hℓ_log : A_log * CZ * C_def * ℓ ≤ ε_g / 4 :=
    (hscale (A_log * CZ * C_def)
      ((((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _))).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  -- the operators at the centers
  have hτ_all := fun j => hτ_ex (p j) ℓ ρ A (Φ j) (G j) R (hchart j) hR_pos hRρ
  let τ : Fin N → Flat.L32 →L[ℝ] 𝓜.V := fun j => (hτ_all j).choose
  have hτ_is : ∀ j, IsTau 𝓜 ℓ (Φ j) (G j) R (τ j) := fun j => (hτ_all j).choose_spec.1
  have hτ_bound : ∀ j, ∀ t, 0 < t → ∀ f,
      ‖ℓ ^ 2 • D (ℓ ^ 2 * t) (τ j f)‖ ≤ Cτ * t ^ (-(3 / 4) : ℝ) * ‖f‖ :=
    fun j => (hτ_all j).choose_spec.2
  obtain ⟨ΘY, hΘY_is, hΘY_van, hΘY_zero, hΘY_cont_op, hΘY_norm⟩ :=
    scaled_exists_theta_family 𝓜 ha.cutoff hchart hℓ_le_1 hR_pos hRρ hAℓR hCΘ hCΘC
      hΘ_ex hαf_cont hαf0 hαf_bound
  obtain ⟨VZ, hVZ_cont, hVZ_near, hVZ_agree, hVZ_other⟩ :=
    scaled_exists_VZ_props 𝓜 ha.cutoff hR_pos hαf0 hαf_bound hchart hA hℓ_pos hℓ_le_1
      h4Rρ hAℓR hdisj hτ_is hΘX_apply hΘY_is hΘY_zero hC_VZ hCR_VZ hR_err_VZ hℓ_VZ
      hℓ_VZ_ag hVZ_R
  obtain ⟨datY, VE, hdatY_apply, hdatY_norm, hVE_cont, hVE_near, hVE_agree, hVE_other⟩ :=
    scaled_exists_datY_VE 𝓜 hS hinv.J_eq hdX e h𝒥_symm hR_pos hRR₀ hEs_R₀ ha.cutoff
      hαf0 hαf_bound hchart hA hℓ_pos hℓ_le_1 h4Rρ hRρ hAℓR hdisj hΘX_apply hΘY_is
      hΘY_zero hC_dat hCdatC hCR_VE hR_err_VE hℓ_VE hℓ_VE_ag hdat_bound hVE_R
  obtain ⟨B, L, hB_apply, hB_norm, hB_cont, hL_apply, hL_norm, hL_cont⟩ :=
    scaled_exists_BL_props 𝓜 hS hℓ_pos hCQC herr₀ hℓ_CZ hQ_bound hZ_bound
  let restrictOp := LpToLpRestrictCLM E E ℝ (volume : Measure E) (3 / 2) (ball (0 : E) R)ᶜ
  let Zr : Submodule ℝ Flat.L32 := LinearMap.ker restrictOp.toLinearMap
  have hmem_Zr : ∀ f : Flat.L32, f ∈ Zr ↔ Flat.VanishesOff (ball 0 R) f := fun f => by
    change restrictOp f = 0 ↔ Flat.VanishesOff (ball 0 R) f
    exact Flat.response_vanishes_iff measurableSet_ball f
  let KY : Fin N → ℝ → Flat.L32 →L[ℝ] 𝓜.V := fun j t => ℓ ^ 2 • (D (ℓ ^ 2 * t)).comp (τ j)
  have hKY_cont : ∀ j z, ContinuousOn (fun t => KY j t z) (Ioc 0 1) := fun j z =>
    continuousOn_const.smul ((hS.D_cont (τ j z)).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun t ht => mul_pos (sq_pos_of_pos hℓ_pos) ht.1))
  have hKY_norm : ∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, ‖KY j t‖ ≤ C * t ^ (-(3 / 4) : ℝ) := fun j t ht =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le (Real.rpow_nonneg ht.1.le _)) fun f =>
      (hτ_bound j t ht.1 f).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCτC (Real.rpow_nonneg ht.1.le _)) (norm_nonneg f))
  let gd : GlueData κ C err₀ N (Flat.Xs univ) Flat.L32 𝓜.V Γ :=
    { Zr := Zr
      SX := S'
      KX := K'
      ΘU := ΘU
      ΘX := ΘX
      datX := dX
      inv := inv
      SY := fun t => S (ℓ ^ 2 * t)
      KY := KY
      ΘY := ΘY
      datY := datY
      VZ := VZ
      VE := VE
      B := B
      L := L
      Zr_closed := isClosed_eq restrictOp.continuous continuous_const
      ΘX_mem := fun s x => (hmem_Zr _).mpr (hΘX_van s x)
      ΘY_mem := fun j s y => (hmem_Zr _).mpr (hΘY_van j s y)
      inv_norm := fun g => (hinv_norm g).trans (mul_le_mul_of_nonneg_right hCzC (norm_nonneg g))
      inv_eq := fun g t ht => by
        simpa only [hΘU_eq] using hinv_eq g t ht
      SX_cont := fun x => (h'.S_cont x).mono Icc_subset_Ici_self
      SX_norm := fun t ht => (h'.S_norm t ht.1).trans h1C
      datX_norm := (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [hdX, one_mul]).trans h1C
      KX_cont := fun z => (h'.K_cont z).mono Ioc_subset_Ioi_self
      KX_norm := fun t ht => (h'.K_norm t ht.1).trans
        (mul_le_mul_of_nonneg_right hCSC (Real.rpow_nonneg ht.1.le _))
      ΘU_cont := hΘU_cont
      ΘU_norm := hΘU_norm
      ΘX_cont := hΘX_cont
      ΘX_norm := hΘX_norm
      Θ_close := hΘ_close
      SY_cont := fun y => (hS.S_cont y).comp
        (continuous_const.mul continuous_id).continuousOn
        (fun t ht => mul_nonneg (sq_nonneg ℓ) ht.1)
      SY_norm := fun t ht => (hS.S_norm (ℓ ^ 2 * t) (mul_nonneg (sq_nonneg ℓ) ht.1)).trans h1C
      datY_norm := hdatY_norm
      KY_cont := hKY_cont
      KY_norm := hKY_norm
      ΘY_cont := fun j y => (hΘY_cont_op j).clm_apply continuousOn_const
      ΘY_norm := hΘY_norm
      VZ_cont := hVZ_cont
      VZ_near := fun j t ht z hz => hVZ_near j t ht z ((hmem_Zr z).mp hz)
      VZ_agree := fun j t ht s hs z hz => hVZ_agree j t ht s hs z ((hmem_Zr z).mp hz)
      VZ_other := fun i j hij t ht s hs z hz => hVZ_other i j hij t ht s hs z ((hmem_Zr z).mp hz)
      VE_cont := hVE_cont
      VE_near := hVE_near
      VE_agree := hVE_agree
      VE_other := hVE_other
      B_cont := hB_cont
      B_norm := hB_norm
      L_cont := hL_cont
      L_norm := hL_norm }
  -- the right side, the abstract argument, and the solution of the scaled equation
  let α : ℝ → 𝓜.V := fun s => ∑ j, 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a s))
  obtain ⟨hα_cont, hα_bound, hα_def⟩ :=
    hdef_R a ϖ p ℓ ρ A Φ G ha hchart hℓ_le_1 h4Rρ hAℓR hdisj α (fun _ => rfl)
  obtain ⟨g, hg_norm, hI_Lα_all, hg_ev⟩ :=
    scaled_exists_rhs 𝓜 hS hκ1 hℓ_pos hC hCZ hC_def hε_g hA_log hZ_bound
      hB_apply hB_norm hB_cont hL_apply hL_norm hL_cont
      hα_cont hα_bound hα_def hε_le_g hR_err_def hℓ_def hℓ_log hv₀
  obtain ⟨γ_Γ, z_path, hz_norm, hγ_norm, hz_eq⟩ :=
    hglue_η (Flat.Xs univ) Flat.L32 𝓜.V Γ err₀ gd le_rfl g hg_norm
  exact scaled_recover_solution 𝓜 hS hQ hinv.J_eq hdX e h𝒥_symm ha.cutoff hR_pos hEs_R
    hchart hℓ_pos hRρ hC hτ_is (fun _ _ _ => rfl) hKY_norm hKY_cont hΘY_is hΘY_cont_op
    hdatY_apply hB_apply hB_norm hB_cont hL_apply hL_norm hL_cont
    (fun _ => rfl) hα_cont hI_Lα_all hg_ev hz_norm hγ_norm hz_eq

end ClosedNS
