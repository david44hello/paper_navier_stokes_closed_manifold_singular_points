-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Scaled.Data

/-!
# The right side of the equation, and the solution

The error of the profiles as a small path, and the passage from the abstract equation back to the
scaled integral equation.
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

omit [CompactSpace M] [T2Space M] in
/-- The right side of the equation of the correction is a small path. -/
theorem scaled_exists_rhs
    (hS : IsHeat 𝓜 S D)
    {κ ℓ C CZ C_def R CR_def A A_log err₀ ε_g ε : ℝ}
    (hκ1 : κ < 1 / 4) (hℓ_pos : 0 < ℓ) (hC : 0 < C)
    (hCZ : 0 < CZ) (hC_def : 0 < C_def) (hε_g : 0 < ε_g)
    (hA_log : ∀ (f : ℝ → ℝ → 𝓜.V) (M : ℝ), 0 ≤ M →
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) t,
        ‖f t s‖ ≤ M * (t - s) ^ (-(1 / 2) : ℝ) * (1 - s) ^ (-(1 / 2) : ℝ)) →
      ∀ t ∈ Ico (0 : ℝ) 1, ‖∫ s in (0 : ℝ)..t, f t s‖ ≤ A_log * M * (1 - t) ^ (κ - 1 / 4))
    (hZ_bound : ∀ t, 0 < t → ∀ v, ‖D t (Z v)‖ ≤ CZ * t ^ (-(1 / 2) : ℝ) * ‖v‖)
    {B : ℝ → 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V} {L : ℝ → 𝓜.V →L[ℝ] 𝓜.V}
    (hB_apply : ∀ t y y', B t y y' = ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * t) (Q y y'))
    (hB_norm : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y y', ‖B t y y'‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖)
    (hB_cont : ∀ y y', ContinuousOn (fun t => B t y y') (Ioc 0 1))
    (hL_apply : ∀ t y, L t y = ℓ ^ 2 • D (ℓ ^ 2 * t) (Z y))
    (hL_norm : ∀ t ∈ Ioc (0 : ℝ) 1, ‖L t‖ ≤ err₀ * t ^ (-(1 / 2) : ℝ))
    (hL_cont : ∀ y, ContinuousOn (fun t => L t y) (Ioc 0 1))
    {α : ℝ → 𝓜.V} (hα_cont : ContinuousOn α (Ico 0 1))
    (hα_bound : ∀ s ∈ Ico (0 : ℝ) 1, ‖α s‖ ≤ C_def * (1 - s) ^ (-(1 / 4) : ℝ))
    (hα_def : ∀ s ∈ Ico (0 : ℝ) 1, ‖α s - S (ℓ ^ 2 * s) (α 0)
      - ∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ))‖
      ≤ C_def * R ^ (-(3 / 2) : ℝ) + CR_def * ((A + 1) * ℓ))
    (hε_le_g : ε ≤ ε_g / 4)
    (hR_err_def : C_def * R ^ (-(3 / 2) : ℝ) ≤ ε_g / 4)
    (hℓ_def : CR_def * ((A + 1) * ℓ) ≤ ε_g / 4)
    (hℓ_log : A_log * CZ * C_def * ℓ ≤ ε_g / 4)
    {v₀ : 𝓜.V} (hv₀ : ‖v₀‖ ≤ ε) :
    ∃ g : Ico (0 : ℝ) 1 →ᵇ 𝓜.V, ‖g‖ ≤ ε_g ∧
      (∀ s ∈ Ico (0 : ℝ) 1, IntervalIntegrable (fun σ => L (s - σ) (α σ)) volume 0 s) ∧
      ∀ s ∈ Ico (0 : ℝ) 1, Flat.ev κ g s =
        S (ℓ ^ 2 * s) v₀
          - (α s - S (ℓ ^ 2 * s) (α 0)
            - ∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ)))
          + ∫ σ in (0 : ℝ)..s, L (s - σ) (α σ) := by
  have hLα_conv := Flat.convolution_continuousOn (a := 1 / 2) (by norm_num) (by norm_num)
    hL_norm hL_cont hα_cont
  have hBα_cont : ContinuousOn (fun s => ∫ σ in (0 : ℝ)..s, B (s - σ) (α σ) (α σ)) (Ico 0 1) :=
    scaled_bilinear_convolution_continuousOn hC.le hB_norm hB_cont hα_cont hα_cont
  have hBα_cont' : ContinuousOn (fun s => ∫ σ in (0 : ℝ)..s,
      ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ))) (Ico 0 1) := by
    simpa only [hB_apply] using hBα_cont
  let g_fun : ℝ → 𝓜.V := fun s =>
    S (ℓ ^ 2 * s) v₀
      - (α s - S (ℓ ^ 2 * s) (α 0)
        - ∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ)))
      + ∫ σ in (0 : ℝ)..s, L (s - σ) (α σ)
  have hg_cont : ContinuousOn g_fun (Ico 0 1) := by
    have hS_v₀ : ContinuousOn (fun s => S (ℓ ^ 2 * s) v₀) (Ico 0 1) :=
      (hS.S_cont v₀).comp (continuous_const.mul continuous_id).continuousOn
        (fun s hs => mul_nonneg (sq_nonneg ℓ) hs.1)
    have hS_α₀ : ContinuousOn (fun s => S (ℓ ^ 2 * s) (α 0)) (Ico 0 1) :=
      (hS.S_cont (α 0)).comp (continuous_const.mul continuous_id).continuousOn
        (fun s hs => mul_nonneg (sq_nonneg ℓ) hs.1)
    exact (hS_v₀.sub ((hα_cont.sub hS_α₀).sub hBα_cont')).add hLα_conv.2
  have hLα_bound : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖∫ σ in (0 : ℝ)..s, L (s - σ) (α σ)‖ ≤
        (A_log * CZ * C_def * ℓ) * (1 - s) ^ (κ - 1 / 4) := by
    have hpt : ∀ t ∈ Ico (0 : ℝ) 1, ∀ σ ∈ Ico (0 : ℝ) t,
        ‖L (t - σ) (α σ)‖ ≤
          (CZ * C_def * ℓ) * (t - σ) ^ (-(1 / 2) : ℝ) * (1 - σ) ^ (-(1 / 2) : ℝ) := by
      intro t ht σ hσ
      have hσI : σ ∈ Ico (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans ht.2⟩
      have htσ : 0 < t - σ := sub_pos.mpr hσ.2
      rw [hL_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg ℓ)]
      have h1 := hZ_bound (ℓ ^ 2 * (t - σ)) (mul_pos (sq_pos_of_pos hℓ_pos) htσ) (α σ)
      have h2 := hα_bound σ hσI
      have hW : (1 - σ) ^ (-(1 / 4) : ℝ) ≤ (1 - σ) ^ (-(1 / 2) : ℝ) :=
        Flat.glue_weight_le hσI (by norm_num)
      calc ℓ ^ 2 * ‖D (ℓ ^ 2 * (t - σ)) (Z (α σ))‖
          ≤ ℓ ^ 2 * (CZ * (ℓ ^ 2 * (t - σ)) ^ (-(1 / 2) : ℝ) * ‖α σ‖) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg ℓ)
        _ = (CZ * (ℓ ^ 2 * (ℓ ^ 2 * (t - σ)) ^ (-(1 / 2) : ℝ))) * ‖α σ‖ := by ring
        _ = (CZ * ℓ * (t - σ) ^ (-(1 / 2) : ℝ)) * ‖α σ‖ := by
            rw [scaled_rpow_L hℓ_pos htσ]; ring
        _ ≤ (CZ * ℓ * (t - σ) ^ (-(1 / 2) : ℝ)) * (C_def * (1 - σ) ^ (-(1 / 4) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2
              (mul_nonneg (mul_nonneg hCZ.le hℓ_pos.le) (Real.rpow_nonneg htσ.le _))
        _ ≤ (CZ * ℓ * (t - σ) ^ (-(1 / 2) : ℝ)) * (C_def * (1 - σ) ^ (-(1 / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hC_def.le)
              (mul_nonneg (mul_nonneg hCZ.le hℓ_pos.le) (Real.rpow_nonneg htσ.le _))
        _ = (CZ * C_def * ℓ) * (t - σ) ^ (-(1 / 2) : ℝ) * (1 - σ) ^ (-(1 / 2) : ℝ) := by ring
    intro s hs
    have h := hA_log (fun t σ => L (t - σ) (α σ)) (CZ * C_def * ℓ) (by positivity) hpt s hs
    simpa only [mul_assoc] using h
  have hg_bound : ∀ s ∈ Ico (0 : ℝ) 1, ‖g_fun s‖ ≤ ε_g * (1 - s) ^ (κ - 1 / 4) := by
    intro s hs
    have hW : (1 : ℝ) ≤ (1 - s) ^ (κ - 1 / 4) := Flat.glue_one_le_weight hs (by linarith [hκ1])
    have h1 : ‖S (ℓ ^ 2 * s) v₀‖ ≤ ‖v₀‖ := by
      calc ‖S (ℓ ^ 2 * s) v₀‖ ≤ ‖S (ℓ ^ 2 * s)‖ * ‖v₀‖ := (S _).le_opNorm v₀
        _ ≤ 1 * ‖v₀‖ := mul_le_mul_of_nonneg_right
            (hS.S_norm (ℓ ^ 2 * s) (mul_nonneg (sq_nonneg ℓ) hs.1)) (norm_nonneg v₀)
        _ = ‖v₀‖ := one_mul _
    have h2 := hα_def s hs
    have h3 := hLα_bound s hs
    have htri : ‖g_fun s‖ ≤ ‖S (ℓ ^ 2 * s) v₀‖ +
        ‖α s - S (ℓ ^ 2 * s) (α 0)
          - ∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ))‖ +
        ‖∫ σ in (0 : ℝ)..s, L (s - σ) (α σ)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    have hsum12 : ‖S (ℓ ^ 2 * s) v₀‖ +
        ‖α s - S (ℓ ^ 2 * s) (α 0)
          - ∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ))‖ ≤
        (3 / 4 * ε_g) * (1 - s) ^ (κ - 1 / 4) := by
      have ha' : ‖S (ℓ ^ 2 * s) v₀‖ +
          ‖α s - S (ℓ ^ 2 * s) (α 0)
            - ∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ))‖ ≤
          3 / 4 * ε_g := by
        linarith [h1, hv₀, hε_le_g, h2, hR_err_def, hℓ_def]
      exact ha'.trans (le_mul_of_one_le_right (by linarith [hε_g]) hW)
    have h3' : ‖∫ σ in (0 : ℝ)..s, L (s - σ) (α σ)‖ ≤ (ε_g / 4) * (1 - s) ^ (κ - 1 / 4) :=
      h3.trans (mul_le_mul_of_nonneg_right hℓ_log (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
    calc ‖g_fun s‖
        ≤ (3 / 4 * ε_g) * (1 - s) ^ (κ - 1 / 4) + (ε_g / 4) * (1 - s) ^ (κ - 1 / 4) :=
          htri.trans (add_le_add hsum12 h3')
      _ = ε_g * (1 - s) ^ (κ - 1 / 4) := by ring
  obtain ⟨g, hg_ev⟩ := Flat.glue_exists_traj (κ := κ) hg_cont hg_bound
  have hg_norm : ‖g‖ ≤ ε_g :=
    Flat.glue_norm_le_of_ev hε_g.le fun s hs => by rw [hg_ev s hs]; exact hg_bound s hs
  exact ⟨g, hg_norm, hLα_conv.1, hg_ev⟩

/-- A solution of the abstract equation gives a solution of the scaled integral equation. -/
theorem scaled_recover_solution
    (hS : IsHeat 𝓜 S D) (hQ : IsSource 𝓜 Q)
    {Es : Submodule ℝ (E → E)} {𝒥 : Es →ₗ[ℝ] Flat.Xs univ}
    (h𝒥_eq : ∀ e : Es, ⇑(𝒥 e : Flat.L2G) =ᵐ[volume] Flat.grad (e : E → E))
    {Γ : Type*} [NormedAddCommGroup Γ] [NormedSpace ℝ Γ] {dX : Γ →L[ℝ] Flat.Xs univ}
    (hdX : ∀ γ, ‖dX γ‖ = ‖γ‖) (e : Es ≃ₗ[ℝ] Γ) (h𝒥_symm : ∀ γ, 𝒥 (e.symm γ) = dX γ)
    {P : Flat.Profile} {Cc R : ℝ} {a : ℝ → E → E} (ha : Flat.IsCutoff P Cc R a)
    (hR_pos : 0 < R) (hEs_R : ∀ e ∈ Es, Flat.IsTestField (ball 0 R) e)
    {N : ℕ} {p : Fin N → M} {ℓ ρ A : ℝ} {Φ : Fin N → E → M} {G : Fin N → E → E →L[ℝ] E}
    (hchart : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j))
    (hℓ_pos : 0 < ℓ) (hRρ : R ≤ ρ)
    {κ C err₀ η : ℝ} (hC : 0 < C)
    {τ : Fin N → Flat.L32 →L[ℝ] 𝓜.V}
    (hτ_is : ∀ j, IsTau 𝓜 ℓ (Φ j) (G j) R (τ j))
    {KY : Fin N → ℝ → Flat.L32 →L[ℝ] 𝓜.V}
    (hKY_apply : ∀ j t f, KY j t f = ℓ ^ 2 • D (ℓ ^ 2 * t) (τ j f))
    (hKY_norm : ∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, ‖KY j t‖ ≤ C * t ^ (-(3 / 4) : ℝ))
    (hKY_cont : ∀ j f, ContinuousOn (fun t => KY j t f) (Ioc 0 1))
    {ΘY : Fin N → ℝ → 𝓜.V →L[ℝ] Flat.L32}
    (hΘY_is : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, IsTheta 𝓜 ℓ (Φ j) (G j) (a s) (ΘY j s))
    (hΘY_cont_op : ∀ j, ContinuousOn (fun s => ΘY j s) (Ico 0 1))
    {datY : Fin N → Γ →L[ℝ] 𝓜.V}
    (hdatY_apply : ∀ j γ,
      datY j γ = 𝓜.ofField (push ℓ ρ (Φ j) (G j) ((e.symm γ : Es) : E → E)))
    {B : ℝ → 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V} {L : ℝ → 𝓜.V →L[ℝ] 𝓜.V}
    (hB_apply : ∀ t y y', B t y y' = ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * t) (Q y y'))
    (hB_norm : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y y', ‖B t y y'‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖)
    (hB_cont : ∀ y y', ContinuousOn (fun t => B t y y') (Ioc 0 1))
    (hL_apply : ∀ t y, L t y = ℓ ^ 2 • D (ℓ ^ 2 * t) (Z y))
    (hL_norm : ∀ t ∈ Ioc (0 : ℝ) 1, ‖L t‖ ≤ err₀ * t ^ (-(1 / 2) : ℝ))
    (hL_cont : ∀ y, ContinuousOn (fun t => L t y) (Ioc 0 1))
    {α : ℝ → 𝓜.V} (hα_eq : ∀ s, α s = ∑ j, 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a s)))
    (hα_cont : ContinuousOn α (Ico 0 1))
    (hI_Lα_all : ∀ s ∈ Ico (0 : ℝ) 1, IntervalIntegrable (fun σ => L (s - σ) (α σ)) volume 0 s)
    {v₀ : 𝓜.V} {g : Ico (0 : ℝ) 1 →ᵇ 𝓜.V}
    (hg_ev : ∀ s ∈ Ico (0 : ℝ) 1, Flat.ev κ g s =
      S (ℓ ^ 2 * s) v₀
        - (α s - S (ℓ ^ 2 * s) (α 0)
          - ∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ)))
        + ∫ σ in (0 : ℝ)..s, L (s - σ) (α σ))
    {γ_Γ : Fin N → Γ} {z_path : Ico (0 : ℝ) 1 →ᵇ 𝓜.V}
    (hz_norm : ‖z_path‖ ≤ η) (hγ_norm : ∀ j, ‖γ_Γ j‖ ≤ η)
    (hz_eq : ∀ s ∈ Ico (0 : ℝ) 1, Flat.ev κ z_path s = Flat.ev κ g s
      + ∑ j, S (ℓ ^ 2 * s) (datY j (γ_Γ j))
      + ∑ j, (∫ σ in (0 : ℝ)..s, KY j (s - σ) (ΘY j σ (Flat.ev κ z_path σ)))
      + (∫ σ in (0 : ℝ)..s, B (s - σ) (Flat.ev κ z_path σ) (Flat.ev κ z_path σ))
      + ∫ σ in (0 : ℝ)..s, L (s - σ) (Flat.ev κ z_path σ)) :
    ∃ (γ : Fin N → E → E) (z : ℝ → 𝓜.V), (∀ j, γ j ∈ Es) ∧
      (∀ j, (Flat.gradNorm (γ j)).toReal ≤ η) ∧ ContinuousOn z (Ico 0 1) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, ‖z s‖ ≤ η * (1 - s) ^ (κ - 1 / 4)) ∧
      ∀ v : ℝ → 𝓜.V, (∀ s, v s = ∑ j, 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a s)) + z s) →
        v 0 = v₀ + ∑ j, 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a 0 + γ j)) ∧
        ∀ s ∈ Ico (0 : ℝ) 1, v s = S (ℓ ^ 2 * s) (v 0)
          + ∫ σ in (0 : ℝ)..s, (ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (v σ) (v σ))
            + ℓ ^ 2 • D (ℓ ^ 2 * (s - σ)) (Z (v σ))) := by
  have hRρ_ball : ball (0 : E) R ⊆ ball 0 ρ := Metric.ball_subset_ball hRρ
  let γ : Fin N → E → E := fun j => ((e.symm (γ_Γ j) : Es) : E → E)
  let z : ℝ → 𝓜.V := Flat.ev κ z_path
  have hz_cont : ContinuousOn z (Ico 0 1) := Flat.glue_ev_continuousOn κ z_path
  refine ⟨γ, z, fun j => (e.symm (γ_Γ j)).2, ?_, hz_cont, ?_, ?_⟩
  · intro j
    have hgn := scaled_gradNorm_eq_norm (h𝒥_eq (e.symm (γ_Γ j)))
    change (Flat.gradNorm ((e.symm (γ_Γ j) : Es) : E → E)).toReal ≤ η
    rw [hgn]
    have hnorm_symm : ‖(𝒥 (e.symm (γ_Γ j)) : Flat.L2G)‖ = ‖γ_Γ j‖ := by
      change ‖𝒥 (e.symm (γ_Γ j))‖ = ‖γ_Γ j‖
      rw [h𝒥_symm (γ_Γ j), hdX]
    rw [hnorm_symm]
    exact hγ_norm j
  · intro s hs
    exact (Flat.glue_ev_norm_le κ z_path hs).trans
      (mul_le_mul_of_nonneg_right hz_norm (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
  · intro v hv
    have hv_eq : ∀ s, v s = α s + z s := fun s => by rw [hα_eq s]; exact hv s
    have h1 : ∀ y : 𝓜.V, (1 : 𝓜.V →L[ℝ] 𝓜.V) y = y := fun y => by simp
    have hg0 : Flat.ev κ g 0 = v₀ := by
      rw [hg_ev 0 ⟨le_rfl, zero_lt_one⟩]
      simp only [mul_zero, hS.S_zero, h1,
        intervalIntegral.integral_same, sub_self, sub_zero, add_zero]
    have hz0 : z 0 = v₀ + ∑ j, datY j (γ_Γ j) := by
      have h0 := hz_eq 0 ⟨le_rfl, zero_lt_one⟩
      simpa only [z, hg0, mul_zero, hS.S_zero, h1,
        intervalIntegral.integral_same, Finset.sum_const_zero, add_zero] using h0
    have hv0 : v 0 = v₀ + ∑ j, 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a 0 + γ j)) := by
      rw [hv_eq 0, hz0]
      have hsum : α 0 + ∑ j, datY j (γ_Γ j) =
          ∑ j, 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a 0 + γ j)) := by
        rw [hα_eq 0, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hdatY_apply j (γ_Γ j)]
        exact (scaled_ofField_push_add 𝓜 (hchart j)
          (scaled_testField_mono hRρ_ball (ha.test 0 zero_lt_one))
          (scaled_testField_mono hRρ_ball (hEs_R (γ j) (e.symm (γ_Γ j)).2))).symm
      rw [← hsum]
      abel
    refine ⟨hv0, ?_⟩
    intro s hs
    have hSv0 : S (ℓ ^ 2 * s) (v 0) =
        S (ℓ ^ 2 * s) (α 0) + S (ℓ ^ 2 * s) v₀ + ∑ j, S (ℓ ^ 2 * s) (datY j (γ_Γ j)) := by
      rw [hv_eq 0, hz0, map_add, map_add, map_sum]
      abel
    have hI_Bα : IntervalIntegrable (fun σ => B (s - σ) (α σ) (α σ)) volume 0 s :=
      scaled_bilinear_intervalIntegrable hC.le hB_norm hB_cont hα_cont hα_cont hs
    have hI_Bz : IntervalIntegrable (fun σ => B (s - σ) (z σ) (z σ)) volume 0 s :=
      scaled_bilinear_intervalIntegrable hC.le hB_norm hB_cont hz_cont hz_cont hs
    have hI_KY : ∀ j : Fin N,
        IntervalIntegrable (fun σ => KY j (s - σ) (ΘY j σ (z σ))) volume 0 s := fun j =>
      Flat.evolution_intervalIntegrable (a := 3 / 4) (C := C) (by norm_num)
        (hKY_norm j) (hKY_cont j) hs.1 hs.2.le
        (((hΘY_cont_op j).clm_apply hz_cont).mono
          (fun σ hσ => ⟨hσ.1, lt_of_le_of_lt hσ.2 hs.2⟩))
    have hI_Lα : IntervalIntegrable (fun σ => L (s - σ) (α σ)) volume 0 s := hI_Lα_all s hs
    have hI_Lz : IntervalIntegrable (fun σ => L (s - σ) (z σ)) volume 0 s :=
      Flat.evolution_intervalIntegrable (a := 1 / 2) (C := err₀) (by norm_num)
        hL_norm hL_cont hs.1 hs.2.le
        (hz_cont.mono (fun σ hσ => ⟨hσ.1, lt_of_le_of_lt hσ.2 hs.2⟩))
    have hintegrand : ∀ σ ∈ uIcc (0 : ℝ) s,
        ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (v σ) (v σ))
          + ℓ ^ 2 • D (ℓ ^ 2 * (s - σ)) (Z (v σ)) =
        (B (s - σ) (α σ) (α σ) + ∑ j, KY j (s - σ) (ΘY j σ (z σ)) + B (s - σ) (z σ) (z σ))
          + (L (s - σ) (α σ) + L (s - σ) (z σ)) := by
      intro σ hσ
      rw [uIcc_of_le hs.1] at hσ
      have hσI : σ ∈ Ico (0 : ℝ) 1 := ⟨hσ.1, lt_of_le_of_lt hσ.2 hs.2⟩
      have hQ_exp : Q (v σ) (v σ) =
          Q (α σ) (α σ) + (Q (α σ) (z σ) + Q (z σ) (α σ)) + Q (z σ) (z σ) := by
        have hQ_add : Q (α σ + z σ) (α σ + z σ) =
            Q (α σ) (α σ + z σ) + Q (z σ) (α σ + z σ) := by
          simpa only [ContinuousLinearMap.flip_apply] using
            map_add (Q.flip (α σ + z σ)) (α σ) (z σ)
        rw [hv_eq σ, hQ_add, map_add, map_add]
        abel
      have hQ_cross : Q (α σ) (z σ) + Q (z σ) (α σ) =
          ∑ j, ℓ ^ (1 / 2 : ℝ) • τ j (ΘY j σ (z σ)) := by
        rw [hα_eq σ]
        have hQ1 : Q (∑ j, 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a σ))) (z σ) =
            ∑ j, Q (𝓜.ofField (push ℓ ρ (Φ j) (G j) (a σ))) (z σ) := by
          simpa only [ContinuousLinearMap.flip_apply] using
            map_sum (Q.flip (z σ)) (fun j => 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a σ))) Finset.univ
        rw [hQ1, map_sum (Q (z σ)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact tau_theta 𝓜 hQ (hchart j) hR_pos hRρ (ha.test σ hσI.2)
          (hτ_is j) (hΘY_is j σ hσI) (z σ)
      have hQ_term : ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (v σ) (v σ)) =
          B (s - σ) (α σ) (α σ) + ∑ j, KY j (s - σ) (ΘY j σ (z σ)) + B (s - σ) (z σ) (z σ) := by
        rw [hQ_exp, hQ_cross, map_add, map_add, smul_add, smul_add, map_sum, Finset.smul_sum]
        have hsum_eq : (∑ j, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ))
              (ℓ ^ (1 / 2 : ℝ) • τ j (ΘY j σ (z σ)))) =
            ∑ j, KY j (s - σ) (ΘY j σ (z σ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_smul, scaled_rpow_tau hℓ_pos, hKY_apply]
        rw [hsum_eq, hB_apply, hB_apply]
      have hZ_term : ℓ ^ 2 • D (ℓ ^ 2 * (s - σ)) (Z (v σ)) =
          L (s - σ) (α σ) + L (s - σ) (z σ) := by
        rw [hv_eq σ, map_add, map_add, smul_add, hL_apply, hL_apply]
      rw [hQ_term, hZ_term]
    have hInt_eq :
        ∫ σ in (0 : ℝ)..s, (ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (v σ) (v σ))
            + ℓ ^ 2 • D (ℓ ^ 2 * (s - σ)) (Z (v σ))) =
        (∫ σ in (0 : ℝ)..s, B (s - σ) (α σ) (α σ))
          + (∑ j, ∫ σ in (0 : ℝ)..s, KY j (s - σ) (ΘY j σ (z σ)))
          + (∫ σ in (0 : ℝ)..s, B (s - σ) (z σ) (z σ))
          + (∫ σ in (0 : ℝ)..s, L (s - σ) (α σ))
          + ∫ σ in (0 : ℝ)..s, L (s - σ) (z σ) := by
      rw [intervalIntegral.integral_congr hintegrand]
      have hI_sumKY_both :
          IntervalIntegrable (fun σ => ∑ j, KY j (s - σ) (ΘY j σ (z σ))) volume 0 s ∧
            (∫ σ in (0 : ℝ)..s, ∑ j, KY j (s - σ) (ΘY j σ (z σ))) =
              ∑ j, ∫ σ in (0 : ℝ)..s, KY j (s - σ) (ΘY j σ (z σ)) := by
        suffices ∀ S : Finset (Fin N),
            IntervalIntegrable (fun σ => ∑ j ∈ S, KY j (s - σ) (ΘY j σ (z σ))) volume 0 s ∧
              (∫ σ in (0 : ℝ)..s, ∑ j ∈ S, KY j (s - σ) (ΘY j σ (z σ))) =
                ∑ j ∈ S, ∫ σ in (0 : ℝ)..s, KY j (s - σ) (ΘY j σ (z σ)) from
          this Finset.univ
        intro S
        classical
        refine Finset.induction_on S ?_ ?_
        · exact ⟨by simp, by simp⟩
        · intro j S hj ⟨hS_int, hS_eq⟩
          have heq : (fun σ => ∑ k ∈ insert j S, KY k (s - σ) (ΘY k σ (z σ))) =
              fun σ => KY j (s - σ) (ΘY j σ (z σ)) + ∑ k ∈ S, KY k (s - σ) (ΘY k σ (z σ)) := by
            funext σ
            exact Finset.sum_insert hj
          rw [heq, Finset.sum_insert hj]
          exact ⟨(hI_KY j).add hS_int, by
            rw [intervalIntegral.integral_add (hI_KY j) hS_int, hS_eq]⟩
      have hI_sumKY := hI_sumKY_both.1
      rw [intervalIntegral.integral_add ((hI_Bα.add hI_sumKY).add hI_Bz) (hI_Lα.add hI_Lz),
        intervalIntegral.integral_add (hI_Bα.add hI_sumKY) hI_Bz,
        intervalIntegral.integral_add hI_Bα hI_sumKY,
        intervalIntegral.integral_add hI_Lα hI_Lz,
        hI_sumKY_both.2]
      abel
    have hzs := hz_eq s hs
    rw [hg_ev s hs] at hzs
    rw [hv_eq s, hSv0, hInt_eq]
    have hzs' : z s =
        S (ℓ ^ 2 * s) v₀
          - (α s - S (ℓ ^ 2 * s) (α 0)
            - ∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ)))
          + (∫ σ in (0 : ℝ)..s, L (s - σ) (α σ))
          + (∑ j, S (ℓ ^ 2 * s) (datY j (γ_Γ j)))
          + (∑ j, ∫ σ in (0 : ℝ)..s, KY j (s - σ) (ΘY j σ (z σ)))
          + (∫ σ in (0 : ℝ)..s, B (s - σ) (z σ) (z σ))
          + ∫ σ in (0 : ℝ)..s, L (s - σ) (z σ) := hzs
    rw [hzs']
    simp only [hB_apply]
    abel

end ClosedNS
