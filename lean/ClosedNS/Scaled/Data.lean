-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.DataPulse
public import ClosedNS.AbstractGlue
public import ClosedNS.Scaled.Flat
public import ClosedNS.Scaled.Chart
public import ClosedNS.Scaled.Bilinear

/-!
# The data on the manifold for the gluing argument

Uniqueness of the source maps, and the families of operators at the centers.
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
/-- The source map is determined by its values on smooth fields. -/
theorem scaled_isSource_eq {Q₁ Q₂ : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V}
    (h₁ : IsSource 𝓜 Q₁) (h₂ : IsSource 𝓜 Q₂) : Q₁ = Q₂ := by
  have hinner : ∀ u w : Sol M, Q₁ (𝓜.toV u) (𝓜.toV w) = Q₂ (𝓜.toV u) (𝓜.toV w) := by
    intro u w
    apply ext_inner_right ℝ
    intro x
    have heq : (fun y => ⟪Q₁ (𝓜.toV u) (𝓜.toV w), y⟫_ℝ) =
        (fun y => ⟪Q₂ (𝓜.toV u) (𝓜.toV w), y⟫_ℝ) := by
      refine 𝓜.dense_toV.equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id) ?_
      funext φ
      exact (h₁ u w φ).trans (h₂ u w φ).symm
    exact congrFun heq x
  have h2 : ∀ u : Sol M, Q₁ (𝓜.toV u) = Q₂ (𝓜.toV u) := by
    intro u
    refine ContinuousLinearMap.ext fun y => ?_
    have heq : (fun z => Q₁ (𝓜.toV u) z) = (fun z => Q₂ (𝓜.toV u) z) := by
      refine 𝓜.dense_toV.equalizer (Q₁ (𝓜.toV u)).continuous (Q₂ (𝓜.toV u)).continuous ?_
      funext w
      exact hinner u w
    exact congrFun heq y
  refine ContinuousLinearMap.ext fun x => ?_
  have heq : (fun z => Q₁ z) = (fun z => Q₂ z) := by
    refine 𝓜.dense_toV.equalizer Q₁.continuous Q₂.continuous ?_
    funext u
    exact h2 u
  exact congrFun heq x

omit [CompactSpace M] [T2Space M] in
/-- The map of the term of order zero is determined by its values on smooth fields. -/
theorem scaled_isZeroOrder_eq {Z₁ Z₂ : 𝓜.V →L[ℝ] 𝓜.V}
    (h₁ : IsZeroOrder 𝓜 c Z₁) (h₂ : IsZeroOrder 𝓜 c Z₂) : Z₁ = Z₂ := by
  have h1 : ∀ u : Sol M, Z₁ (𝓜.toV u) = Z₂ (𝓜.toV u) := by
    intro u
    apply ext_inner_right ℝ
    intro x
    have heq : (fun y => ⟪Z₁ (𝓜.toV u), y⟫_ℝ) = (fun y => ⟪Z₂ (𝓜.toV u), y⟫_ℝ) := by
      refine 𝓜.dense_toV.equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id) ?_
      funext φ
      exact (h₁ u φ).trans (h₂ u φ).symm
    exact congrFun heq x
  refine ContinuousLinearMap.ext fun x => ?_
  have heq : (fun z => Z₁ z) = (fun z => Z₂ z) := by
    refine 𝓜.dense_toV.equalizer Z₁.continuous Z₂.continuous ?_
    funext u
    exact h1 u
  exact congrFun heq x

omit [CompactSpace M] [T2Space M] in
/-- The linearized source is determined by its values on smooth fields. -/
theorem scaled_isTheta_eq {ℓ : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E} {a : E → E}
    {Θ₁ Θ₂ : 𝓜.V →L[ℝ] Flat.L32} (h₁ : IsTheta 𝓜 ℓ Φ G a Θ₁) (h₂ : IsTheta 𝓜 ℓ Φ G a Θ₂) :
    Θ₁ = Θ₂ := by
  have h1 : ∀ u : Sol M, Θ₁ (𝓜.toV u) = Θ₂ (𝓜.toV u) := fun u =>
    Lp.ext ((h₁ u).trans (h₂ u).symm)
  refine ContinuousLinearMap.ext fun x => ?_
  have heq : (fun z => Θ₁ z) = (fun z => Θ₂ z) := by
    refine 𝓜.dense_toV.equalizer Θ₁.continuous Θ₂.continuous ?_
    funext u
    exact h1 u
  exact congrFun heq x

omit [CompactSpace M] [T2Space M] in
/-- The source linearized about the cutoff, at every center and every time. -/
theorem scaled_exists_theta_family
    {P : Flat.Profile} {Cc R : ℝ} {a : ℝ → E → E} (ha : Flat.IsCutoff P Cc R a)
    {N : ℕ} {p : Fin N → M} {ℓ ρ A : ℝ} {Φ : Fin N → E → M} {G : Fin N → E → E →L[ℝ] E}
    (hchart : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j))
    (hℓ1 : ℓ ≤ 1) (hR_pos : 0 < R) (hRρ : R ≤ ρ) (hAℓR : A * ℓ * R ≤ 1)
    {CΘ Kα C : ℝ} (hCΘ : 0 < CΘ) (hCΘC : CΘ * Kα ≤ C)
    (hΘ_ex : ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (R : ℝ),
      IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → 0 < R → R ≤ ρ → A * ℓ * R ≤ 1 →
      ∀ a' : E → E, Flat.IsTestField (ball 0 R) a' →
      ∃ Θ : 𝓜.V →L[ℝ] Flat.L32, IsTheta 𝓜 ℓ Φ G a' Θ ∧ ‖Θ‖ ≤ CΘ * (Flat.gradNorm a').toReal ∧
        (∀ v, Flat.VanishesOff (ball 0 R) (Θ v)) ∧
        ∀ s : Set M, Disjoint s (Φ '' ball 0 R) → ∀ v ∈ 𝓜.suppIn s, Θ v = 0)
    {αf : ℝ → Flat.Xs univ} (hαf_cont : ContinuousOn αf (Ico 0 1))
    (hαf0 : ∀ s ∈ Ico (0 : ℝ) 1, ⇑(αf s : Flat.L2G) =ᵐ[volume] Flat.grad (a s))
    (hαf_bound : ∀ s ∈ Ico (0 : ℝ) 1, ‖αf s‖ ≤ Kα * (1 - s) ^ (-(1 / 4) : ℝ)) :
    ∃ ΘY : Fin N → ℝ → 𝓜.V →L[ℝ] Flat.L32,
      (∀ j, ∀ s ∈ Ico (0 : ℝ) 1, IsTheta 𝓜 ℓ (Φ j) (G j) (a s) (ΘY j s)) ∧
      (∀ j s v, Flat.VanishesOff (ball 0 R) (ΘY j s v)) ∧
      (∀ j, ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' : Set M, Disjoint s' (Φ j '' ball 0 R) →
        ∀ v ∈ 𝓜.suppIn s', ΘY j s v = 0) ∧
      (∀ j, ContinuousOn (fun s => ΘY j s) (Ico 0 1)) ∧
      (∀ j, ∀ s ∈ Ico (0 : ℝ) 1, ‖ΘY j s‖ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ)) := by
  have hΘ_all : ∀ (j : Fin N) (s : ℝ), s ∈ Ico (0 : ℝ) 1 →
      ∃ Θ : 𝓜.V →L[ℝ] Flat.L32, IsTheta 𝓜 ℓ (Φ j) (G j) (a s) Θ ∧
        ‖Θ‖ ≤ CΘ * (Flat.gradNorm (a s)).toReal ∧
        (∀ v, Flat.VanishesOff (ball 0 R) (Θ v)) ∧
        ∀ s' : Set M, Disjoint s' (Φ j '' ball 0 R) → ∀ v ∈ 𝓜.suppIn s', Θ v = 0 :=
    fun j s hs => hΘ_ex (p j) ℓ ρ A (Φ j) (G j) R (hchart j) hℓ1 hR_pos hRρ hAℓR
      (a s) (ha.test s hs.2)
  let ΘY : Fin N → ℝ → 𝓜.V →L[ℝ] Flat.L32 := fun j s =>
    if hs : s ∈ Ico (0 : ℝ) 1 then (hΘ_all j s hs).choose else 0
  have hΘY_is : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, IsTheta 𝓜 ℓ (Φ j) (G j) (a s) (ΘY j s) := by
    intro j s hs; simp only [ΘY, dite_eq_left hs]; exact (hΘ_all j s hs).choose_spec.1
  have hΘY_norm_raw : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, ‖ΘY j s‖ ≤ CΘ * (Flat.gradNorm (a s)).toReal := by
    intro j s hs; simp only [ΘY, dite_eq_left hs]; exact (hΘ_all j s hs).choose_spec.2.1
  have hΘY_van : ∀ j s v, Flat.VanishesOff (ball 0 R) (ΘY j s v) := by
    intro j s v
    by_cases hs : s ∈ Ico (0 : ℝ) 1
    · simp only [ΘY, dite_eq_left hs]; exact (hΘ_all j s hs).choose_spec.2.2.1 v
    · simp only [ΘY, dite_eq_right hs]
      change Flat.VanishesOff (ball 0 R) (0 : Flat.L32)
      filter_upwards [Lp.coeFn_zero E (3 / 2) (volume : Measure E)] with x hx _
      exact hx
  have hΘY_zero : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' : Set M, Disjoint s' (Φ j '' ball 0 R) →
      ∀ v ∈ 𝓜.suppIn s', ΘY j s v = 0 := by
    intro j s hs; simp only [ΘY, dite_eq_left hs]; exact (hΘ_all j s hs).choose_spec.2.2.2
  have hΘY_lip : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1,
      ‖ΘY j s - ΘY j s'‖ ≤ CΘ * ‖αf s - αf s'‖ := by
    intro j s hs s' hs'
    have hsub_test : Flat.IsTestField (ball 0 R) (a s - a s') :=
      defect_test_sub (ha.test s hs.2) (ha.test s' hs'.2)
    obtain ⟨Θd, hΘd_is, hΘd_norm, _, _⟩ :=
      hΘ_ex (p j) ℓ ρ A (Φ j) (G j) R (hchart j) hℓ1 hR_pos hRρ hAℓR (a s - a s') hsub_test
    have hdiff_is := scaled_isTheta_sub 𝓜 (hchart j) hRρ (ha.test s hs.2)
      (ha.test s' hs'.2) (hΘY_is j s hs) (hΘY_is j s' hs')
    have heq : ΘY j s - ΘY j s' = Θd := scaled_isTheta_eq 𝓜 hdiff_is hΘd_is
    rw [heq]
    have hga := scaled_grad_sub_ae (ha.test s hs.2).smooth (ha.test s' hs'.2).smooth
      (hαf0 s hs) (hαf0 s' hs')
    have hgn := scaled_gradNorm_eq_norm hga
    rw [hgn] at hΘd_norm
    exact hΘd_norm
  have hΘY_cont_op : ∀ j, ContinuousOn (fun s => ΘY j s) (Ico 0 1) := by
    intro j s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε' hε'
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hαf_cont s hs) (ε' / CΘ)
      (div_pos hε' hCΘ)
    refine ⟨δ, hδ, fun s' hs' hdist => ?_⟩
    rw [dist_eq_norm]
    calc ‖ΘY j s' - ΘY j s‖ ≤ CΘ * ‖αf s' - αf s‖ := hΘY_lip j s' hs' s hs
      _ = CΘ * dist (αf s') (αf s) := by rw [dist_eq_norm]
      _ < CΘ * (ε' / CΘ) := mul_lt_mul_of_pos_left (hδ' hs' hdist) hCΘ
      _ = ε' := mul_div_cancel₀ ε' hCΘ.ne'
  refine ⟨ΘY, hΘY_is, hΘY_van, hΘY_zero, hΘY_cont_op, fun j s hs => ?_⟩
  have hgn : (Flat.gradNorm (a s)).toReal = ‖αf s‖ := scaled_gradNorm_eq_norm (hαf0 s hs)
  calc ‖ΘY j s‖ ≤ CΘ * (Flat.gradNorm (a s)).toReal := hΘY_norm_raw j s hs
    _ = CΘ * ‖αf s‖ := by rw [hgn]
    _ ≤ CΘ * (Kα * (1 - s) ^ (-(1 / 4) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hαf_bound s hs) hCΘ.le
    _ = (CΘ * Kα) * (1 - s) ^ (-(1 / 4) : ℝ) := by ring
    _ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ) :=
        mul_le_mul_of_nonneg_right hCΘC (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)

omit [CompactSpace M] [T2Space M] in
/-- The localized responses to sources at every center. -/
theorem scaled_exists_VZ_props
    {Qf : Flat.L2G →L[ℝ] Flat.L2G →L[ℝ] Flat.L32}
    {K' : ℝ → Flat.L32 →L[ℝ] Flat.Xs univ}
    {P : Flat.Profile} {Cc R : ℝ} {a : ℝ → E → E} (ha : Flat.IsCutoff P Cc R a)
    (hR_pos : 0 < R)
    {αf : ℝ → Flat.Xs univ}
    (hαf0 : ∀ s ∈ Ico (0 : ℝ) 1, ⇑(αf s : Flat.L2G) =ᵐ[volume] Flat.grad (a s))
    {Kα : ℝ} (hαf_bound : ∀ s ∈ Ico (0 : ℝ) 1, ‖αf s‖ ≤ Kα * (1 - s) ^ (-(1 / 4) : ℝ))
    {N : ℕ} {p : Fin N → M} {ℓ ρ A : ℝ} {Φ : Fin N → E → M} {G : Fin N → E → E →L[ℝ] E}
    (hchart : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j))
    (hA : 0 < A) (hℓ_pos : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (h4Rρ : 4 * R ≤ ρ) (hAℓR : A * ℓ * R ≤ 1)
    (hdisj : Pairwise fun i j => Disjoint (Φ i '' ball 0 (4 * R)) (Φ j '' ball 0 (4 * R)))
    {τ : Fin N → Flat.L32 →L[ℝ] 𝓜.V}
    (hτ_is : ∀ j, IsTau 𝓜 ℓ (Φ j) (G j) R (τ j))
    {ΘX : ℝ → Flat.Xs univ →L[ℝ] Flat.L32}
    (hΘX_eq : ∀ s ∈ Ico (0 : ℝ) 1, ∀ x : Flat.Xs univ,
      ΘX s x = (2 : ℝ) • Qf (αf s : Flat.L2G) (x : Flat.L2G))
    {ΘY : Fin N → ℝ → 𝓜.V →L[ℝ] Flat.L32}
    (hΘY_is : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, IsTheta 𝓜 ℓ (Φ j) (G j) (a s) (ΘY j s))
    (hΘY_zero : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' : Set M, Disjoint s' (Φ j '' ball 0 R) →
      ∀ v ∈ 𝓜.suppIn s', ΘY j s v = 0)
    {C_VZ CR_VZ err₀ : ℝ} (hC_VZ : 0 < C_VZ) (hCR_VZ : 0 < CR_VZ)
    (hR_err_VZ : C_VZ * R ^ (-(1 / 2) : ℝ) ≤ err₀ / 2)
    (hℓ_VZ : CR_VZ * ((A + 1) * ℓ) ≤ err₀ / 2)
    (hℓ_VZ_ag : CR_VZ * Kα * ((A + 1) * ℓ) ≤ err₀)
    (hVZ_R : ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (τ : Flat.L32 →L[ℝ] 𝓜.V),
      IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → 4 * R ≤ ρ → A * ℓ * R ≤ 1 → IsTau 𝓜 ℓ Φ G R τ →
      ∃ VZ : ℝ → Flat.L32 →L[ℝ] 𝓜.V, (∀ f, ContinuousOn (fun t => VZ t f) (Ioc 0 1)) ∧
        ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : Flat.L32, Flat.VanishesOff (ball 0 R) f →
          VZ t f ∈ 𝓜.suppIn (Φ '' ball 0 (4 * R)) ∧
          ‖VZ t f - ℓ ^ 2 • D (ℓ ^ 2 * t) (τ f)‖ ≤ (C_VZ * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)
            + CR_VZ * ((A + 1) * ℓ) * t ^ (-(3 / 4) : ℝ)) * ‖f‖ ∧
          ∀ (a' : E → E) (Θ : 𝓜.V →L[ℝ] Flat.L32) (g : Flat.Xs univ),
            Flat.IsTestField (ball 0 R) a' → IsTheta 𝓜 ℓ Φ G a' Θ →
            ⇑(g : Flat.L2G) =ᵐ[volume] Flat.grad a' →
            ‖Θ (VZ t f) - (2 : ℝ) • Qf g (K' t f : Flat.Xs univ)‖
              ≤ CR_VZ * ((A + 1) * ℓ) * ‖g‖ * t ^ (-(3 / 4) : ℝ) * ‖f‖) :
    ∃ VZ : Fin N → ℝ → Flat.L32 →L[ℝ] 𝓜.V,
      (∀ j f, ContinuousOn (fun t => VZ j t f) (Ioc 0 1)) ∧
      (∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z : Flat.L32, Flat.VanishesOff (ball 0 R) z →
        ‖VZ j t z - (ℓ ^ 2 • (D (ℓ ^ 2 * t)).comp (τ j)) z‖ ≤ err₀ * t ^ (-(3 / 4) : ℝ) * ‖z‖) ∧
      (∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, ∀ z : Flat.L32,
        Flat.VanishesOff (ball 0 R) z →
        ‖ΘY j s (VZ j t z) - ΘX s (K' t z)‖
          ≤ err₀ * (1 - s) ^ (-(1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) * ‖z‖) ∧
      (∀ i j, i ≠ j → ∀ t ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, ∀ z : Flat.L32,
        Flat.VanishesOff (ball 0 R) z → ΘY i s (VZ j t z) = 0) := by
  have hVZ_all := fun j =>
    hVZ_R (p j) ℓ ρ A (Φ j) (G j) (τ j) (hchart j) hℓ1 h4Rρ hAℓR (hτ_is j)
  let VZ : Fin N → ℝ → Flat.L32 →L[ℝ] 𝓜.V := fun j => (hVZ_all j).choose
  have hVZ_cont : ∀ j f, ContinuousOn (fun t => VZ j t f) (Ioc 0 1) :=
    fun j => (hVZ_all j).choose_spec.1
  have hVZ_prop := fun j => (hVZ_all j).choose_spec.2
  refine ⟨VZ, hVZ_cont, ?_, ?_, ?_⟩
  · intro j t ht z hz
    have hv := (hVZ_prop j t ht z hz).2.1
    have htpow : t ^ (-(1 / 2) : ℝ) ≤ t ^ (-(3 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num)
    calc ‖VZ j t z - (ℓ ^ 2 • (D (ℓ ^ 2 * t)).comp (τ j)) z‖
        ≤ (C_VZ * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)
            + CR_VZ * ((A + 1) * ℓ) * t ^ (-(3 / 4) : ℝ)) * ‖z‖ := hv
      _ ≤ (C_VZ * R ^ (-(1 / 2) : ℝ) * t ^ (-(3 / 4) : ℝ)
            + CR_VZ * ((A + 1) * ℓ) * t ^ (-(3 / 4) : ℝ)) * ‖z‖ := by
          have hRp : 0 ≤ R ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hR_pos.le _
          gcongr
      _ = (C_VZ * R ^ (-(1 / 2) : ℝ) + CR_VZ * ((A + 1) * ℓ)) *
            t ^ (-(3 / 4) : ℝ) * ‖z‖ := by ring
      _ ≤ err₀ * t ^ (-(3 / 4) : ℝ) * ‖z‖ := by
          have hsum : C_VZ * R ^ (-(1 / 2) : ℝ) + CR_VZ * ((A + 1) * ℓ) ≤ err₀ := by
            linarith [hR_err_VZ, hℓ_VZ]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg ht.1.le _)) (norm_nonneg z)
  · intro j t ht s hs z hz
    have hv := (hVZ_prop j t ht z hz).2.2
      (a s) (ΘY j s) (αf s) (ha.test s hs.2) (hΘY_is j s hs) (hαf0 s hs)
    rw [hΘX_eq s hs (K' t z)]
    calc ‖ΘY j s (VZ j t z) - (2 : ℝ) • Qf (αf s : Flat.L2G) (K' t z : Flat.Xs univ)‖
        ≤ CR_VZ * ((A + 1) * ℓ) * ‖αf s‖ * t ^ (-(3 / 4) : ℝ) * ‖z‖ := hv
      _ ≤ CR_VZ * ((A + 1) * ℓ) * (Kα * (1 - s) ^ (-(1 / 4) : ℝ)) *
            t ^ (-(3 / 4) : ℝ) * ‖z‖ := by
          have h1 := hαf_bound s hs
          have h2 : 0 ≤ t ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg ht.1.le _
          gcongr
      _ = (CR_VZ * Kα * ((A + 1) * ℓ)) * (1 - s) ^ (-(1 / 4) : ℝ) *
            t ^ (-(3 / 4) : ℝ) * ‖z‖ := by ring
      _ ≤ err₀ * (1 - s) ^ (-(1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) * ‖z‖ := by
          have h1 : 0 ≤ (1 - s) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (sub_pos.mpr hs.2).le _
          have h2 : 0 ≤ t ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg ht.1.le _
          gcongr
  · intro i j hij t ht s hs z hz
    have hsupp := (hVZ_prop j t ht z hz).1
    have hdisj' : Disjoint (Φ j '' ball 0 (4 * R)) (Φ i '' ball 0 R) :=
      (hdisj hij.symm).mono_right (image_mono (Metric.ball_subset_ball (by linarith [hR_pos])))
    exact hΘY_zero i s hs _ hdisj' _ hsupp

omit [CompactSpace M] in
/-- The corrections as data on the manifold, and the localized responses to them. -/
theorem scaled_exists_datY_VE
    (hS : IsHeat 𝓜 S D)
    {Qf : Flat.L2G →L[ℝ] Flat.L2G →L[ℝ] Flat.L32}
    {S' : ℝ → Flat.Xs univ →L[ℝ] Flat.Xs univ}
    {Es : Submodule ℝ (E → E)} {𝒥 : Es →ₗ[ℝ] Flat.Xs univ}
    (h𝒥_eq : ∀ e : Es, ⇑(𝒥 e : Flat.L2G) =ᵐ[volume] Flat.grad (e : E → E))
    {Γ : Type*} [NormedAddCommGroup Γ] [NormedSpace ℝ Γ] {dX : Γ →L[ℝ] Flat.Xs univ}
    (hdX : ∀ γ, ‖dX γ‖ = ‖γ‖) (e : Es ≃ₗ[ℝ] Γ) (h𝒥_symm : ∀ γ, 𝒥 (e.symm γ) = dX γ)
    {R₀ R : ℝ} (hR_pos : 0 < R) (hRR₀ : R₀ ≤ R)
    (hEs_R₀ : ∀ e ∈ Es, Flat.IsTestField (ball 0 R₀) e)
    {P : Flat.Profile} {Cc : ℝ} {a : ℝ → E → E} (ha : Flat.IsCutoff P Cc R a)
    {αf : ℝ → Flat.Xs univ}
    (hαf0 : ∀ s ∈ Ico (0 : ℝ) 1, ⇑(αf s : Flat.L2G) =ᵐ[volume] Flat.grad (a s))
    {Kα : ℝ} (hαf_bound : ∀ s ∈ Ico (0 : ℝ) 1, ‖αf s‖ ≤ Kα * (1 - s) ^ (-(1 / 4) : ℝ))
    {N : ℕ} {p : Fin N → M} {ℓ ρ A : ℝ} {Φ : Fin N → E → M} {G : Fin N → E → E →L[ℝ] E}
    (hchart : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j))
    (hA : 0 < A) (hℓ_pos : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (h4Rρ : 4 * R ≤ ρ) (hRρ : R ≤ ρ)
    (hAℓR : A * ℓ * R ≤ 1)
    (hdisj : Pairwise fun i j => Disjoint (Φ i '' ball 0 (4 * R)) (Φ j '' ball 0 (4 * R)))
    {ΘX : ℝ → Flat.Xs univ →L[ℝ] Flat.L32}
    (hΘX_eq : ∀ s ∈ Ico (0 : ℝ) 1, ∀ x : Flat.Xs univ,
      ΘX s x = (2 : ℝ) • Qf (αf s : Flat.L2G) (x : Flat.L2G))
    {ΘY : Fin N → ℝ → 𝓜.V →L[ℝ] Flat.L32}
    (hΘY_is : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, IsTheta 𝓜 ℓ (Φ j) (G j) (a s) (ΘY j s))
    (hΘY_zero : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' : Set M, Disjoint s' (Φ j '' ball 0 R) →
      ∀ v ∈ 𝓜.suppIn s', ΘY j s v = 0)
    {C_dat C C_VE CR_VE err₀ : ℝ} (hC_dat : 0 < C_dat) (hCdatC : C_dat ≤ C)
    (hCR_VE : 0 < CR_VE)
    (hR_err_VE : C_VE * R ^ (-(5 / 2) : ℝ) ≤ err₀ / 2)
    (hℓ_VE : CR_VE * ((A + 1) * ℓ) ≤ err₀ / 2)
    (hℓ_VE_ag : CR_VE * Kα * ((A + 1) * ℓ) ≤ err₀)
    (hdat_bound : ∀ (p : M) (ℓ ρ A R : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E),
      IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → R₀ ≤ R → 4 * R ≤ ρ → A * ℓ * R ≤ 1 →
      ∀ (e : E → E) (g : Flat.L2G), Flat.IsTestField (ball 0 R₀) e →
        ⇑g =ᵐ[volume] Flat.grad e → ‖𝓜.ofField (push ℓ ρ Φ G e)‖ ≤ C_dat * ‖g‖)
    (hVE_R : ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E),
      IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → 4 * R ≤ ρ → A * ℓ * R ≤ 1 →
      ∃ VE : ℝ → Es →ₗ[ℝ] 𝓜.V, (∀ e, ContinuousOn (fun t => VE t e) (Icc 0 1)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ e : Es, VE t e ∈ 𝓜.suppIn (Φ '' ball 0 (4 * R)) ∧
          ‖VE t e - S (ℓ ^ 2 * t) (𝓜.ofField (push ℓ ρ Φ G e))‖
            ≤ (C_VE * R ^ (-(5 / 2) : ℝ) + CR_VE * ((A + 1) * ℓ)) * ‖𝒥 e‖ ∧
          ∀ (a' : E → E) (Θ : 𝓜.V →L[ℝ] Flat.L32) (g : Flat.Xs univ),
            Flat.IsTestField (ball 0 R) a' → IsTheta 𝓜 ℓ Φ G a' Θ →
            ⇑(g : Flat.L2G) =ᵐ[volume] Flat.grad a' →
            ‖Θ (VE t e) - (2 : ℝ) • Qf g (S' t (𝒥 e) : Flat.Xs univ)‖
              ≤ CR_VE * ((A + 1) * ℓ) * ‖g‖ * ‖𝒥 e‖) :
    ∃ (datY : Fin N → Γ →L[ℝ] 𝓜.V) (VE : Fin N → ℝ → Γ →L[ℝ] 𝓜.V),
      (∀ j γ, datY j γ = 𝓜.ofField (push ℓ ρ (Φ j) (G j) ((e.symm γ : Es) : E → E))) ∧
      (∀ j, ‖datY j‖ ≤ C) ∧
      (∀ j γ, ContinuousOn (fun t => VE j t γ) (Icc 0 1)) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ γ, ‖VE j t γ - S (ℓ ^ 2 * t) (datY j γ)‖ ≤ err₀ * ‖γ‖) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, ∀ γ,
        ‖ΘY j s (VE j t γ) - ΘX s (S' t (dX γ))‖
          ≤ err₀ * (1 - s) ^ (-(1 / 4) : ℝ) * ‖γ‖) ∧
      (∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, ∀ γ,
        ΘY i s (VE j t γ) = 0) := by
  have hnorm_symm : ∀ γ : Γ, ‖𝒥 (e.symm γ)‖ = ‖γ‖ := fun γ => by
    rw [h𝒥_symm γ, hdX]
  have hVE_all := fun j => hVE_R (p j) ℓ ρ A (Φ j) (G j) (hchart j) hℓ1 h4Rρ hAℓR
  let VE_raw : Fin N → ℝ → Es →ₗ[ℝ] 𝓜.V := fun j => (hVE_all j).choose
  have hVE_raw_cont : ∀ j e, ContinuousOn (fun t => VE_raw j t e) (Icc 0 1) :=
    fun j => (hVE_all j).choose_spec.1
  have hVE_raw_prop := fun j => (hVE_all j).choose_spec.2
  have hR₀ρ_ball : ball (0 : E) R₀ ⊆ ball 0 ρ := Metric.ball_subset_ball (hRR₀.trans hRρ)
  let datY_lin : Fin N → Γ →ₗ[ℝ] 𝓜.V := fun j =>
    { toFun := fun γ => 𝓜.ofField (push ℓ ρ (Φ j) (G j) ((e.symm γ : Es) : E → E))
      map_add' := fun γ₁ γ₂ => by
        rw [map_add]
        exact scaled_ofField_push_add 𝓜 (hchart j)
          (scaled_testField_mono hR₀ρ_ball (hEs_R₀ _ (e.symm γ₁).2))
          (scaled_testField_mono hR₀ρ_ball (hEs_R₀ _ (e.symm γ₂).2))
      map_smul' := fun r γ => by
        rw [map_smul, RingHom.id_apply]
        exact scaled_ofField_push_smul 𝓜 (hchart j) r
          (scaled_testField_mono hR₀ρ_ball (hEs_R₀ _ (e.symm γ).2)) }
  have hdatY_bound : ∀ j (γ : Γ), ‖datY_lin j γ‖ ≤ C_dat * ‖γ‖ := by
    intro j γ
    have h1 := hdat_bound (p j) ℓ ρ A R (Φ j) (G j) (hchart j) hℓ1 hRR₀ h4Rρ hAℓR
      ((e.symm γ : Es) : E → E) (𝒥 (e.symm γ) : Flat.L2G)
      (hEs_R₀ _ (e.symm γ).2) (h𝒥_eq (e.symm γ))
    have hnorm_coe : ‖((𝒥 (e.symm γ) : Flat.Xs univ) : Flat.L2G)‖ = ‖γ‖ := by
      change ‖𝒥 (e.symm γ)‖ = ‖γ‖
      exact hnorm_symm γ
    rw [hnorm_coe] at h1
    exact h1
  have hVE_bound : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ γ : Γ,
      ‖VE_raw j t (e.symm γ)‖ ≤ (err₀ + C_dat) * ‖γ‖ := by
    intro j t ht γ
    have hv := (hVE_raw_prop j t ht (e.symm γ)).2.1
    rw [hnorm_symm γ] at hv
    have hdiff : ‖VE_raw j t (e.symm γ) - S (ℓ ^ 2 * t) (datY_lin j γ)‖ ≤ err₀ * ‖γ‖ :=
      hv.trans (mul_le_mul_of_nonneg_right (by linarith [hR_err_VE, hℓ_VE]) (norm_nonneg γ))
    have hS_le : ‖S (ℓ ^ 2 * t) (datY_lin j γ)‖ ≤ C_dat * ‖γ‖ := by
      calc ‖S (ℓ ^ 2 * t) (datY_lin j γ)‖
          ≤ ‖S (ℓ ^ 2 * t)‖ * ‖datY_lin j γ‖ := (S _).le_opNorm _
        _ ≤ 1 * (C_dat * ‖γ‖) :=
            mul_le_mul (hS.S_norm (ℓ ^ 2 * t) (mul_nonneg (sq_nonneg ℓ) ht.1))
              (hdatY_bound j γ) (norm_nonneg _) zero_le_one
        _ = C_dat * ‖γ‖ := one_mul _
    have htri : ‖VE_raw j t (e.symm γ)‖ ≤
        ‖VE_raw j t (e.symm γ) - S (ℓ ^ 2 * t) (datY_lin j γ)‖ +
          ‖S (ℓ ^ 2 * t) (datY_lin j γ)‖ := norm_le_norm_sub_add _ _
    linarith
  let datY : Fin N → Γ →L[ℝ] 𝓜.V := fun j =>
    LinearMap.mkContinuous (datY_lin j) C_dat (hdatY_bound j)
  let VE : Fin N → ℝ → Γ →L[ℝ] 𝓜.V := fun j t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then
      LinearMap.mkContinuous ((VE_raw j t).comp e.symm.toLinearMap) (err₀ + C_dat)
        (hVE_bound j t ht)
    else 0
  have hVE_eq : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ γ, VE j t γ = VE_raw j t (e.symm γ) := by
    intro j t ht γ
    simp only [VE, dite_eq_left ht]
    rfl
  refine ⟨datY, VE, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h1 : ‖datY j‖ ≤ C_dat :=
      ContinuousLinearMap.opNorm_le_bound _ hC_dat.le (hdatY_bound j)
    exact h1.trans hCdatC
  · intro j γ
    exact (hVE_raw_cont j (e.symm γ)).congr fun t ht => hVE_eq j t ht γ
  · intro j t ht γ
    rw [hVE_eq j t ht γ]
    have hv := (hVE_raw_prop j t ht (e.symm γ)).2.1
    rw [hnorm_symm γ] at hv
    calc ‖VE_raw j t (e.symm γ) - S (ℓ ^ 2 * t) (datY j γ)‖
        ≤ (C_VE * R ^ (-(5 / 2) : ℝ) + CR_VE * ((A + 1) * ℓ)) * ‖γ‖ := hv
      _ ≤ err₀ * ‖γ‖ := mul_le_mul_of_nonneg_right (by linarith [hR_err_VE, hℓ_VE]) (norm_nonneg γ)
  · intro j t ht s hs γ
    rw [hVE_eq j t ht γ, hΘX_eq s hs (S' t (dX γ))]
    have hv := (hVE_raw_prop j t ht (e.symm γ)).2.2
      (a s) (ΘY j s) (αf s) (ha.test s hs.2) (hΘY_is j s hs) (hαf0 s hs)
    rw [h𝒥_symm γ, hdX] at hv
    calc ‖ΘY j s (VE_raw j t (e.symm γ)) -
          (2 : ℝ) • Qf (αf s : Flat.L2G) (S' t (dX γ) : Flat.Xs univ)‖
        ≤ CR_VE * ((A + 1) * ℓ) * ‖αf s‖ * ‖γ‖ := hv
      _ ≤ CR_VE * ((A + 1) * ℓ) * (Kα * (1 - s) ^ (-(1 / 4) : ℝ)) * ‖γ‖ := by
          have h1 := hαf_bound s hs
          gcongr
      _ = (CR_VE * Kα * ((A + 1) * ℓ)) * (1 - s) ^ (-(1 / 4) : ℝ) * ‖γ‖ := by ring
      _ ≤ err₀ * (1 - s) ^ (-(1 / 4) : ℝ) * ‖γ‖ := by
          have h1 : 0 ≤ (1 - s) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (sub_pos.mpr hs.2).le _
          gcongr
  · intro i j hij t ht s hs γ
    rw [hVE_eq j t ht γ]
    have hsupp := (hVE_raw_prop j t ht (e.symm γ)).1
    have hdisj' : Disjoint (Φ j '' ball 0 (4 * R)) (Φ i '' ball 0 R) :=
      (hdisj hij.symm).mono_right (image_mono (Metric.ball_subset_ball (by linarith [hR_pos])))
    exact hΘY_zero i s hs _ hdisj' _ hsupp

omit [CompactSpace M] [T2Space M] in
/-- The responses to the quadratic source and to the term of order zero at scale `ℓ`. -/
theorem scaled_exists_BL_props
    (hS : IsHeat 𝓜 S D)
    {ℓ CQ C CZ err₀ : ℝ} (hℓ_pos : 0 < ℓ) (hCQC : CQ ≤ C) (herr₀ : 0 < err₀) (hℓ_CZ : CZ * ℓ ≤ err₀)
    (hQ_bound : ∀ t, 0 < t → ∀ v w, ‖D t (Q v w)‖ ≤ CQ * t ^ (-(3 / 4) : ℝ) * ‖v‖ * ‖w‖)
    (hZ_bound : ∀ t, 0 < t → ∀ v, ‖D t (Z v)‖ ≤ CZ * t ^ (-(1 / 2) : ℝ) * ‖v‖) :
    ∃ (B : ℝ → 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V) (L : ℝ → 𝓜.V →L[ℝ] 𝓜.V),
      (∀ t y y', B t y y' = ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * t) (Q y y')) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ y y', ‖B t y y'‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖) ∧
      (∀ y y', ContinuousOn (fun t => B t y y') (Ioc 0 1)) ∧
      (∀ t y, L t y = ℓ ^ 2 • D (ℓ ^ 2 * t) (Z y)) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ‖L t‖ ≤ err₀ * t ^ (-(1 / 2) : ℝ)) ∧
      (∀ y, ContinuousOn (fun t => L t y) (Ioc 0 1)) := by
  let B : ℝ → 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V := fun t =>
    ℓ ^ (3 / 2 : ℝ) • ((ContinuousLinearMap.compL ℝ 𝓜.V 𝓜.V 𝓜.V (D (ℓ ^ 2 * t))).comp Q)
  let L : ℝ → 𝓜.V →L[ℝ] 𝓜.V := fun t => ℓ ^ 2 • (D (ℓ ^ 2 * t)).comp Z
  refine ⟨B, L, fun _ _ _ => rfl, ?_, ?_, fun _ _ => rfl, ?_, ?_⟩
  · intro t ht y y'
    change ‖ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * t) (Q y y')‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hℓ_pos.le _)]
    have h1 := hQ_bound (ℓ ^ 2 * t) (mul_pos (sq_pos_of_pos hℓ_pos) ht.1) y y'
    calc ℓ ^ (3 / 2 : ℝ) * ‖D (ℓ ^ 2 * t) (Q y y')‖
        ≤ ℓ ^ (3 / 2 : ℝ) * (CQ * (ℓ ^ 2 * t) ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hℓ_pos.le _)
      _ = CQ * (ℓ ^ (3 / 2 : ℝ) * (ℓ ^ 2 * t) ^ (-(3 / 4) : ℝ)) * ‖y‖ * ‖y'‖ := by ring
      _ = CQ * t ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖ := by rw [scaled_rpow_B hℓ_pos ht.1]
      _ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖ := by
          have hpow : 0 ≤ t ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg ht.1.le _
          have ha := mul_le_mul_of_nonneg_right hCQC hpow
          have hb := mul_le_mul_of_nonneg_right ha (norm_nonneg y)
          exact mul_le_mul_of_nonneg_right hb (norm_nonneg y')
  · intro y y'
    exact continuousOn_const.smul ((hS.D_cont (Q y y')).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun t ht => mul_pos (sq_pos_of_pos hℓ_pos) ht.1))
  · intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg herr₀.le (Real.rpow_nonneg ht.1.le _)) fun y => ?_
    change ‖ℓ ^ 2 • D (ℓ ^ 2 * t) (Z y)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ℓ)]
    have h1 := hZ_bound (ℓ ^ 2 * t) (mul_pos (sq_pos_of_pos hℓ_pos) ht.1) y
    calc ℓ ^ 2 * ‖D (ℓ ^ 2 * t) (Z y)‖
        ≤ ℓ ^ 2 * (CZ * (ℓ ^ 2 * t) ^ (-(1 / 2) : ℝ) * ‖y‖) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg ℓ)
      _ = CZ * (ℓ ^ 2 * (ℓ ^ 2 * t) ^ (-(1 / 2) : ℝ)) * ‖y‖ := by ring
      _ = (CZ * ℓ) * t ^ (-(1 / 2) : ℝ) * ‖y‖ := by rw [scaled_rpow_L hℓ_pos ht.1]; ring
      _ ≤ err₀ * t ^ (-(1 / 2) : ℝ) * ‖y‖ := by
          have hpow : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ht.1.le _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hℓ_CZ hpow) (norm_nonneg y)
  · intro y
    exact continuousOn_const.smul ((hS.D_cont (Z y)).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun t ht => mul_pos (sq_pos_of_pos hℓ_pos) ht.1))

end ClosedNS
