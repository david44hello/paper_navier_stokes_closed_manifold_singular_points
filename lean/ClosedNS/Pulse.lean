-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartSource
public import ClosedNS.Flat.HeatPotential
public import ClosedNS.Flat.Glue.Whole
public import ClosedNS.Pulse.Assemble
public import ClosedNS.Pulse.Extend

/-!
# Comparison of the heat flows in a chart

Lemma 3.1 for sources, in the form that the proof uses. There are localized maps that are close to the
response of the heat flow of the manifold to a source in a ball of the chart. In the proof they are
flat responses, cut off through a vector potential and moved to the manifold. The error of the
cutoff has the kernel `t^(-1/2)`, the error of the metric has the kernel `t^(-3/4)` and a factor
`ℓ`.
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

variable {CS : ℝ} {vel : Flat.L2G →L[ℝ] Flat.L6} {S' : ℝ → Flat.Xs univ →L[ℝ] Flat.Xs univ}
  {N' : ℝ → Flat.L2 →L[ℝ] Flat.Xs univ} {K' : ℝ → Flat.L32 →L[ℝ] Flat.Xs univ}
  {Qf : Flat.L2G →L[ℝ] Flat.L2G →L[ℝ] Flat.L32}

variable (𝓜 : EnergyModel M) {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V}

/-- The localized response to a source in the ball of radius `R`. -/
theorem exists_pulse (hS : IsHeat 𝓜 S D) (hvel : Flat.IsVelocityMap vel)
    (h' : Flat.IsStokesFlow CS univ vel S' N' K')
    (hQf : ∀ g h, ⇑(Qf g h) =ᵐ[volume] Flat.pathSource vel g h) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∃ CR : ℝ, 0 < CR ∧
    ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (τ : Flat.L32 →L[ℝ] 𝓜.V),
      IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → 4 * R ≤ ρ → A * ℓ * R ≤ 1 → IsTau 𝓜 ℓ Φ G R τ →
    ∃ VZ : ℝ → Flat.L32 →L[ℝ] 𝓜.V, (∀ f, ContinuousOn (fun t => VZ t f) (Ioc 0 1)) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : Flat.L32, Flat.VanishesOff (ball 0 R) f →
        VZ t f ∈ 𝓜.suppIn (Φ '' ball 0 (4 * R)) ∧
        ‖VZ t f - ℓ ^ 2 • D (ℓ ^ 2 * t) (τ f)‖ ≤ (C * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)
          + CR * ((A + 1) * ℓ) * t ^ (-(3 / 4) : ℝ)) * ‖f‖ ∧
        ∀ (a : E → E) (Θ : 𝓜.V →L[ℝ] Flat.L32) (g : Flat.Xs univ),
          Flat.IsTestField (ball 0 R) a → IsTheta 𝓜 ℓ Φ G a Θ →
          ⇑(g : Flat.L2G) =ᵐ[volume] Flat.grad a →
          ‖Θ (VZ t f) - (2 : ℝ) • Qf g (K' t f : Flat.Xs univ)‖
            ≤ CR * ((A + 1) * ℓ) * ‖g‖ * t ^ (-(3 / 4) : ℝ) * ‖f‖ := by
  obtain ⟨CA, hCA, hP, hlin⟩ := Flat.pulse_pot_facts
  obtain ⟨C, hC, hbd⟩ := pulse_smooth_bound 𝓜 hS hvel h' hCA hP
  obtain ⟨Cm, hCm, hmet⟩ := defect_metric (M := M)
  refine ⟨C, hC, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := hbd R hR
  obtain ⟨C₂, hC₂, h₂⟩ := pulse_theta_bound 𝓜 hvel h' hQf hCA hP hR
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro p ℓ ρ A Φ G τ h hℓ hρ hA hτ
  obtain ⟨-, hs⟩ := pulse_size hCm hmet h hℓ hR hρ hA
  have hℓ0 := h.scale_pos
  have hA0 := h.const_pos
  have hlam : 0 ≤ (A + 1) * ℓ := by positivity
  have hPφ : ∀ φ : Flat.pulse_F 0 R, Flat.IsHeatPotential CA φ.1 (Flat.pulse_pot φ.1) := fun φ =>
    hP φ.1 φ.2.1 φ.2.2.1
  -- the localized response is linear on smooth sources
  have hT : ∀ t, ∃ T : Flat.pulse_F 0 R →ₗ[ℝ] 𝓜.V, 0 ≤ t →
      ∀ φ, T φ = pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot φ.1 t) := by
    intro t
    by_cases ht : 0 ≤ t
    · obtain ⟨T, hT⟩ := pulse_linear
        (fun φ : Flat.pulse_F 0 R => pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot φ.1 t))
        fun c φ ψ => by
          have e := hlin c φ.1 ψ.1 φ.2.1 φ.2.2.1 ψ.2.1 ψ.2.2.1 t ht
          change pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot (c • φ.1 + ψ.1) t) = _
          rw [e, pulse_field_linear 𝓜 h hR0 hρ ((hPφ φ).smooth t ht) ((hPφ ψ).smooth t ht) c]
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose T hT using hT
  -- its norm, and the extension to all sources
  let m : ℝ → ℝ := fun t => C * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)
    + C₁ * ((A + 1) * ℓ) * t ^ (-(3 / 4) : ℝ) + t⁻¹ * ‖τ‖
  have hRp : 0 ≤ R ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hR0.le _
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ φ, ‖T t φ‖ ≤ m t * ‖Flat.pulse_toLp 0 R φ‖ := by
    intro t ht φ
    rw [hT t ht.1.le]
    set F := Flat.pulse_toLp 0 R φ
    have e1 := h₁ p ℓ ρ A Φ G τ h hℓ hρ hA hτ φ t ht
    have e2 : ‖ℓ ^ 2 • D (ℓ ^ 2 * t) (τ F)‖ ≤ t⁻¹ * ‖τ‖ * ‖F‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ℓ)]
      calc _ ≤ ℓ ^ 2 * ((ℓ ^ 2)⁻¹ * t⁻¹ * (‖τ‖ * ‖F‖)) := by
            have ht0 := ht.1
            refine mul_le_mul_of_nonneg_left ((pulse_D_le 𝓜 hS hℓ0 ht.1 _).trans ?_) (sq_nonneg ℓ)
            gcongr
            exact τ.le_opNorm F
        _ = _ := by field_simp
    have e3 := norm_add_le (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot φ.1 t)
      - ℓ ^ 2 • D (ℓ ^ 2 * t) (τ F)) (ℓ ^ 2 • D (ℓ ^ 2 * t) (τ F))
    rw [sub_add_cancel] at e3
    refine e3.trans ((add_le_add e1 e2).trans (le_of_eq ?_))
    simp only [m]
    ring
  have hV : ∀ t, ∃ V : Flat.L32 →L[ℝ] 𝓜.V, (t ∈ Ioc (0 : ℝ) 1 →
      (∀ φ, V (Flat.pulse_toLp 0 R φ) = T t φ) ∧ ‖V‖ ≤ m t) ∧
      ∀ f f' : Flat.L32, Flat.pulse_res (3 / 2) (ball (0 : E) R) f'
        = Flat.pulse_res (3 / 2) (ball (0 : E) R) f → V f' = V f := by
    intro t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · have hm0 : 0 ≤ m t := by
        have := ht.1
        positivity
      obtain ⟨V, hV1, hV2, hV3⟩ := pulse_ext hR0 (T t) hm0 (hbound t ht)
      exact ⟨V, fun _ => ⟨hV1, hV2⟩, hV3⟩
    · exact ⟨0, fun h => absurd h ht, fun _ _ _ => rfl⟩
  choose V hV hVres using hV
  have hVφ : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ φ, V t (Flat.pulse_toLp 0 R φ)
      = pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot φ.1 t) := fun t ht φ => by
    rw [(hV t ht).1, hT t ht.1.le]
  refine ⟨V, fun f => ?_, fun t ht f hf => ⟨?_, ?_, ?_⟩⟩
  · -- continuity in time
    obtain ⟨f', hf', hff⟩ := pulse_restrict R f
    refine (pulse_ext_cont hR0 (m := m) (fun t ht => (hV t ht).2) (fun s t hs' hst => ?_)
      (fun φ => ?_) hf').congr fun t _ => (hVres t f f' hff).symm
    · have e1 : t ^ (-(1 / 2) : ℝ) ≤ s ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hs' hst (by norm_num)
      have e2 : t ^ (-(3 / 4) : ℝ) ≤ s ^ (-(3 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hs' hst (by norm_num)
      have e3 : t⁻¹ ≤ s⁻¹ := inv_anti₀ hs' hst
      simp only [m]
      gcongr
    · refine (pulse_field_cont 𝓜 h hs (hPφ φ)).1.continuousOn.congr fun t ht => ?_
      change _ = pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_B (Flat.pulse_pot φ.1) t)
      rw [hVφ t ht, Flat.pulse_B_eq _ ht.1.le]
  · -- the support
    refine Flat.pulse_induction hR0 (P := fun f => V t f ∈ 𝓜.suppIn (Φ '' ball 0 (4 * R)))
      (isClosed_closure.preimage (V t).continuous) (fun φ => ?_) hf
    rw [hVφ t ht]
    exact pulse_field_supp 𝓜 h hR0 hρ ((hPφ φ).smooth t ht.1.le)
  · -- the comparison with the heat flow
    refine Flat.pulse_induction hR0 (P := fun f => ‖V t f - ℓ ^ 2 • D (ℓ ^ 2 * t) (τ f)‖
      ≤ (C * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)
        + (C₁ + C₂) * ((A + 1) * ℓ) * t ^ (-(3 / 4) : ℝ)) * ‖f‖)
      (isClosed_le (by fun_prop) (by fun_prop)) (fun φ => ?_) hf
    rw [hVφ t ht]
    refine (h₁ p ℓ ρ A Φ G τ h hℓ hρ hA hτ φ t ht).trans ?_
    have := Real.rpow_nonneg ht.1.le (-(3 / 4) : ℝ)
    gcongr
    linarith
  · -- the linearized source
    intro a Θ g ha hΘ hg
    have hcK : Continuous fun f : Flat.L32 => ((K' t f : Flat.Xs univ) : Flat.L2G) :=
      continuous_subtypeVal.comp (K' t).continuous
    refine Flat.pulse_induction hR0 (P := fun f => ‖Θ (V t f)
      - (2 : ℝ) • Qf g (K' t f : Flat.Xs univ)‖ ≤ (C₁ + C₂) * ((A + 1) * ℓ) * ‖g‖
        * t ^ (-(3 / 4) : ℝ) * ‖f‖) (isClosed_le ?_ (by fun_prop)) (fun φ => ?_) hf
    · exact ((Θ.continuous.comp (V t).continuous).sub
        (((Qf g).continuous.comp hcK).const_smul (2 : ℝ))).norm
    · rw [hVφ t ht]
      refine (h₂ p ℓ ρ A Φ G h hℓ hρ hA φ t ht a Θ g ha hΘ hg).trans ?_
      have := Real.rpow_nonneg ht.1.le (-(3 / 4) : ℝ)
      gcongr
      linarith

end ClosedNS
