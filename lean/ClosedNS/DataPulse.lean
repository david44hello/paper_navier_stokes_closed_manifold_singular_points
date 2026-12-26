-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse
public import ClosedNS.DataPulse.Compare
public import ClosedNS.DataPulse.Theta

/-!
# The response to smooth solenoidal data in a chart

Lemma 3.1 for initial velocities, in the form that the proof uses: the localized response to
solenoidal test fields from a finite-dimensional space, uniformly down to time zero.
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

theorem exists_dataPulse (hS : IsHeat 𝓜 S D) (hvel : Flat.IsVelocityMap vel)
    (h' : Flat.IsStokesFlow CS univ vel S' N' K')
    (hQf : ∀ g h, ⇑(Qf g h) =ᵐ[volume] Flat.pathSource vel g h)
    (Es : Submodule ℝ (E → E)) [FiniteDimensional ℝ Es] {r : ℝ}
    (hEs : ∀ e ∈ Es, Flat.IsTestField (ball 0 r) e) (𝒥 : Es →ₗ[ℝ] Flat.Xs univ)
    (h𝒥 : ∀ e : Es, ⇑(𝒥 e : Flat.L2G) =ᵐ[volume] Flat.grad (e : E → E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → r ≤ R → ∃ CR : ℝ, 0 < CR ∧
    ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E),
      IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → 4 * R ≤ ρ → A * ℓ * R ≤ 1 →
    ∃ VE : ℝ → Es →ₗ[ℝ] 𝓜.V, (∀ e, ContinuousOn (fun t => VE t e) (Icc 0 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ e : Es, VE t e ∈ 𝓜.suppIn (Φ '' ball 0 (4 * R)) ∧
        ‖VE t e - S (ℓ ^ 2 * t) (𝓜.ofField (push ℓ ρ Φ G e))‖
          ≤ (C * R ^ (-(5 / 2) : ℝ) + CR * ((A + 1) * ℓ)) * ‖𝒥 e‖ ∧
        ∀ (a : E → E) (Θ : 𝓜.V →L[ℝ] Flat.L32) (g : Flat.Xs univ),
          Flat.IsTestField (ball 0 R) a → IsTheta 𝓜 ℓ Φ G a Θ →
          ⇑(g : Flat.L2G) =ᵐ[volume] Flat.grad a →
          ‖Θ (VE t e) - (2 : ℝ) • Qf g (S' t (𝒥 e) : Flat.Xs univ)‖
            ≤ CR * ((A + 1) * ℓ) * ‖g‖ * ‖𝒥 e‖ := by
  obtain ⟨CA, hCA, hP, hlin⟩ := Flat.pulse_pot_facts
  have hinj := Flat.dataPulse_injective hEs 𝒥 h𝒥
  obtain ⟨C₀, hC₀, hflat⟩ := Flat.dataPulse_flat hEs hinj hCA hP hlin
  obtain ⟨C, hC, hbd⟩ := dataPulse_smooth 𝓜 hS hEs hP hC₀ hflat
  obtain ⟨Cm, hCm, hmet⟩ := defect_metric (M := M)
  refine ⟨C, hC, fun R hR hr => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := hbd R hR hr
  obtain ⟨C₂, hC₂, h₂⟩ := dataPulse_theta 𝓜 hvel hQf hR
  obtain ⟨C₃, hC₃, h₃⟩ := hflat R hR hr
  refine ⟨C₁ + C₂ * C₃, by positivity, ?_⟩
  intro p ℓ ρ A Φ G h hℓ hρ hA
  obtain ⟨-, hs⟩ := pulse_size hCm hmet h hℓ hR hρ hA
  have hlam : 0 ≤ (A + 1) * ℓ := by
    have := h.scale_pos
    have := h.const_pos
    positivity
  have hPe : ∀ e : Es, Flat.IsHeatPotential CA e (Flat.pulse_pot e) := fun e =>
    hP e (hEs e e.2).smooth (hEs e e.2).compact
  -- the localized field is linear in the data
  have hT : ∀ t, ∃ T : Es →ₗ[ℝ] 𝓜.V, 0 ≤ t →
      ∀ e : Es, T e = pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot e t) := by
    intro t
    by_cases ht : 0 ≤ t
    · obtain ⟨T, hT⟩ := pulse_linear
        (fun e : Es => pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot e t))
        fun c e e' => by
          have e1 := hlin c e e' (hEs e e.2).smooth (hEs e e.2).compact (hEs e' e'.2).smooth
            (hEs e' e'.2).compact t ht
          change pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot (c • (e : E → E) + (e' : E → E)) t) = _
          rw [e1, pulse_field_linear 𝓜 h hR0 hρ ((hPe e).smooth t ht) ((hPe e').smooth t ht) c]
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose T hT using hT
  refine ⟨T, fun e => ?_, fun t ht e => ⟨?_, ?_, ?_⟩⟩
  · -- continuity in time
    refine (pulse_field_cont 𝓜 h hs (hPe e)).1.continuousOn.congr fun t ht => ?_
    change _ = pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_B (Flat.pulse_pot e) t)
    rw [hT t ht.1, Flat.pulse_B_eq _ ht.1]
  · -- the support
    rw [hT t ht.1]
    exact pulse_field_supp 𝓜 h hR0 hρ ((hPe e).smooth t ht.1)
  · -- the comparison with the heat flow
    rw [hT t ht.1]
    refine (h₁ p ℓ ρ A Φ G h hℓ hρ hA e t ht).trans ?_
    have : 0 ≤ C₂ * C₃ := by positivity
    gcongr
    linarith
  · -- the linearized source
    intro a Θ g ha hΘ hg
    rw [hT t ht.1]
    have he := hEs e e.2
    have he' : Flat.IsTestField (ball 0 R) (e : E → E) :=
      ⟨he.smooth, he.compact, he.support.trans (ball_subset_ball hr), he.div_free⟩
    have hV := pulse_in_V ((hPe e).smooth t ht.1) hR0
    have hv := Flat.pulse_cls_coe hV.test
    refine (h₂ p ℓ ρ A Φ G h hℓ hρ hA _ ((hPe e).smooth t ht.1) (S' t (𝒥 e))
      ((Flat.pulse_center hCA hvel h' hR0 (subset_univ (closedBall (0 : E) (3 * R)))).2 e he'
        (hPe e) t ht _ (𝒥 e) (h𝒥 e) hv) a Θ g ha hΘ hg).trans ?_
    have n1 : ‖Flat.pulse_cls univ (Flat.pulse_V (Flat.pulse_pot e t) 0 R)‖ ≤ C₃ * ‖𝒥 e‖ := by
      have e1 : ‖Flat.pulse_cls univ (Flat.pulse_V (Flat.pulse_pot e t) 0 R)‖
          = pulse_n (3 * R) (Flat.grad (Flat.pulse_V (Flat.pulse_pot e t) 0 R)) :=
        pulse_norm_eq_n hv fun y hy => image_eq_zero_of_notMem_tsupport fun h' =>
          hy (closedBall_subset_ball (by linarith) (hV.sub (Flat.pulse_grad_support _ h')))
      rw [e1]
      exact (h₃ e).b_grad t ht
    calc _ ≤ C₂ * ((A + 1) * ℓ) * ‖g‖ * (C₃ * ‖𝒥 e‖) := by gcongr
      _ = C₂ * C₃ * ((A + 1) * ℓ) * ‖g‖ * ‖𝒥 e‖ := by ring
      _ ≤ _ := by gcongr; linarith

end ClosedNS
