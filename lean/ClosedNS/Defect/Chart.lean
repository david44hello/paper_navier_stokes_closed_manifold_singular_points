-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Bounds

/-!
# One chart: the path in the energy space and its equation

Continuity in time of the element of `V` that comes from one chart, its time derivative tested in
`H`, and the equation with the residual.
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

variable (𝓜 : EnergyModel M) {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V}
  {p : M} {ℓ ρ A r κ : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E} {a : ℝ → E → E}

/-- A smooth family in a chart is a continuous path in `V`. -/
theorem defect_path_cont (h : IsScaledChart p ℓ ρ A Φ G)
    (hW : defect_Metric ρ κ (mat G) fun y => (dens G y)⁻¹) (hr : r < ρ) (ha : defect_Family r a) :
    ContinuousOn (fun s => 𝓜.ofField (push ℓ ρ Φ G (a s))) (Ico 0 1) := by
  intro s₀ hs₀
  have hN := (defect_energy_cont hW hr ha (ℓ ^ 2) hs₀.2 s₀ hs₀.2).mono
    (fun x (hx : x ∈ Ico (0 : ℝ) 1) => hx.2)
  have hsq := (Real.continuous_sqrt.tendsto _).comp hN
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h0 : ∀ y : E, Flat.curl (fun _ : E => (0 : E)) y = 0 := fun y => by
    rw [Flat.pulse_curl_eq]
    simp
  simp only [sub_self, map_zero, h0, inner_zero_right, integral_zero, mul_zero, add_zero,
    Real.sqrt_zero] at hsq
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hV := ha.test hr hs
  have hV₀ := ha.test hr hs₀
  rw [defect_ofField_sub 𝓜 h hV hV₀, ← Real.sqrt_sq (norm_nonneg _),
    defect_ofField_norm 𝓜 h (defect_test_sub hV hV₀)]
  rfl

/-- The time derivative, tested in `H`. -/
theorem defect_path_deriv (h : IsScaledChart p ℓ ρ A Φ G)
    (hW : defect_Metric ρ κ (mat G) fun y => (dens G y)⁻¹) (hr : r < ρ) (ha : defect_Family r a)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (φ : Sol M) :
    ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G (a s))), 𝓜.toH φ⟫_ℝ
      - ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G (a 0))), 𝓜.toH φ⟫_ℝ
      = ∫ σ in (0 : ℝ)..s, ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G
          fun x => deriv (fun t => a t x) σ)), 𝓜.toH φ⟫_ℝ := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hc : ∀ σ ∈ uIcc 0 s, ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G
      fun x => deriv (fun t => a t x) σ)), 𝓜.toH φ⟫_ℝ = ℓ ^ 2 * ∫ y in ball (0 : E) ρ,
        ⟪mat G y (deriv (fun t => a t y) σ), hat ℓ Φ G φ.1 y⟫_ℝ := fun σ hσ => by
    rw [uIcc_of_le hs.1] at hσ
    exact defect_ofField_l2 𝓜 h (ha.deriv.test hr ⟨hσ.1, hσ.2.trans_lt hs.2⟩) φ
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul,
    defect_ofField_l2 𝓜 h (ha.test hr hs) φ, defect_ofField_l2 𝓜 h (ha.test hr h0) φ, ← mul_sub,
    defect_pairing_deriv hW hr ha (chart_hat_smooth h φ.2.1).continuousOn hs]

/-- The equation in one chart, tested with a smooth solenoidal field. -/
theorem defect_equation (hQ : IsSource 𝓜 Q) (h : IsScaledChart p ℓ ρ A Φ G)
    (hW : defect_Metric ρ κ (mat G) fun y => (dens G y)⁻¹) (hr : r < ρ) (ha : defect_Family r a)
    {ϖ : E → ℝ} (hϖ : ContDiff ℝ ∞ ϖ) (hϖ0 : ∀ x ∉ closedBall (0 : E) r, ϖ x = 0)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (φ : Sol M) :
    (ℓ ^ 2)⁻¹ * ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G fun x => deriv (fun t => a t x) s)), 𝓜.toH φ⟫_ℝ
      + ⟪𝓜.ofField (push ℓ ρ Φ G (a s)), 𝓜.toV φ⟫_ℝ
      - ℓ ^ (-(1 / 2) : ℝ) * ⟪Q (𝓜.ofField (push ℓ ρ Φ G (a s)))
          (𝓜.ofField (push ℓ ρ Φ G (a s))), 𝓜.toV φ⟫_ℝ
      = ∫ y in ball (0 : E) ρ, ⟪defect_res (mat G) (fun y => (dens G y)⁻¹) (ℓ ^ 2) (a s)
          (fun x => deriv (fun t => a t x) s) ϖ y, hat ℓ Φ G φ.1 y⟫_ℝ := by
  have hℓ := h.scale_pos
  have hV := ha.test hr hs
  have hV' := ha.deriv.test hr hs
  rw [defect_ofField_l2 𝓜 h hV' φ, defect_ofField_h1 𝓜 h hV φ, defect_source_same 𝓜 hQ h hV φ,
    ← defect_weak hW (isCompact_closedBall (0 : E) r) (closedBall_subset_ball hr) hV.smooth
      (ha.off s hs.2) hV'.smooth.continuous (fun x hx => ha.deriv_off hs.2 hx) hϖ hϖ0
      (chart_hat_smooth h φ.2.1) (fun y hy => by
        rw [chart_hat_divg h φ.2.1 hy, φ.2.2, mul_zero])]
  have h1 : (ℓ ^ 2)⁻¹ * ℓ ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have h2 : ℓ ^ (-(1 / 2) : ℝ) * ℓ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hℓ]; norm_num
  rw [← mul_assoc, h1, one_mul, mul_neg, sub_neg_eq_add, ← mul_assoc, h2, one_mul, ← add_assoc]
  rfl

end ClosedNS
