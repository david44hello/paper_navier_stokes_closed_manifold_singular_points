-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse

/-!
# Fields in a chart, moved to the manifold

Linearity of the map from fields in the ball to fields on the manifold, its bound by the gradient
norm for fields with support in a fixed ball, and linearity of the linearized source.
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

/-- The cross product is linear in differences. -/
theorem scaled_cross_sub (x y z : E) :
    cross (x - y) z = cross x z - cross y z ∧ cross z (x - y) = cross z x - cross z y := by
  constructor <;> (ext i; fin_cases i <;> simp [cross] <;> ring)

omit [IsManifold (𝓡 3) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The map of fields to the manifold is additive. -/
theorem scaled_push_add {ℓ ρ : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E} (u v : E → E) :
    push ℓ ρ Φ G (u + v) = push ℓ ρ Φ G u + push ℓ ρ Φ G v := by
  funext x
  have h1 := pulse_push_linear (ℓ := ℓ) (ρ := ρ) (Φ := Φ) (G := G) 1 u v x
  simp only [one_smul] at h1
  exact h1

omit [IsManifold (𝓡 3) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The map of fields to the manifold commutes with multiples. -/
theorem scaled_push_smul {ℓ ρ : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E} (r : ℝ) (u : E → E) :
    push ℓ ρ Φ G (r • u) = r • push ℓ ρ Φ G u := by
  have h0 : push ℓ ρ Φ G (fun _ => 0) = 0 := by
    have h1 := scaled_push_add (ℓ := ℓ) (ρ := ρ) (Φ := Φ) (G := G) (fun _ => 0) fun _ => 0
    have h2 : ((fun _ => 0) + fun _ => 0 : E → E) = fun _ => 0 := by simp [Pi.add_def]
    rw [h2] at h1
    exact left_eq_add.mp h1
  funext x
  have h1 := pulse_push_linear (ℓ := ℓ) (ρ := ρ) (Φ := Φ) (G := G) r u (fun _ => 0) x
  simp only [add_zero, h0, Pi.zero_apply] at h1
  exact h1

omit [CompactSpace M] in
/-- Additivity, for the elements of `V`. -/
theorem scaled_ofField_push_add {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}
    (h : IsScaledChart p ℓ ρ A Φ G) {u v : E → E}
    (hu : Flat.IsTestField (ball 0 ρ) u) (hv : Flat.IsTestField (ball 0 ρ) v) :
    𝓜.ofField (push ℓ ρ Φ G (u + v)) =
      𝓜.ofField (push ℓ ρ Φ G u) + 𝓜.ofField (push ℓ ρ Φ G v) := by
  have hu' : push ℓ ρ Φ G u ∈ Sol M := defect_push_sol h hu
  have hv' : push ℓ ρ Φ G v ∈ Sol M := defect_push_sol h hv
  have huv' : push ℓ ρ Φ G (u + v) ∈ Sol M := by
    rw [scaled_push_add]
    exact (Sol M).add_mem hu' hv'
  simp only [EnergyModel.ofField, dite_eq_left hu', dite_eq_left hv', dite_eq_left huv']
  rw [← map_add]
  congr 1
  exact Subtype.ext (scaled_push_add u v)

omit [CompactSpace M] in
/-- Multiples, for the elements of `V`. -/
theorem scaled_ofField_push_smul {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}
    (h : IsScaledChart p ℓ ρ A Φ G) (r : ℝ) {u : E → E}
    (hu : Flat.IsTestField (ball 0 ρ) u) :
    𝓜.ofField (push ℓ ρ Φ G (r • u)) = r • 𝓜.ofField (push ℓ ρ Φ G u) := by
  have hu' : push ℓ ρ Φ G u ∈ Sol M := defect_push_sol h hu
  have hru' : push ℓ ρ Φ G (r • u) ∈ Sol M := by
    rw [scaled_push_smul]
    exact (Sol M).smul_mem r hu'
  simp only [EnergyModel.ofField, dite_eq_left hu', dite_eq_left hru']
  rw [← map_smul]
  congr 1
  exact Subtype.ext (scaled_push_smul r u)

/-- A test field in a fixed ball, moved to the manifold, is bounded by its gradient norm. -/
theorem scaled_ofField_push_bound {vel : Flat.L2G →L[ℝ] Flat.L6} (hvel : Flat.IsVelocityMap vel)
    {r : ℝ} (hr : 1 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∀ (p : M) (ℓ ρ A R : ℝ) (Φ : E → M)
      (G : E → E →L[ℝ] E), IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → r ≤ R → 4 * R ≤ ρ → A * ℓ * R ≤ 1 →
      ∀ (e : E → E) (g : Flat.L2G), Flat.IsTestField (ball 0 r) e →
        ⇑g =ᵐ[volume] Flat.grad e → ‖𝓜.ofField (push ℓ ρ Φ G e)‖ ≤ C * ‖g‖ := by
  obtain ⟨Cm, hCm, hmet⟩ := defect_metric (M := M)
  obtain ⟨K, hK, h6⟩ := pulse_n_six (F := E) (3 * r)
  have hB : 0 ≤ pulse_Ce (3 * Cm) := pulse_Ce_nonneg (by positivity)
  refine ⟨pulse_Ce (3 * Cm) * (K * ‖vel‖ + 1) + 1, by positivity, ?_⟩
  intro p ℓ ρ A R Φ G h hℓ hrR hρ hA e g he hg
  have hA' : A * ℓ * r ≤ 1 :=
    (mul_le_mul_of_nonneg_left hrR (mul_pos h.const_pos h.scale_pos).le).trans hA
  obtain ⟨-, hs⟩ := pulse_size hCm hmet h hℓ hr (by linarith) hA'
  have hV : pulse_In r e := ⟨⟨he.smooth, he.compact, subset_univ _, he.div_free⟩,
    he.support.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))⟩
  have e1 : pulse_n (3 * r) e ≤ K * (‖vel‖ * ‖g‖) :=
    (h6 (vel g) e he.smooth.continuous (hvel.1 e hV.test g hg)).trans
      (mul_le_mul_of_nonneg_left (vel.le_opNorm g) hK)
  have e2 : pulse_n (3 * r) (Flat.grad e) ≤ ‖g‖ := pulse_n_le_norm hg
  calc _ ≤ _ := pulse_energy 𝓜 h hs hV
    _ ≤ pulse_Ce (3 * Cm) * (K * (‖vel‖ * ‖g‖) + ‖g‖) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) hB
    _ ≤ pulse_Ce (3 * Cm) * (K * (‖vel‖ * ‖g‖) + ‖g‖) + ‖g‖ :=
        le_add_of_nonneg_right (norm_nonneg g)
    _ = _ := by ring

omit [CompactSpace M] [T2Space M] in
/-- The linearized source is linear in the field about which it is taken. -/
theorem scaled_isTheta_sub {p : M} {ℓ ρ A R : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}
    (h : IsScaledChart p ℓ ρ A Φ G) (hRρ : R ≤ ρ) {a₁ a₂ : E → E}
    (ha₁ : Flat.IsTestField (ball 0 R) a₁) (ha₂ : Flat.IsTestField (ball 0 R) a₂)
    {Θ₁ Θ₂ : 𝓜.V →L[ℝ] Flat.L32}
    (hΘ₁ : IsTheta 𝓜 ℓ Φ G a₁ Θ₁) (hΘ₂ : IsTheta 𝓜 ℓ Φ G a₂ Θ₂) :
    IsTheta 𝓜 ℓ Φ G (a₁ - a₂) (Θ₁ - Θ₂) := by
  intro u
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (Θ₁ (𝓜.toV u)) (Θ₂ (𝓜.toV u)), hΘ₁ u, hΘ₂ u] with y hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2]
  set v : E → E := hat ℓ Φ G u.1
  by_cases hy : y ∈ ball (0 : E) ρ
  · have hnhds : ball (0 : E) ρ ∈ 𝓝 y := isOpen_ball.mem_nhds hy
    have hmat_d : DifferentiableAt ℝ (mat G) y :=
      ((defect_mat_smooth h).contDiffAt hnhds).differentiableAt (by simp)
    have hv_d : DifferentiableAt ℝ v y :=
      ((chart_hat_smooth h (mem_Sol.mp u.2).1).contDiffAt hnhds).differentiableAt (by simp)
    have ha₁_d : DifferentiableAt ℝ a₁ y := ha₁.smooth.differentiable (by simp) y
    have ha₂_d : DifferentiableAt ℝ a₂ y := ha₂.smooth.differentiable (by simp) y
    have hcurl_sub : chartCurl G (a₁ - a₂) y = chartCurl G a₁ y - chartCurl G a₂ y := by
      have hfn : (fun z => mat G z ((a₁ - a₂) z)) =
          (fun z => mat G z (a₁ z)) - (fun z => mat G z (a₂ z)) := by
        funext z
        simp only [Pi.sub_apply, map_sub]
      rw [chartCurl, chartCurl, chartCurl, Flat.heatPot_curl_eq, Flat.heatPot_curl_eq,
        Flat.heatPot_curl_eq, hfn,
        fderiv_sub (hmat_d.clm_apply ha₁_d) (hmat_d.clm_apply ha₂_d), map_sub]
    have hfd_sub : fderiv ℝ (fun z => ⟪a₁ z - a₂ z, v z⟫_ℝ) y =
        fderiv ℝ (fun z => ⟪a₁ z, v z⟫_ℝ) y - fderiv ℝ (fun z => ⟪a₂ z, v z⟫_ℝ) y := by
      have hfn : (fun z => ⟪a₁ z - a₂ z, v z⟫_ℝ) =
          (fun z => ⟪a₁ z, v z⟫_ℝ) - (fun z => ⟪a₂ z, v z⟫_ℝ) := by
        funext z
        simp only [Pi.sub_apply, inner_sub_left]
      rw [hfn, fderiv_sub (ha₁_d.inner ℝ hv_d) (ha₂_d.inner ℝ hv_d)]
    have hc1 := (scaled_cross_sub (chartCurl G a₁ y) (chartCurl G a₂ y) (v y)).1
    have hc2 := (scaled_cross_sub (a₁ y) (a₂ y) (chartCurl G v y)).2
    simp only [linSource, Pi.sub_apply, hcurl_sub, hfd_sub, hc1, hc2]
    ext i
    simp
    ring
  · have hball : ball (0 : E) R ⊆ ball 0 ρ := Metric.ball_subset_ball hRρ
    have hcross0L : ∀ w : E, cross 0 w = 0 := fun w => by
      have hc := (scaled_cross_sub 0 0 w).1
      simpa using hc
    have hcross0R : ∀ w : E, cross w 0 = 0 := fun w => by
      have hc := (scaled_cross_sub 0 0 w).2
      simpa using hc
    have hlin0 : ∀ a : E → E, tsupport a ⊆ ball 0 ρ → linSource G a v y = 0 := by
      intro a ha_supp
      have hnot : y ∉ tsupport a := fun hm => hy (ha_supp hm)
      have ha_ev : a =ᶠ[𝓝 y] (fun _ => (0 : E)) := by
        filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hnot] with z hz
          using image_eq_zero_of_notMem_tsupport hz
      have ha_y : a y = 0 := ha_ev.eq_of_nhds
      have hma_ev : (fun z => mat G z (a z)) =ᶠ[𝓝 y] (fun _ => (0 : E)) :=
        ha_ev.mono fun z hz => by simp [hz]
      have hcurl0 : chartCurl G a y = 0 := by
        rw [chartCurl, Flat.heatPot_curl_eq, hma_ev.fderiv_eq,
          (hasFDerivAt_const (0 : E) y).fderiv, map_zero]
      have hin_ev : (fun z => ⟪a z, v z⟫_ℝ) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
        ha_ev.mono fun z hz => by simp [hz]
      have hfd0 : fderiv ℝ (fun z => ⟪a z, v z⟫_ℝ) y = 0 := by
        rw [hin_ev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) y).fderiv]
      ext i
      simp [linSource, ha_y, hcurl0, hcross0L, hcross0R, hfd0]
    have hsub_supp : tsupport (a₁ - a₂) ⊆ ball 0 ρ :=
      (tsupport_sub a₁ a₂).trans (union_subset (ha₁.support.trans hball) (ha₂.support.trans hball))
    rw [hlin0 a₁ (ha₁.support.trans hball), hlin0 a₂ (ha₂.support.trans hball),
      hlin0 (a₁ - a₂) hsub_supp, sub_self]

end ClosedNS
