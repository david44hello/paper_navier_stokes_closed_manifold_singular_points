-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.Assemble

/-!
# The linearized source of a localized field

Where a localized field agrees with an element of the energy space of three-space, the source
linearized about a field `a` on the manifold differs from the source in three-space only by the
metric.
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

variable (𝓜 : EnergyModel M) {vel : Flat.L2G →L[ℝ] Flat.L6}
  {Qf : Flat.L2G →L[ℝ] Flat.L2G →L[ℝ] Flat.L32}

omit [CompactSpace M] in
/-- The source linearized about `a` for the field localized at radius `R`, against the source of an
element `X` that agrees with the localized field on the ball of radius `2R`. -/
theorem dataPulse_theta (hvel : Flat.IsVelocityMap vel)
    (hQf : ∀ g h, ⇑(Qf g h) =ᵐ[volume] Flat.pathSource vel g h) {R : ℝ} (hR : 1 ≤ R) :
    ∃ CR : ℝ, 0 < CR ∧ ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E),
      IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → 4 * R ≤ ρ → A * ℓ * R ≤ 1 →
      ∀ (u : E → E), ContDiff ℝ ∞ u → ∀ X : Flat.Xs univ,
        (∀ᵐ x ∂(volume : Measure E), x ∈ ball (0 : E) (2 * R) →
          (Flat.pulse_cls univ (Flat.pulse_V u 0 R) : Flat.L2G) x = (X : Flat.L2G) x ∧
            vel (Flat.pulse_cls univ (Flat.pulse_V u 0 R)) x = vel X x) →
      ∀ (a : E → E) (Θ : 𝓜.V →L[ℝ] Flat.L32)
        (g : Flat.Xs univ), Flat.IsTestField (ball 0 R) a → IsTheta 𝓜 ℓ Φ G a Θ →
        ⇑(g : Flat.L2G) =ᵐ[volume] Flat.grad a →
        ‖Θ (pulse_field 𝓜 ℓ ρ Φ G R u) - (2 : ℝ) • Qf g X‖
          ≤ CR * ((A + 1) * ℓ) * ‖g‖ * ‖Flat.pulse_cls univ (Flat.pulse_V u 0 R)‖ := by
  obtain ⟨Cm, hCm, hmet⟩ := defect_metric (M := M)
  obtain ⟨K, hK, hsix⟩ := pulse_n_six (F := E) (3 * R)
  have hR0 : 0 < R := by linarith
  obtain ⟨Ks, hKs, hKs0⟩ : ∃ Ks, Ks = pulse_Ks (3 * Cm) ∧ 0 ≤ Ks :=
    ⟨_, rfl, pulse_Ks_nonneg (by positivity)⟩
  have hν := norm_nonneg vel
  refine ⟨Ks * (3 * Cm * R) * (2 * ‖vel‖ * K * ‖vel‖ + 2 * ‖vel‖) + 1, by positivity, ?_⟩
  intro p ℓ ρ A Φ G h hℓ hρ hA u hsm X hcen a Θ g ha hΘ hg
  obtain ⟨-, hs⟩ := pulse_size hCm hmet h hℓ hR hρ hA
  have hV := pulse_in_V hsm hR0
  have hT := hV.ball hR0 hρ
  set V := Flat.pulse_V u 0 R with hVd
  set v := Flat.pulse_cls univ V with hv
  have hvc : ⇑(v : Flat.L2G) =ᵐ[volume] Flat.grad V := Flat.pulse_cls_coe hV.test
  have hvv : ⇑(vel v) =ᵐ[volume] V := hvel.1 _ hV.test _ hvc
  have hau : Flat.IsTestField univ a := Flat.pulse_test_univ ha
  have hga : ⇑(vel g) =ᵐ[volume] a := hvel.1 _ hau _ hg
  obtain ⟨b, hb⟩ := Flat.pulse_exists_L2 ha.smooth.continuous ha.compact
  -- the field on the manifold seen in the chart
  have hΘ' : ⇑(Θ (pulse_field 𝓜 ℓ ρ Φ G R u))
      =ᵐ[volume] linSource G a (hat ℓ Φ G (push ℓ ρ Φ G V)) := by
    rw [pulse_field, defect_ofField 𝓜 h hT]
    exact hΘ ⟨_, defect_push_sol h hT⟩
  have ha0 : ∀ y ∉ ball (0 : E) R, y ∉ tsupport a := fun y hy h' => hy (ha.support h')
  have hκ0 : 0 ≤ Cm * (A * ℓ) * (3 * R) := mul_nonneg hs.hκ (by linarith)
  have hmain : ‖Θ (pulse_field 𝓜 ℓ ρ Φ G R u)
      - (2 : ℝ) • Qf g X‖ ≤ Ks * (Cm * (A * ℓ) * (3 * R))
        * (2 * (‖vel v‖ * ‖b‖) + ‖vel v‖ * ‖(g : Flat.L2G)‖ + ‖vel g‖ * ‖(v : Flat.L2G)‖) := by
    refine pulse_prod_bound (by positivity) _ _ _ _ _ ?_
    filter_upwards [hΘ', hQf g X, hcen, hvc, hvv, hga, hg, hb,
      Lp.coeFn_sub (Θ (pulse_field 𝓜 ℓ ρ Φ G R u))
        ((2 : ℝ) • Qf g X),
      Lp.coeFn_smul (2 : ℝ) (Qf g X)] with y e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    rw [e9, Pi.sub_apply, e1, e10, Pi.smul_apply, e2, e4, e5, e6, e7, e8]
    by_cases hy : y ∈ ball (0 : E) R
    · have hy3 : y ∈ ball (0 : E) (3 * R) := ball_subset_ball (by linarith) hy
      have hyρ := hs.mem hy3
      obtain ⟨f1, f2⟩ := e3 (ball_subset_ball (by linarith) hy)
      have f3 : Flat.pathSource vel g X y
          = Flat.source a V (Flat.grad a) (Flat.grad V) y := by
        simp only [Flat.pathSource, Flat.source]
        rw [e6, e7, ← f1, ← f2, e4, e5]
      have hhat : ∀ z ∈ ball (0 : E) ρ, hat ℓ Φ G (push ℓ ρ Φ G V) z = V z := fun z hz =>
        defect_hat_push h hT hz
      have f4 : (WithLp.toLp 2 fun i => fderiv ℝ (fun z => ⟪a z,
          hat ℓ Φ G (push ℓ ρ Φ G V) z⟫_ℝ) y (Flat.ee i) : E)
          = Flat.heatPot_gradS (fun z => ⟪a z, V z⟫_ℝ) y := by
        have : (fun z => ⟪a z, hat ℓ Φ G (push ℓ ρ Φ G V) z⟫_ℝ) =ᶠ[𝓝 y] fun z => ⟪a z, V z⟫_ℝ := by
          filter_upwards [isOpen_ball.mem_nhds hyρ] with z hz
          rw [hhat z hz]
        rw [this.fderiv_eq]
        rfl
      have f5 := pulse_adv_eq ha.smooth hV.test.smooth y
      have f6 := pulse_source_point hs ha.smooth hV.test.smooth hy3
      rw [f3, pulse_flat_source, ← f5, linSource, f4, hhat y hyρ,
        defect_chartCurl_congr hhat hyρ, hKs]
      have f7 : -((dens G y)⁻¹ • (cross (chartCurl G a y) (V y) + cross (chartCurl G V y) (a y)))
          - Flat.heatPot_gradS (fun z => ⟪a z, V z⟫_ℝ) y
          - -(cross (Flat.curl a y) (V y) + cross (Flat.curl V y) (a y)
            + Flat.heatPot_gradS (fun z => ⟪a z, V z⟫_ℝ) y)
          = -((dens G y)⁻¹ • (cross (Flat.curl (fun z => mat G z (a z)) y) (V y)
            + cross (Flat.curl (fun z => mat G z (V z)) y) (a y))
            - (cross (Flat.curl a y) (V y) + cross (Flat.curl V y) (a y))) := by
        simp only [chartCurl]
        abel
      rw [f7, norm_neg]
      exact f6.trans_eq (by ring)
    · have g1 := ha0 y hy
      have g2 : a y = 0 := image_eq_zero_of_notMem_tsupport g1
      have g3 : Flat.grad a y = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
        g1 (Flat.pulse_grad_support a h')
      have g4 : (WithLp.toLp 2 fun i => fderiv ℝ (fun z => ⟪a z,
          hat ℓ Φ G (push ℓ ρ Φ G V) z⟫_ℝ) y (Flat.ee i) : E) = 0 := by
        have : (fun z => ⟪a z, hat ℓ Φ G (push ℓ ρ Φ G V) z⟫_ℝ) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds g1] with z hz
          rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_left]
        rw [this.fderiv_eq]
        ext i; simp
      have g5 : linSource G a (hat ℓ Φ G (push ℓ ρ Φ G V)) y = 0 := by
        rw [linSource, g4, defect_chartCurl_zero g1, g2, defect_cross_eq, defect_cross_eq]
        simp
      have g6 : Flat.pathSource vel g X y = 0 := by
        simp only [Flat.pathSource, Flat.source]
        rw [e6, e7, g2, g3]
        simp
      rw [g5, g6, smul_zero, sub_zero, norm_zero, g2, g3]
      simp
  -- the norms
  have n2 : ‖vel v‖ ≤ ‖vel‖ * ‖v‖ := vel.le_opNorm _
  have n3 : ‖vel g‖ ≤ ‖vel‖ * ‖g‖ := vel.le_opNorm _
  have n4 : ‖b‖ ≤ K * ‖vel g‖ := by
    rw [pulse_norm_eq_n (r := 3 * R) hb fun y hy => image_eq_zero_of_notMem_tsupport
      (ha0 y fun h' => hy (ball_subset_ball (by linarith) h'))]
    exact hsix (vel g) a ha.smooth.continuous hga
  have m1 : ‖(g : Flat.L2G)‖ = ‖g‖ := rfl
  have m2 : ‖(v : Flat.L2G)‖ = ‖v‖ := rfl
  rw [m1, m2] at hmain
  refine hmain.trans ?_
  have hA0 := h.const_pos
  have hℓ0 := h.scale_pos
  have q4 : A * ℓ ≤ (A + 1) * ℓ := by gcongr; linarith
  have q6 : 0 < A * ℓ := by positivity
  have hg0 := norm_nonneg g
  have hv0 := norm_nonneg v
  have n5 : 2 * (‖vel v‖ * ‖b‖) + ‖vel v‖ * ‖g‖ + ‖vel g‖ * ‖v‖
      ≤ (2 * ‖vel‖ * K * ‖vel‖ + 2 * ‖vel‖) * ‖v‖ * ‖g‖ := by
    calc _ ≤ 2 * ((‖vel‖ * ‖v‖) * (K * (‖vel‖ * ‖g‖))) + (‖vel‖ * ‖v‖) * ‖g‖
          + (‖vel‖ * ‖g‖) * ‖v‖ := by
          gcongr
          exact n4.trans (by gcongr)
      _ = _ := by ring
  generalize (A + 1) * ℓ = lam at q4 ⊢
  generalize A * ℓ = x at q4 q6 ⊢
  have hlam : 0 ≤ lam := q6.le.trans q4
  calc _ ≤ Ks * (Cm * lam * (3 * R)) * ((2 * ‖vel‖ * K * ‖vel‖ + 2 * ‖vel‖) * ‖v‖ * ‖g‖) :=
        mul_le_mul (by gcongr) n5 (by positivity) (by positivity)
    _ = Ks * (3 * Cm * R) * (2 * ‖vel‖ * K * ‖vel‖ + 2 * ‖vel‖) * (lam * ‖g‖ * ‖v‖) := by ring
    _ ≤ (Ks * (3 * Cm * R) * (2 * ‖vel‖ * K * ‖vel‖ + 2 * ‖vel‖) + 1) * (lam * ‖g‖ * ‖v‖) := by
        gcongr; linarith
    _ = _ := by ring

end ClosedNS
