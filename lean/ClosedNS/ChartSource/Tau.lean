-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartSource.Norms

/-!
# A source in a chart as a functional

The pairing of a source in `L^{3/2}` of a ball of the chart with a smooth solenoidal field is
bounded by the norm of `L³`, hence by the geometric mean of the norms of `H` and `V`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

theorem chartSource_hat_add (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (u v : VF M) (y : E) :
    hat ℓ Φ G (u + v) y = hat ℓ Φ G u y + hat ℓ Φ G v y := by
  have h1 : chartPull Φ (u + v) y = chartPull Φ u y + chartPull Φ v y :=
    map_add (mfderiv (𝓡 3) (𝓡 3) Φ y).inverse (u (Φ y)) (v (Φ y))
  rw [hat, h1, smul_add, hat, hat]

theorem chartSource_hat_smul (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (r : ℝ) (u : VF M) (y : E) :
    hat ℓ Φ G (r • u) y = r • hat ℓ Φ G u y := by
  have h1 : chartPull Φ (r • u) y = r • chartPull Φ u y :=
    map_smul (mfderiv (𝓡 3) (𝓡 3) Φ y).inverse r (u (Φ y))
  rw [hat, h1, smul_comm, hat]

theorem chartSource_holder_three : ENNReal.HolderTriple (3 / 2) 3 1 := ⟨by
  rw [ENNReal.inv_div (by simp) (by simp), inv_one]
  refine (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.div_eq_top_iff]) (by simp)).1 ?_
  rw [ENNReal.toReal_add (by simp [ENNReal.div_eq_top_iff]) (by simp), ENNReal.toReal_div]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num⟩

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable (𝓜 : EnergyModel M) {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V}

/-- The response to a functional that is bounded by the geometric mean of the two norms. -/
theorem chartSource_D_bound (hS : IsHeat 𝓜 S D) {q : 𝓜.V} {K : ℝ} (hK : 0 ≤ K)
    (hq : ∀ x, ⟪q, x⟫_ℝ ≤ K * √(‖𝓜.j x‖ * ‖x‖)) {t : ℝ} (ht : 0 < t) :
    ‖D t q‖ ≤ K * t ^ (-(3 / 4) : ℝ) := by
  set y := D t q with hy
  have h1 : ‖𝓜.j (D t y)‖ * ‖D t y‖ ≤ (t ^ (-(3 / 4) : ℝ) * ‖y‖) ^ 2 := by
    have h2 := (𝓜.j ∘L D t).le_of_opNorm_le (hS.jD_norm t ht) y
    have h3 := (D t).le_of_opNorm_le (hS.D_norm t ht) y
    have h4 : (t ^ (-(3 / 4) : ℝ)) ^ 2 = t ^ (-(1 / 2) : ℝ) * t⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg_one, ← Real.rpow_add ht]
      norm_num
    rw [mul_pow, h4]
    calc _ ≤ (t ^ (-(1 / 2) : ℝ) * ‖y‖) * (t⁻¹ * ‖y‖) := by gcongr; exact h2
      _ = _ := by ring
  have h5 : ‖y‖ * ‖y‖ ≤ (K * t ^ (-(3 / 4) : ℝ)) * ‖y‖ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    calc ⟪y, y⟫_ℝ = ⟪q, D t y⟫_ℝ := hS.D_symm t ht _ _
      _ ≤ K * √(‖𝓜.j (D t y)‖ * ‖D t y‖) := hq _
      _ ≤ K * (t ^ (-(3 / 4) : ℝ) * ‖y‖) := by
          gcongr
          exact Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
      _ = _ := by ring
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h5 h0

/-- Hölder's inequality for the pairing of a source with a smooth solenoidal field. -/
theorem chartSource_pair : ∃ C : ℝ, 0 < C ∧ ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M)
    (G : E → E →L[ℝ] E) (R : ℝ), IsScaledChart p ℓ ρ A Φ G → R ≤ ρ →
    ∀ (f : Flat.L32) (φ : Sol M),
      Integrable (fun y => ⟪f y, hat ℓ Φ G φ.1 y⟫_ℝ) ((volume : Measure E).restrict (ball 0 R)) ∧
      |∫ y in ball 0 R, ⟪f y, hat ℓ Φ G φ.1 y⟫_ℝ|
        ≤ C * ℓ ^ (-(1 / 2) : ℝ) * ‖f‖ * √(‖𝓜.j (𝓜.toV φ)‖ * ‖𝓜.toV φ‖) := by
  obtain ⟨C, hC, h3⟩ := lq_three (M := M)
  refine ⟨4 * C, by positivity, fun p ℓ ρ A Φ G R h hR f φ => ?_⟩
  have hℓ := h.scale_pos
  have b1 := h3 φ.1 φ.2.1
  rw [model_full φ.2.1 φ.2.2, model_l2Sq φ.2.1, model_norm_toH 𝓜, model_norm_toV 𝓜,
    ← 𝓜.j_toV] at b1
  set μ := (volume : Measure E).restrict (ball 0 R) with hμ
  set X := √(‖𝓜.j (𝓜.toV φ)‖ * ‖𝓜.toV φ‖) with hX
  have hf : AEStronglyMeasurable f μ := (Lp.aestronglyMeasurable f).restrict
  have b3 : AEStronglyMeasurable (fun y => ⟪f y, hat ℓ Φ G φ.1 y⟫_ℝ) μ :=
    hf.inner (chartSource_hat_meas h hR φ.2.1)
  have b2 : ∫⁻ y, ‖⟪f y, hat ℓ Φ G φ.1 y⟫_ℝ‖ₑ ∂μ
      ≤ ENNReal.ofReal (4 * C * ℓ ^ (-(1 / 2) : ℝ) * ‖f‖ * X) := by
    have := chartSource_holder_three
    rw [← eLpNorm_one_eq_lintegral_eNorm b3]
    refine (eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos (p := 3 / 2) (q := 3)
      (fun v w : E => ⟪v, w⟫_ℝ) 1 continuous_inner (ae_of_all _ fun y => ?_) one_pos).trans ?_
    · rw [one_mul]
      exact NNReal.coe_le_coe.1 (norm_inner_le_norm (𝕜 := ℝ) _ _)
    · rw [ENNReal.coe_one, one_mul]
      calc _ ≤ ENNReal.ofReal ‖f‖
            * (ENNReal.ofReal (4 * ℓ ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (C * X)) := by
            refine mul_le_mul' ?_
              ((chartSource_hat_three h hR φ.2.1).trans (mul_le_mul_right b1 _))
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
            exact eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (norm_nonneg _)]
            congr 1
            ring
  refine ⟨⟨b3, b2.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.norm_eq_abs, ofReal_norm]
  exact (eNorm_integral_le_lintegral_eNorm _).trans b2

/-- The functional of a source, with the bound of its response in time. -/
theorem chartSource_exists_tau (hS : IsHeat 𝓜 S D) : ∃ C : ℝ, 0 < C ∧ ∀ (p : M) (ℓ ρ A : ℝ)
    (Φ : E → M) (G : E → E →L[ℝ] E) (R : ℝ), IsScaledChart p ℓ ρ A Φ G → 0 < R → R ≤ ρ →
    ∃ τ : Flat.L32 →L[ℝ] 𝓜.V, (∀ (f : Flat.L32) (φ : Sol M),
        ⟪τ f, 𝓜.toV φ⟫_ℝ = ∫ y in ball 0 R, ⟪f y, hat ℓ Φ G φ.1 y⟫_ℝ) ∧
      ∀ t, 0 < t → ∀ f, ‖ℓ ^ 2 • D (ℓ ^ 2 * t) (τ f)‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖f‖ := by
  obtain ⟨C, hC, hp⟩ := chartSource_pair 𝓜
  refine ⟨C, hC, fun p ℓ ρ A Φ G R h _ hRρ => ?_⟩
  have hℓ := h.scale_pos
  have hpf := hp p ℓ ρ A Φ G R h hRρ
  set K := C * ℓ ^ (-(1 / 2) : ℝ) with hK
  have hK0 : 0 < K := by positivity
  have hq : ∀ f : Flat.L32, ∃ q : 𝓜.V, ‖q‖ ≤ K * ‖f‖ ∧
      ∀ φ : Sol M, ⟪q, 𝓜.toV φ⟫_ℝ = ∫ y in ball 0 R, ⟪f y, hat ℓ Φ G φ.1 y⟫_ℝ := by
    intro f
    refine model_riesz 𝓜.dense_toV
      { toFun := fun φ : Sol M => ∫ y in ball 0 R, ⟪f y, hat ℓ Φ G φ.1 y⟫_ℝ
        map_add' := fun φ ψ => ?_
        map_smul' := fun r φ => ?_ } (by positivity) fun φ => (hpf f φ).2.trans ?_
    · rw [← integral_add (hpf f φ).1 (hpf f ψ).1]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change ⟪f y, hat ℓ Φ G (φ.1 + ψ.1) y⟫_ℝ = _
      rw [chartSource_hat_add, inner_add_right]
    · rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change ⟪f y, hat ℓ Φ G (r • φ.1) y⟫_ℝ = _
      rw [chartSource_hat_smul, real_inner_smul_right]
    · gcongr
      rw [Real.sqrt_le_left (norm_nonneg _), sq]
      gcongr
      exact model_j_norm 𝓜 _
  choose q hqn hqi using hq
  have hext : ∀ x y : 𝓜.V, (∀ φ, ⟪x, 𝓜.toV φ⟫_ℝ = ⟪y, 𝓜.toV φ⟫_ℝ) → x = y := fun x y h =>
    𝓜.dense_toV.eq_of_inner_left (𝕜 := ℝ) h
  let τ : Flat.L32 →L[ℝ] 𝓜.V := LinearMap.mkContinuous
    { toFun := q
      map_add' := fun f g => hext _ _ fun φ => by
        rw [inner_add_left, hqi, hqi, hqi, ← integral_add (hpf f φ).1 (hpf g φ).1]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f g)] with y hy
        rw [hy, Pi.add_apply, inner_add_left]
      map_smul' := fun r f => hext _ _ fun φ => by
        rw [RingHom.id_apply, real_inner_smul_left, hqi, hqi, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul r f)] with y hy
        rw [hy, Pi.smul_apply, real_inner_smul_left] } K hqn
  refine ⟨τ, hqi, fun t ht f => ?_⟩
  have h1 : ∀ x, ⟪τ f, x⟫_ℝ ≤ K * ‖f‖ * √(‖𝓜.j x‖ * ‖x‖) := fun x => by
    refine 𝓜.dense_toV.induction_on (p := fun x => ⟪τ f, x⟫_ℝ ≤ K * ‖f‖ * √(‖𝓜.j x‖ * ‖x‖)) x
      (isClosed_le (by fun_prop) (by fun_prop)) fun φ => ?_
    exact (hqi f φ).trans_le ((le_abs_self _).trans (hpf f φ).2)
  have h2 := chartSource_D_bound 𝓜 hS (by positivity) h1 (t := ℓ ^ 2 * t) (by positivity)
  have h3 : (ℓ ^ 2 * t) ^ (-(3 / 4) : ℝ) = ℓ ^ (-(3 / 2) : ℝ) * t ^ (-(3 / 4) : ℝ) := by
    rw [Real.mul_rpow (by positivity) ht.le, ← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]
    norm_num
  have h4 : ℓ ^ 2 * (ℓ ^ (-(1 / 2) : ℝ) * ℓ ^ (-(3 / 2) : ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hℓ, ← Real.rpow_add hℓ]
    norm_num
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ ℓ ^ 2 * (K * ‖f‖ * (ℓ ^ 2 * t) ^ (-(3 / 4) : ℝ)) := by gcongr
    _ = (ℓ ^ 2 * (ℓ ^ (-(1 / 2) : ℝ) * ℓ ^ (-(3 / 2) : ℝ)))
          * (C * t ^ (-(3 / 4) : ℝ) * ‖f‖) := by rw [h3, hK]; ring
    _ = _ := by rw [h4, one_mul]

end ClosedNS
