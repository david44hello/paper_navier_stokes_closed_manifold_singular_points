-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Model
public import ClosedNS.Flat.Pieces

/-!
# Norms of a field in a chart

The norms of `L³` and `L⁶` of `hat u` in a ball of the chart, with the power of the scale, and the
norm of `L²` of its derivative. The Sobolev inequality in three-space for fields with compact
support.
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

section Hat

variable {p : M} {ℓ ρ A R : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem chartSource_hat_meas (h : IsScaledChart p ℓ ρ A Φ G) (hR : R ≤ ρ) {u : VF M}
    (hu : IsSmooth u) :
    AEStronglyMeasurable (hat ℓ Φ G u) ((volume : Measure E).restrict (ball 0 R)) :=
  ((chart_hat_smooth h hu).continuousOn.mono (ball_subset_ball hR)).aestronglyMeasurable
    measurableSet_ball

theorem chartSource_grad_meas (h : IsScaledChart p ℓ ρ A Φ G) (hR : R ≤ ρ) {u : VF M}
    (hu : IsSmooth u) :
    AEStronglyMeasurable (Flat.grad (hat ℓ Φ G u)) ((volume : Measure E).restrict (ball 0 R)) := by
  have h1 : ContinuousOn (fderiv ℝ (hat ℓ Φ G u)) (ball 0 ρ) :=
    (chart_hat_smooth h hu).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have h2 : ContinuousOn (Flat.grad (hat ℓ Φ G u)) (ball 0 ρ) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn
      (continuousOn_pi.2 fun i => h1.clm_apply continuousOn_const)
  exact (h2.mono (ball_subset_ball hR)).aestronglyMeasurable measurableSet_ball

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The norm of `hat u` for an integer exponent. -/
theorem chartSource_hat_nat (h : IsScaledChart p ℓ ρ A Φ G) (hR : R ≤ ρ) {u : VF M}
    (hu : IsSmooth u) {n : ℕ} (hn : n ≠ 0) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : √(6 * ℓ) ^ n * (2 * ℓ⁻¹ ^ 3) ≤ K ^ n) :
    eLpNorm (hat ℓ Φ G u) n ((volume : Measure E).restrict (ball 0 R))
      ≤ ENNReal.ofReal K * lqNorm n u := by
  have hℓ := h.scale_pos
  have hs : ball (0 : E) R ⊆ ball 0 ρ := ball_subset_ball hR
  have hm : Measurable fun x => ‖u x‖ₑ ^ n := (sobolev_enorm_continuous hu).measurable.pow_const n
  have h1 : ∀ y ∈ ball (0 : E) R, ‖hat ℓ Φ G u y‖ₑ ^ n
      ≤ ENNReal.ofReal (√(6 * ℓ) ^ n) * ‖u (Φ y)‖ₑ ^ n := by
    intro y hy
    have h2 : ‖hat ℓ Φ G u y‖ ≤ √(6 * ℓ) * ‖u (Φ y)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (u (Φ y))), ← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (sobolev_hat_le h u (hs hy)).1
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h2 n)
  have h3 : ∫⁻ y in ball 0 R, ‖hat ℓ Φ G u y‖ₑ ^ n
      ≤ ENNReal.ofReal K ^ n * ∫⁻ x, ‖u x‖ₑ ^ n ∂(vol M) := by
    calc _ ≤ ∫⁻ y in ball 0 R, ENNReal.ofReal (√(6 * ℓ) ^ n) * ‖u (Φ y)‖ₑ ^ n :=
          setLIntegral_mono' measurableSet_ball h1
      _ = ENNReal.ofReal (√(6 * ℓ) ^ n) * ∫⁻ y in ball 0 R, ‖u (Φ y)‖ₑ ^ n :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (√(6 * ℓ) ^ n)
            * (ENNReal.ofReal (2 * ℓ⁻¹ ^ 3) * ∫⁻ x, ‖u x‖ₑ ^ n ∂(vol M)) :=
          mul_le_mul_right (sobolev_lintegral_le h measurableSet_ball hs hm) _
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hK0]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hK) _
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)
    (chartSource_hat_meas h hR hu), lqNorm, ENNReal.toReal_natCast]
  simp only [ENNReal.rpow_natCast]
  refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    mul_one_div_cancel hn0, ENNReal.rpow_one]

/-- The norm of `L⁶` does not change with the scale. -/
theorem chartSource_hat_six (h : IsScaledChart p ℓ ρ A Φ G) (hR : R ≤ ρ) {u : VF M}
    (hu : IsSmooth u) : eLpNorm (hat ℓ Φ G u) 6 ((volume : Measure E).restrict (ball 0 R))
      ≤ ENNReal.ofReal 4 * lqNorm 6 u := by
  have hℓ := h.scale_pos
  have h1 := chartSource_hat_nat h hR hu (n := 6) (by norm_num) (K := 4) (by norm_num) (by
    have h2 : √(6 * ℓ) ^ 6 = (6 * ℓ) ^ 3 := by
      rw [show 6 = 2 * 3 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
    rw [h2]
    calc (6 * ℓ) ^ 3 * (2 * ℓ⁻¹ ^ 3) = 432 := by field_simp; norm_num
      _ ≤ 4 ^ 6 := by norm_num)
  simpa using h1

/-- The norm of `L³` has the factor `ℓ^(-1/2)`. -/
theorem chartSource_hat_three (h : IsScaledChart p ℓ ρ A Φ G) (hR : R ≤ ρ) {u : VF M}
    (hu : IsSmooth u) : eLpNorm (hat ℓ Φ G u) 3 ((volume : Measure E).restrict (ball 0 R))
      ≤ ENNReal.ofReal (4 * ℓ ^ (-(1 / 2) : ℝ)) * lqNorm 3 u := by
  have hℓ := h.scale_pos
  have h1 := chartSource_hat_nat h hR hu (n := 3) (by norm_num) (K := 4 * ℓ ^ (-(1 / 2) : ℝ))
    (by positivity) (by
      have h2 : ℓ ^ (-(1 / 2) : ℝ) = (√ℓ)⁻¹ := by
        rw [Real.rpow_neg hℓ.le, Real.sqrt_eq_rpow]
      have h3 : √6 ≤ 5 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have h4 : √6 ^ 3 ≤ (5 / 2) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 3
      have h5 : 0 < √ℓ := Real.sqrt_pos.2 hℓ
      rw [h2, Real.sqrt_mul (by norm_num)]
      nth_rewrite 2 [← Real.sq_sqrt hℓ.le]
      calc (√6 * √ℓ) ^ 3 * (2 * (√ℓ ^ 2)⁻¹ ^ 3) = √6 ^ 3 * (2 * (√ℓ)⁻¹ ^ 3) := by field_simp
        _ ≤ (5 / 2) ^ 3 * (2 * (√ℓ)⁻¹ ^ 3) := by gcongr
        _ ≤ 4 ^ 3 * (√ℓ)⁻¹ ^ 3 := by
            have h6 : 0 ≤ (√ℓ)⁻¹ ^ 3 := by positivity
            linarith
        _ = _ := by ring)
  simpa using h1

end Hat

section FlatPart

theorem chartSource_gradNorm_eq {a : E → E} (ha : ContDiff ℝ ∞ a) :
    Flat.gradNorm a = eLpNorm (Flat.grad a) 2 (volume : Measure E) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Flat.flow_continuous_grad ha).aestronglyMeasurable, Flat.gradNorm, ENNReal.toReal_ofNat]
  simp only [ENNReal.rpow_ofNat]

/-- The Sobolev inequality in three-space. -/
theorem chartSource_sobolev : ∃ C : ℝ≥0, ∀ a : E → E, ContDiff ℝ ∞ a → HasCompactSupport a →
    eLpNorm a 6 (volume : Measure E) ≤ C * Flat.gradNorm a := by
  set C₀ : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) ((2 : ℝ≥0) : ℝ)
  refine ⟨C₀ * 3, fun a ha hc => ?_⟩
  have hfin : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have h1 := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure E) (u := a)
    (ha.of_le (by simp)) hc (p := 2) (p' := 6) (by norm_num)
    (by rw [hfin]; norm_num) (by rw [hfin]; norm_num)
  have h2 : eLpNorm (fderiv ℝ a) 2 (volume : Measure E)
      ≤ (3 : ℝ≥0) * eLpNorm (Flat.grad a) 2 volume :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (ha.continuous_fderiv (by simp)).aestronglyMeasurable
      (ae_of_all _ fun x => Flat.flow_norm_fderiv_le a x) 2
  refine h1.trans ?_
  rw [chartSource_gradNorm_eq ha, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right h2 _

/-- The constant that compares the norms of `L²` and `L⁶` in a ball. -/
def chartSource_V : ℝ := ((volume : Measure E) (ball 0 1)).toReal ^ (1 / 3 : ℝ)

theorem chartSource_V_nonneg : 0 ≤ chartSource_V := Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- In a ball of radius `R` the norm of `L²` is at most `R` times the norm of `L⁶`. -/
theorem chartSource_two_six {F : Type*} [NormedAddCommGroup F] {R c : ℝ} (hR : 0 < R)
    (hc : 0 ≤ c) (hcR : c * R ≤ 1) {v : E → F}
    (hv : AEStronglyMeasurable v ((volume : Measure E).restrict (ball 0 R))) :
    ENNReal.ofReal c * eLpNorm v 2 ((volume : Measure E).restrict (ball 0 R))
      ≤ ENNReal.ofReal chartSource_V * eLpNorm v 6 ((volume : Measure E).restrict (ball 0 R)) := by
  have hfin : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hb : (volume : Measure E) (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 6) (by norm_num) hv
  have h2 : (volume : Measure E) (ball 0 R) ^ (1 / (2 : ℝ) - 1 / 6)
      = ENNReal.ofReal R * ENNReal.ofReal chartSource_V := by
    have h3 : (1 / (2 : ℝ) - 1 / 6) = 1 / 3 := by norm_num
    rw [Measure.addHaar_ball _ _ hR.le, hfin, h3, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le, chartSource_V, ← ENNReal.ofReal_rpow_of_nonneg
      ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hb]
    norm_num
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, h2] at h1
  calc _ ≤ ENNReal.ofReal c * (eLpNorm v 6 ((volume : Measure E).restrict (ball 0 R))
        * (ENNReal.ofReal R * ENNReal.ofReal chartSource_V)) := mul_le_mul_right h1 _
    _ = ENNReal.ofReal (c * R) * (ENNReal.ofReal chartSource_V
        * eLpNorm v 6 ((volume : Measure E).restrict (ball 0 R))) := by
        rw [ENNReal.ofReal_mul hc]
        ring
    _ ≤ 1 * _ := mul_le_mul_left (ENNReal.ofReal_le_one.2 hcR) _
    _ = _ := one_mul _

end FlatPart

section Grad

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The norms of `hat u` and of its derivative are controlled by the energy. -/
theorem chartSource_hat_energy : ∃ C : ℝ, 0 < C ∧ ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M)
    (G : E → E →L[ℝ] E) (R : ℝ), IsScaledChart p ℓ ρ A Φ G → 0 < R → R ≤ ρ → A * ℓ * R ≤ 1 →
    ∀ u : VF M, IsSmooth u →
      eLpNorm (hat ℓ Φ G u) 6 ((volume : Measure E).restrict (ball 0 R))
        ≤ ENNReal.ofReal (C * √(fullEnergy u)) ∧
      ENNReal.ofReal (A * ℓ) * eLpNorm (hat ℓ Φ G u) 2 ((volume : Measure E).restrict (ball 0 R))
        ≤ ENNReal.ofReal (C * √(fullEnergy u)) ∧
      eLpNorm (Flat.grad (hat ℓ Φ G u)) 2 ((volume : Measure E).restrict (ball 0 R))
        ≤ ENNReal.ofReal (C * √(fullEnergy u)) := by
  obtain ⟨C₁, hC₁, h1⟩ := chart_nablaSq (M := M)
  obtain ⟨C₂, hC₂, h2⟩ := gaffney (M := M)
  obtain ⟨C₃, hC₃, h3⟩ := sobolev_six (M := M)
  have hV := chartSource_V_nonneg
  set V := chartSource_V with hVdef
  set K : ℝ := √(2 * C₁ * C₂ + C₁ * (V * (4 * C₃)) ^ 2) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨4 * C₃ + V * (4 * C₃) + K, by positivity, fun p ℓ ρ A Φ G R h hR hRρ hAR u hu => ?_⟩
  have hℓ := h.scale_pos
  have hA := h.const_pos
  have hI : 0 ≤ fullEnergy u := integral_nonneg (sobolev_F_nonneg u)
  set N := √(fullEnergy u) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : fullEnergy u = N ^ 2 := (Real.sq_sqrt hI).symm
  set μ := (volume : Measure E).restrict (ball 0 R) with hμ
  have hm := chartSource_hat_meas h hRρ hu
  have a1 : eLpNorm (hat ℓ Φ G u) 6 μ ≤ ENNReal.ofReal (4 * C₃ * N) := by
    refine (chartSource_hat_six h hRρ hu).trans ?_
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right (h3 u hu) _
  have a2 : ENNReal.ofReal (A * ℓ) * eLpNorm (hat ℓ Φ G u) 2 μ
      ≤ ENNReal.ofReal (V * (4 * C₃) * N) := by
    refine (chartSource_two_six hR (by positivity) hAR hm).trans ?_
    rw [mul_assoc, ENNReal.ofReal_mul hV]
    exact mul_le_mul_right a1 _
  have hsq : ∀ {F : Type} [NormedAddCommGroup F] {v : E → F}, AEStronglyMeasurable v μ →
      eLpNorm v 2 μ ^ 2 = ∫⁻ y, ‖v y‖ₑ ^ 2 ∂μ := by
    intro F _ v hv
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hv,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have a3 : eLpNorm (Flat.grad (hat ℓ Φ G u)) 2 μ ≤ ENNReal.ofReal (K * N) := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, hsq (chartSource_grad_meas h hRρ hu)]
    have b1 : ∀ y ∈ ball (0 : E) R, ‖Flat.grad (hat ℓ Φ G u) y‖ₑ ^ 2
        ≤ ENNReal.ofReal (C₁ * ℓ ^ 3) * nablaSq u (Φ y)
          + ENNReal.ofReal (C₁ * (A * ℓ) ^ 2) * ‖hat ℓ Φ G u y‖ₑ ^ 2 := by
      intro y hy
      have b2 := (h1 p ℓ ρ A Φ G h u hu y (ball_subset_ball hRρ hy)).2
      rwa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        ENNReal.ofReal_mul (p := C₁ * (A * ℓ) ^ 2) (by positivity),
        ENNReal.ofReal_pow (norm_nonneg (hat ℓ Φ G u y)), ofReal_norm] at b2
    have b3 : ∫⁻ y, nablaSq u (Φ y) ∂μ ≤ ENNReal.ofReal (2 * ℓ⁻¹ ^ 3 * (C₂ * N ^ 2)) := by
      refine (sobolev_lintegral_le h measurableSet_ball (ball_subset_ball hRρ)
        (sobolev_nablaSq_continuous hu).measurable).trans ?_
      rw [ENNReal.ofReal_mul (p := 2 * ℓ⁻¹ ^ 3) (by positivity), ← hN2]
      exact mul_le_mul_right (h2 u hu) _
    calc _ ≤ ∫⁻ y, (ENNReal.ofReal (C₁ * ℓ ^ 3) * nablaSq u (Φ y)
          + ENNReal.ofReal (C₁ * (A * ℓ) ^ 2) * ‖hat ℓ Φ G u y‖ₑ ^ 2) ∂μ :=
          setLIntegral_mono' measurableSet_ball b1
      _ = ENNReal.ofReal (C₁ * ℓ ^ 3) * ∫⁻ y, nablaSq u (Φ y) ∂μ
          + ENNReal.ofReal (C₁ * (A * ℓ) ^ 2) * eLpNorm (hat ℓ Φ G u) 2 μ ^ 2 := by
          rw [lintegral_add_right' _ ((hm.eNorm.pow_const 2).const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsq hm]
      _ = ENNReal.ofReal (C₁ * ℓ ^ 3) * ∫⁻ y, nablaSq u (Φ y) ∂μ
          + ENNReal.ofReal C₁ * (ENNReal.ofReal (A * ℓ) * eLpNorm (hat ℓ Φ G u) 2 μ) ^ 2 := by
          have b4 : ENNReal.ofReal (C₁ * (A * ℓ) ^ 2)
              = ENNReal.ofReal C₁ * ENNReal.ofReal (A * ℓ) ^ 2 := by
            rw [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_pow (by positivity)]
          rw [b4, mul_pow, mul_assoc (ENNReal.ofReal C₁)]
      _ ≤ ENNReal.ofReal (C₁ * ℓ ^ 3) * ENNReal.ofReal (2 * ℓ⁻¹ ^ 3 * (C₂ * N ^ 2))
          + ENNReal.ofReal C₁ * ENNReal.ofReal (V * (4 * C₃) * N) ^ 2 := by gcongr
      _ = ENNReal.ofReal (K * N) ^ 2 := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          have b5 : K ^ 2 = 2 * C₁ * C₂ + C₁ * (V * (4 * C₃)) ^ 2 := Real.sq_sqrt (by positivity)
          rw [mul_pow K, b5]
          field_simp
  have c1 : 0 ≤ 4 * C₃ * N := by positivity
  have c2 : 0 ≤ V * (4 * C₃) * N := by positivity
  have c3 : 0 ≤ K * N := by positivity
  exact ⟨a1.trans (ENNReal.ofReal_le_ofReal (by linarith)),
    a2.trans (ENNReal.ofReal_le_ofReal (by linarith)),
    a3.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

end Grad

end ClosedNS
