-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defs

/-!
# The bound of the maximum by the norm of order two

The Fourier inversion formula, the Cauchy-Schwarz inequality with the weight `(1 + |ξ|²)⁻¹`,
which is square integrable on three-space, and Plancherel's theorem.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric FourierTransform
open scoped ContDiff ENNReal NNReal SchwartzMap Laplacian

noncomputable section

namespace ClosedNS.Flat

/-- The weight of the Cauchy-Schwarz inequality. -/
def sobNorm_weight (x : E) : ℝ := (1 + ‖x‖ ^ 2)⁻¹

theorem sobNorm_weight_continuous : Continuous sobNorm_weight :=
  Continuous.inv₀ (by fun_prop) fun x => by positivity

theorem sobNorm_weight_memLp : MemLp sobNorm_weight 2 (volume : Measure E) := by
  rw [memLp_two_iff_integrable_sq sobNorm_weight_continuous.aestronglyMeasurable]
  have h := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  have h0 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  change (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2) = ((1 + ‖x‖ ^ 2)⁻¹) ^ 2
  rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h0.le, Real.rpow_natCast,
    inv_pow]

/-- The transform of `h - (2π)⁻² Δ h` is `(1 + |ξ|²)` times the transform of `h`. -/
theorem sobNorm_fourier_lap (h : 𝓢(E, ℂ)) (x : E) :
    𝓕 h x = sobNorm_weight x • 𝓕 (h - ((2 * Real.pi) ^ 2)⁻¹ • Δ h) x := by
  have hpi : ((2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : 𝓕 (Δ h) x = (-(2 * Real.pi) ^ 2 * ‖x‖ ^ 2 : ℝ) • 𝓕 h x := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, SchwartzMap.fourierMultiplierCLM_apply]
    have hg : (fun x : E => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
    rw [FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq]
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, smul_smul]
  have h2 : 𝓕 (h - ((2 * Real.pi) ^ 2)⁻¹ • Δ h) x = (1 + ‖x‖ ^ 2 : ℝ) • 𝓕 h x := by
    rw [sub_eq_add_neg, FourierTransform.fourier_add, ← neg_smul, FourierTransform.fourier_smul]
    rw [add_apply, smul_apply, h1, smul_smul, add_smul, one_smul]
    congr 2
    field_simp
  have h0 : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [h2, smul_smul, sobNorm_weight, inv_mul_cancel₀ h0, one_smul]

theorem sobNorm_plancherel (u : 𝓢(E, ℂ)) :
    eLpNorm (𝓕 u : 𝓢(E, ℂ)) 2 (volume : Measure E) = eLpNorm u 2 volume := by
  have h := SchwartzMap.norm_fourier_toL2_eq u
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h
  exact (ENNReal.toReal_eq_toReal_iff' ((𝓕 u : 𝓢(E, ℂ)).memLp 2 two_ne_zero).eLpNorm_ne_top
    (u.memLp 2 two_ne_zero).eLpNorm_ne_top).1 h

/-- The bound for Schwartz functions with complex values. -/
theorem sobNorm_sup_schwartz : ∃ C : ℝ≥0, ∀ (h : 𝓢(E, ℂ)) (y : E),
    ‖h y‖ₑ ≤ C * (eLpNorm h 2 volume + eLpNorm (Δ h : 𝓢(E, ℂ)) 2 volume) := by
  set K : ℝ≥0 := (eLpNorm sobNorm_weight 2 (volume : Measure E)).toNNReal
  have hK : (K : ℝ≥0∞) = eLpNorm sobNorm_weight 2 (volume : Measure E) :=
    ENNReal.coe_toNNReal sobNorm_weight_memLp.eLpNorm_ne_top
  set c : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  refine ⟨K * (1 + ‖c‖₊), fun h y => ?_⟩
  set u : 𝓢(E, ℂ) := h - c • Δ h with hu
  have h1 : ‖h y‖ₑ ≤ eLpNorm (𝓕 h : 𝓢(E, ℂ)) 1 (volume : Measure E) := by
    have h2 := SchwartzMap.norm_fourierInv_apply_le_toLp_one (𝓕 h) y
    rw [FourierTransform.fourierInv_fourier_eq, SchwartzMap.norm_toLp] at h2
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_of_le_toReal h2
  have h3 : ⇑(𝓕 h : 𝓢(E, ℂ)) = sobNorm_weight • ⇑(𝓕 u : 𝓢(E, ℂ)) :=
    funext fun x => sobNorm_fourier_lap h x
  have h4 : eLpNorm (𝓕 h : 𝓢(E, ℂ)) 1 (volume : Measure E) ≤ K * eLpNorm u 2 volume := by
    rw [h3, hK, ← sobNorm_plancherel u]
    exact eLpNorm_smul_le_mul_eLpNorm sobNorm_weight_continuous.aestronglyMeasurable
      (𝓕 u : 𝓢(E, ℂ)).continuous.aestronglyMeasurable
  have h5 : eLpNorm u 2 (volume : Measure E)
      ≤ eLpNorm h 2 volume + ‖c‖₊ * eLpNorm (Δ h : 𝓢(E, ℂ)) 2 volume := by
    have h6 : ⇑u = ⇑h - c • ⇑(Δ h : 𝓢(E, ℂ)) := rfl
    rw [h6]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl ?_)
    exact eLpNorm_const_smul_le
  refine h1.trans (h4.trans ?_)
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  refine h5.trans ?_
  rw [ENNReal.coe_add, ENNReal.coe_one, mul_add]
  gcongr
  · exact le_mul_of_one_le_left zero_le (le_add_of_nonneg_right zero_le)
  · exact le_add_of_nonneg_left zero_le

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bound of the maximum for smooth functions with compact support. -/
theorem sobNorm_sup : ∃ C : ℝ≥0, ∀ g : E → F, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ y,
    ‖g y‖ₑ ≤ C * (eLpNorm g 2 volume + eLpNorm (iteratedFDeriv ℝ 2 g) 2 volume) := by
  obtain ⟨C, hC⟩ := sobNorm_sup_schwartz
  refine ⟨C * 3, fun g hg hc y => ?_⟩
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_dual_vector'' ℝ (g y)
  set L : F →L[ℝ] ℂ := Complex.ofRealCLM ∘L ψ
  have hL : ‖L‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    exact hψ1
  have hLg : ContDiff ℝ ∞ (L ∘ g) := L.contDiff.comp hg
  have hLc : HasCompactSupport (L ∘ g) := hc.comp_left (map_zero L)
  have h1 := hC (hLc.toSchwartzMap hLg) y
  have h2 : ‖g y‖ₑ = ‖(hLc.toSchwartzMap hLg) y‖ₑ := by
    have h3 : (hLc.toSchwartzMap hLg) y = ((‖g y‖ : ℝ) : ℂ) := by
      simp [L, hψ2]
    rw [h3, ← ofReal_norm, ← ofReal_norm, Complex.norm_real, norm_norm]
  rw [h2]
  refine h1.trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  have h4 : eLpNorm (hLc.toSchwartzMap hLg) 2 (volume : Measure E) ≤ eLpNorm g 2 volume := by
    refine eLpNorm_mono (hLc.toSchwartzMap hLg).continuous.aestronglyMeasurable fun x => ?_
    exact (L.le_opNorm (g x)).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have h5 : eLpNorm (Δ (hLc.toSchwartzMap hLg) : 𝓢(E, ℂ)) 2 (volume : Measure E)
      ≤ (3 : ℝ≥0) * eLpNorm (iteratedFDeriv ℝ 2 g) 2 volume := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (Δ (hLc.toSchwartzMap hLg) : 𝓢(E, ℂ)).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => ?_) 2
    rw [SchwartzMap.laplacian_apply,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin 3) ℝ)]
    have h6 : ∀ i : Fin 3, ‖iteratedFDeriv ℝ 2 (L ∘ g) x
        ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i]‖
          ≤ ‖iteratedFDeriv ℝ 2 g x‖ := fun i => by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have h7 := L.norm_iteratedFDeriv_comp_left (n := 2) (x := x) hg.contDiffAt
        (by simp)
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        OrthonormalBasis.norm_eq_one, mul_one]
      exact h7.trans (mul_le_of_le_one_left (norm_nonneg _) hL)
    rw [← NNReal.coe_le_coe]
    refine (norm_sum_le_of_le _ fun i _ => h6 i).trans ?_
    simp
  refine (add_le_add h4 h5).trans ?_
  rw [mul_add]
  gcongr
  exact le_mul_of_one_le_left zero_le (by norm_num)

end ClosedNS.Flat
