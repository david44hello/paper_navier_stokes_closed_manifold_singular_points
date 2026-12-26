-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelChart
public import ClosedNS.LevelSource

/-!
# Real-valued Sobolev norms of fields with compact support

The norms of integer order are finite on smooth functions with compact support, so that estimates
between them can be written with real numbers.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

open Flat (levelChart_Dom levelChart_T sobE)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}

theorem interior_compact (hK : IsCompact K) {f : E → F} (hf : f ∈ levelChart_T K F) :
    HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hf.2

theorem interior_sobE_fin (hK : IsCompact K) (m : ℕ) {f : E → F} (hf : f ∈ levelChart_T K F) :
    sobE m f ≠ ⊤ := by
  refine ENNReal.sum_ne_top.2 fun k _ => ?_
  exact ((Flat.levelChart_continuous_iter hf.1 k).memLp_of_hasCompactSupport
    ((interior_compact hK hf).iteratedFDeriv k)).eLpNorm_ne_top

theorem interior_eLp_fin (hK : IsCompact K) (q : ℝ≥0∞) {f : E → F} (hf : f ∈ levelChart_T K F) :
    eLpNorm f q volume ≠ ⊤ :=
  (hf.1.continuous.memLp_of_hasCompactSupport (interior_compact hK hf)).eLpNorm_ne_top

theorem interior_dom_real {ι : Type*} {s : Set ι} {X Y : ι → ℝ≥0∞} (h : levelChart_Dom s X Y)
    (hY : ∀ i ∈ s, Y i ≠ ⊤) : ∃ C : ℝ, 0 < C ∧ ∀ i ∈ s, (X i).toReal ≤ C * (Y i).toReal := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 1, by positivity, fun i hi => ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (hY i hi)) (hC i hi)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)

omit [NormedSpace ℝ F] in
theorem interior_sq_eq {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫ y, ‖f y‖ ^ 2 = (eLpNorm f 2 volume).toReal ^ 2 := by
  have h1 := (hf.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure E))
    hc).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have h0 : 0 ≤ ∫ y, ‖f y‖ ^ 2 := integral_nonneg fun y => by positivity
  have h2 : eLpNorm f 2 (volume : Measure E) = ENNReal.ofReal (√(∫ y, ‖f y‖ ^ 2)) := by
    rw [h1, Real.sqrt_eq_rpow]
    norm_num
  rw [h2, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt h0]

omit [NormedSpace ℝ F] in
theorem interior_eLp_le {f : E → F} (hf : Continuous f) {B : ℝ}
    (h : ∫⁻ y, ‖f y‖ₑ ^ 2 ≤ ENNReal.ofReal B) : (eLpNorm f 2 volume).toReal ≤ √B := by
  have h1 := levelChart_eLpNorm_le (C := 1) (N := ENNReal.ofReal (√B))
    (Flat.levelChart_meas hf) (h.trans ?_)
  · refine (ENNReal.toReal_mono (by simp) h1).trans (le_of_eq ?_)
    simp [Real.sqrt_nonneg]
  · rw [ENNReal.coe_one, one_pow, one_mul, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total 0 B with h0 | h0
    · rw [Real.sq_sqrt h0]
    · exact h0.trans (sq_nonneg _)

/-- A product of a factor in the third and one in the sixth power. -/
theorem interior_product {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L : F₁ →L[ℝ] F₂ →L[ℝ] F) : ∃ C : ℝ, 0 < C ∧ ∀ (f : E → F₁) (g : E → F₂), ContDiff ℝ ∞ f →
      HasCompactSupport f → ContDiff ℝ ∞ g →
      eLpNorm (fun y => L (f y) (g y)) 2 volume ≤ ENNReal.ofReal C *
        (sobE 0 f ^ (1 / 2 : ℝ) * sobE 1 f ^ (1 / 2 : ℝ)) * eLpNorm g 6 volume := by
  obtain ⟨C₁, h1, H1⟩ := levelSource_six (F := F₁)
  refine ⟨(‖L‖ + 1) * C₁ ^ (1 / 2 : ℝ), by positivity, fun f g hf hfc hg => ?_⟩
  have : ENNReal.HolderTriple 3 6 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  have h3 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 3) (q := 6) (r := 2) (μ := volume)
    (f := f) (g := g) (fun v w => L v w) (‖L‖₊ + 1) (by fun_prop) hf.continuous.aestronglyMeasurable
    hg.continuous.aestronglyMeasurable (Eventually.of_forall fun y => by
      refine (L.le_opNorm₂ (f y) (g y)).trans ?_
      push_cast
      gcongr
      linarith)
  refine h3.trans ?_
  have e1 := levelSource_three hf.continuous
  have e2 := (H1 f hf hfc).trans
    (mul_le_mul_right (levelSource_eLpNorm_fderiv_le_sobE (m := 0) hf) _)
  have e4 := levelSource_eLpNorm_le_sobE (m := 0) hf.continuous
  calc _ ≤ ((‖L‖₊ + 1 : ℝ≥0) : ℝ≥0∞) * (sobE 0 f ^ (1 / 2 : ℝ)
        * (ENNReal.ofReal C₁ * sobE 1 f) ^ (1 / 2 : ℝ)) * eLpNorm g 6 volume := by
        gcongr
        refine e1.trans ?_
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_pos h1,
          ENNReal.ofReal_mul (by positivity),
          show ENNReal.ofReal (‖L‖ + 1) = ((‖L‖₊ + 1 : ℝ≥0) : ℝ≥0∞) by
            rw [← ENNReal.ofReal_coe_nnreal]; rfl]
        ring

/-- The same estimate for real numbers, squared. -/
theorem interior_product_real {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L : F₁ →L[ℝ] F₂ →L[ℝ] F) (hK : IsCompact K) : ∃ C : ℝ, 0 < C ∧ ∀ f ∈ levelChart_T K F₁,
      ∀ g ∈ levelChart_T K F₂, (eLpNorm (fun y => L (f y) (g y)) 2 volume).toReal ^ 2
        ≤ C * ((sobE 0 f).toReal * (sobE 1 f).toReal) * (eLpNorm g 6 volume).toReal ^ 2 := by
  obtain ⟨C, hC, H⟩ := interior_product L
  refine ⟨C ^ 2, by positivity, fun f hf g hg => ?_⟩
  have h0 := interior_sobE_fin hK 0 hf
  have h1 := interior_sobE_fin hK 1 hf
  have h2 := interior_eLp_fin hK 6 hg
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h0)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h1))) h2)
    (H f g hf.1 (interior_compact hK hf) hg.1)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h3
  have h4 := pow_le_pow_left₀ ENNReal.toReal_nonneg h3 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
    Real.sq_sqrt ENNReal.toReal_nonneg] at h4
  exact h4

end ClosedNS
