-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelChart.FlatElliptic
public import ClosedNS.LevelSource.Parts
public import ClosedNS.Flat.Flow.Sobolev

/-!
# The inequalities of Gaffney and Sobolev in three-space

For a smooth field with compact support the square integral of the derivative is the sum of the
square integrals of the curl and of the divergence. The sixth power is controlled by the
derivative.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS

open Flat (E)

variable {w : E → E}

/-- The integral of a null form of two components is zero. -/
theorem sobolev_cross (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (i j a b : Fin 3) :
    Integrable (fun x => fderiv ℝ w x (Flat.ee i) a * fderiv ℝ w x (Flat.ee j) b
      - fderiv ℝ w x (Flat.ee j) a * fderiv ℝ w x (Flat.ee i) b) (volume : Measure E) ∧
    ∫ x, (fderiv ℝ w x (Flat.ee i) a * fderiv ℝ w x (Flat.ee j) b
      - fderiv ℝ w x (Flat.ee j) a * fderiv ℝ w x (Flat.ee i) b) = 0 := by
  have h1 := levelSource_parts_one hw (Flat.levelChart_pd_smooth j hw)
    (Flat.flow_compact_partial hc j) i a b
  have h2 := levelSource_parts_one hw (Flat.levelChart_pd_smooth i hw)
    (Flat.flow_compact_partial hc i) j a b
  have h3 : ∀ x, fderiv ℝ (Flat.levelChart_pd j w) x (Flat.ee i)
      = fderiv ℝ (Flat.levelChart_pd i w) x (Flat.ee j) :=
    fun x => congrFun (Flat.levelChart_pd_comm i j hw) x
  have h4 : (fun x => fderiv ℝ w x (Flat.ee i) a * fderiv ℝ w x (Flat.ee j) b
      - fderiv ℝ w x (Flat.ee j) a * fderiv ℝ w x (Flat.ee i) b)
      = fun x => (fderiv ℝ w x (Flat.ee i) a * Flat.levelChart_pd j w x b
          + w x a * fderiv ℝ (Flat.levelChart_pd j w) x (Flat.ee i) b)
        - (fderiv ℝ w x (Flat.ee j) a * Flat.levelChart_pd i w x b
          + w x a * fderiv ℝ (Flat.levelChart_pd i w) x (Flat.ee j) b) := by
    funext x
    rw [h3 x, Flat.levelChart_pd, Flat.levelChart_pd]
    ring
  rw [h4]
  refine ⟨h1.1.sub h2.1, ?_⟩
  rw [integral_sub h1.1 h2.1, h1.2, h2.2, sub_zero]

/-- The algebraic identity between the gradient, the curl and the divergence. -/
theorem sobolev_pointwise (w : E → E) (x : E) :
    ‖Flat.curl w x‖ ^ 2 + Flat.divg w x ^ 2 = ‖Flat.grad w x‖ ^ 2
      + 2 * ((fderiv ℝ w x (Flat.ee 0) 0 * fderiv ℝ w x (Flat.ee 1) 1
          - fderiv ℝ w x (Flat.ee 1) 0 * fderiv ℝ w x (Flat.ee 0) 1)
        + (fderiv ℝ w x (Flat.ee 0) 0 * fderiv ℝ w x (Flat.ee 2) 2
          - fderiv ℝ w x (Flat.ee 2) 0 * fderiv ℝ w x (Flat.ee 0) 2)
        + (fderiv ℝ w x (Flat.ee 1) 1 * fderiv ℝ w x (Flat.ee 2) 2
          - fderiv ℝ w x (Flat.ee 2) 1 * fderiv ℝ w x (Flat.ee 1) 2)) := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Flat.flow_grad_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    Fin.sum_univ_three, Flat.curl, Flat.divg, Matrix.cons_val]
  ring

theorem sobolev_grad_sq_integrable (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    Integrable (fun x => ‖Flat.grad w x‖ ^ 2) (volume : Measure E) :=
  ((Flat.flow_continuous_grad hw).norm.pow 2).integrable_of_hasCompactSupport
    ((Flat.flow_compact_grad hc).mono fun x hx h0 => hx (by simp [h0]))

theorem sobolev_integral_zero {a b c : E → ℝ}
    (ha : Integrable a (volume : Measure E) ∧ ∫ x, a x = 0)
    (hb : Integrable b (volume : Measure E) ∧ ∫ x, b x = 0)
    (hc : Integrable c (volume : Measure E) ∧ ∫ x, c x = 0) :
    Integrable (fun x => 2 * (a x + b x + c x)) (volume : Measure E) ∧
      ∫ x, 2 * (a x + b x + c x) = 0 := by
  have h1 : ∫ x, (a x + b x) = 0 := by rw [integral_add ha.1 hb.1, ha.2, hb.2, add_zero]
  have h2 : Integrable (fun x => a x + b x) (volume : Measure E) := ha.1.add hb.1
  refine ⟨(h2.add hc.1).const_mul 2, ?_⟩
  rw [integral_const_mul, integral_add h2 hc.1, h1, hc.2, add_zero, mul_zero]

/-- The identity of Gaffney in three-space. -/
theorem sobolev_flat_gaffney (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    Integrable (fun x => ‖Flat.curl w x‖ ^ 2 + Flat.divg w x ^ 2) (volume : Measure E) ∧
    ∫ x, (‖Flat.curl w x‖ ^ 2 + Flat.divg w x ^ 2) = ∫ x, ‖Flat.grad w x‖ ^ 2 := by
  have h0 := sobolev_grad_sq_integrable hw hc
  have hz := sobolev_integral_zero (sobolev_cross hw hc 0 1 0 1) (sobolev_cross hw hc 0 2 0 2)
    (sobolev_cross hw hc 1 2 1 2)
  simp only [sobolev_pointwise]
  exact ⟨h0.add hz.1, (integral_add h0 hz.1).trans ((congrArg _ hz.2).trans (add_zero _))⟩

/-- The Sobolev inequality in three-space, for integrals. -/
theorem sobolev_flat_six : ∃ C : ℝ, 0 < C ∧ ∀ w : E → E, ContDiff ℝ ∞ w → HasCompactSupport w →
    ∫⁻ x, ‖w x‖ₑ ^ 6 ≤ ENNReal.ofReal (C * (∫ x, ‖Flat.grad w x‖ ^ 2) ^ 3) := by
  set C₀ : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) ((2 : ℝ≥0) : ℝ)
  refine ⟨((C₀ * 3 : ℝ≥0) : ℝ) ^ 6 + 1, by positivity, fun w hw hc => ?_⟩
  have hfin : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have h1 := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure E) (u := w)
    (hw.of_le (by simp)) hc (p := 2) (p' := 6) (by norm_num)
    (by rw [hfin]; norm_num) (by rw [hfin]; norm_num)
  have h2 : eLpNorm (fderiv ℝ w) 2 (volume : Measure E)
      ≤ (3 : ℝ≥0) * eLpNorm (Flat.grad w) 2 volume :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (hw.continuous_fderiv (by simp)).aestronglyMeasurable
      (ae_of_all _ fun x => Flat.flow_norm_fderiv_le w x) 2
  have h3 : eLpNorm w 6 (volume : Measure E)
      ≤ (C₀ * 3 : ℝ≥0) * eLpNorm (Flat.grad w) 2 volume := by
    refine h1.trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right h2 _
  have h4 : ∫⁻ x, ‖w x‖ₑ ^ 6 = eLpNorm w 6 (volume : Measure E) ^ 6 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hw.continuous.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  have h5 : eLpNorm (Flat.grad w) 2 (volume : Measure E) ^ 2
      = ENNReal.ofReal (∫ x, ‖Flat.grad w x‖ ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Flat.flow_continuous_grad hw).aestronglyMeasurable, ENNReal.toReal_ofNat,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ofReal_integral_eq_lintegral_ofReal (sobolev_grad_sq_integrable hw hc)
        (ae_of_all _ fun x => by positivity)]
    norm_num
  have h6 : 0 ≤ ∫ x, ‖Flat.grad w x‖ ^ 2 := integral_nonneg fun x => by positivity
  rw [h4]
  calc eLpNorm w 6 (volume : Measure E) ^ 6
      ≤ ((C₀ * 3 : ℝ≥0) * eLpNorm (Flat.grad w) 2 volume) ^ 6 := by gcongr
    _ = ((C₀ * 3 : ℝ≥0) : ℝ≥0∞) ^ 6 * (eLpNorm (Flat.grad w) 2 volume ^ 2) ^ 3 := by ring
    _ = ENNReal.ofReal (((C₀ * 3 : ℝ≥0) : ℝ) ^ 6 * (∫ x, ‖Flat.grad w x‖ ^ 2) ^ 3) := by
        rw [h5, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow h6,
          ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr; linarith)

/-- The metric matrix over the density is close to the identity if the metric matrix is. -/
theorem sobolev_mat_close {ε : ℝ} (hε : 0 < ε) : ∃ θ : ℝ, 0 < θ ∧ ∀ T : E →L[ℝ] E, ‖T - 1‖ ≤ θ →
    ‖(√(LinearMap.det (T : E →ₗ[ℝ] E)))⁻¹ • T - 1‖ ≤ ε := by
  have h : ContinuousLinearMap.det (1 : E →L[ℝ] E) = 1 := by
    change LinearMap.det ((1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1
    exact LinearMap.det_id
  have h0 : ContinuousAt (fun T : E →L[ℝ] E => (√(ContinuousLinearMap.det T))⁻¹) 1 := by
    refine ContinuousAt.inv₀ (Real.continuous_sqrt.comp
      (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E))).continuousAt ?_
    rw [h, Real.sqrt_one]
    exact one_ne_zero
  have h1 : ContinuousAt (fun T : E →L[ℝ] E => (√(ContinuousLinearMap.det T))⁻¹ • T) 1 :=
    h0.smul (continuous_id (X := E →L[ℝ] E)).continuousAt
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 ε hε
  refine ⟨δ / 2, by positivity, fun T hT => ?_⟩
  have h3 := h2 (x := T) (by rw [dist_eq_norm]; linarith)
  have h4 : (√(ContinuousLinearMap.det (1 : E →L[ℝ] E)))⁻¹ • (1 : E →L[ℝ] E) = 1 := by
    rw [h, Real.sqrt_one, inv_one, one_smul]
  rw [h4, dist_eq_norm] at h3
  exact h3.le

end ClosedNS
