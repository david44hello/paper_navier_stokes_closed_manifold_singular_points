-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.Flow.Sobolev
public import ClosedNS.Flat.HeatBridge.Ops

/-!
# The second derivatives and the Laplacian

For smooth fields with compact support the square integral of all second partial derivatives is
the square integral of the Laplacian.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

variable {f : E → E}

/-- Two integrations by parts. -/
theorem sobNorm_sum_partial (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∑ i, ∫ x, ‖grad (fun z => fderiv ℝ f z (ee i)) x‖ ^ 2 = ∫ x, ‖lap f x‖ ^ 2 := by
  have hl : ContDiff ℝ ∞ (lap f) := bridge_lap_smooth hf
  have hlc : HasCompactSupport (lap f) := flow_compact_lap hc
  have h1 : ∀ i, ∫ x, ‖grad (fun z => fderiv ℝ f z (ee i)) x‖ ^ 2
      = - ∫ x, inner ℝ (fderiv ℝ (lap f) x (ee i)) (fderiv ℝ f x (ee i)) := fun i => by
    have h2 := flow_parts_lap (flow_smooth_partial hf i) (flow_compact_partial hc i)
      (flow_smooth_partial hf i)
    simp only [real_inner_self_eq_norm_sq] at h2
    rw [h2]
    simp only [bridge_lap_partial hf]
  have h3 := flow_parts_lap hf hc hl
  simp only [real_inner_self_eq_norm_sq] at h3
  simp only [h1]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum, neg_eq_iff_eq_neg, ← h3]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change _ = inner ℝ (grad f x) (grad (lap f) x)
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  · intro i _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((flow_smooth_partial hl i).continuous).inner (flow_smooth_partial hf i).continuous
    · exact (flow_compact_partial hc i).mono fun x hx h0 => hx (by simp [h0])

theorem sobNorm_partial_le (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i : Fin 3) :
    eLpNorm (grad (fun z => fderiv ℝ f z (ee i))) 2 (volume : Measure E)
      ≤ eLpNorm (lap f) 2 volume := by
  have h1 : MemLp (grad (fun z => fderiv ℝ f z (ee i))) 2 (volume : Measure E) :=
    (flow_continuous_grad (flow_smooth_partial hf i)).memLp_of_hasCompactSupport
      (flow_compact_grad (flow_compact_partial hc i))
  have h2 : MemLp (lap f) 2 (volume : Measure E) :=
    (flow_continuous_lap hf).memLp_of_hasCompactSupport (flow_compact_lap hc)
  rw [h1.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    h2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
  rw [← sobNorm_sum_partial hf hc]
  exact Finset.single_le_sum
    (f := fun i => ∫ x, ‖grad (fun z => fderiv ℝ f z (ee i)) x‖ ^ 2)
    (fun i _ => integral_nonneg fun x => by positivity) (Finset.mem_univ i)

/-- The vector in terms of its coordinates. -/
theorem sobNorm_sum_ee (v : E) : v = ∑ i, v i • ee i := by
  ext j
  simp [ee, Finset.sum_apply, Pi.single_apply]

theorem sobNorm_hess_pointwise (hf : ContDiff ℝ ∞ f) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ ≤ 3 * ∑ i, ‖grad (fun z => fderiv ℝ f z (ee i)) x‖ := by
  have h0 : ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  have h1 : ∀ i, ‖fderiv ℝ (fderiv ℝ f) x (ee i)‖
      ≤ 3 * ‖grad (fun z => fderiv ℝ f z (ee i)) x‖ := fun i => by
    have h2 : fderiv ℝ (fderiv ℝ f) x (ee i) = fderiv ℝ (fun z => fderiv ℝ f z (ee i)) x := by
      ext1 v
      rw [bridge_partial_partial hf]
      exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (ee i) v
    rw [h2]
    exact flow_norm_fderiv_le _ x
  rw [h0, Finset.mul_sum]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => by positivity) fun v => ?_
  conv_lhs => rw [sobNorm_sum_ee v, map_sum]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul (h1 i) (PiLp.norm_apply_le v i) (norm_nonneg _) (by positivity)

/-- The Laplacian controls all second derivatives. -/
theorem sobNorm_hess (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    eLpNorm (iteratedFDeriv ℝ 2 f) 2 (volume : Measure E) ≤ 9 * eLpNorm (lap f) 2 volume := by
  have hm : AEStronglyMeasurable (iteratedFDeriv ℝ 2 f) (volume : Measure E) :=
    (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
  have hg : ∀ i : Fin 3, AEStronglyMeasurable (grad (fun z => fderiv ℝ f z (ee i)))
      (volume : Measure E) := fun i =>
    (flow_continuous_grad (flow_smooth_partial hf i)).aestronglyMeasurable
  have h1 : eLpNorm (iteratedFDeriv ℝ 2 f) 2 (volume : Measure E)
      ≤ (3 : ℝ≥0) * eLpNorm (∑ i : Fin 3, fun x => ‖grad (fun z => fderiv ℝ f z (ee i)) x‖) 2
        volume := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hm (ae_of_all _ fun x => ?_) 2
    rw [← NNReal.coe_le_coe]
    refine (sobNorm_hess_pointwise hf x).trans ?_
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm, Finset.sum_apply]
    gcongr
    exact Real.le_norm_self _
  refine h1.trans ?_
  have h2 : eLpNorm (∑ i : Fin 3, fun x => ‖grad (fun z => fderiv ℝ f z (ee i)) x‖) 2
      (volume : Measure E) ≤ 3 * eLpNorm (lap f) 2 volume := by
    refine (eLpNorm_sum_le one_le_two).trans ?_
    refine (Finset.sum_le_sum fun i _ =>
      (eLpNorm_norm _ (hg i)).le.trans (sobNorm_partial_le hf hc i)).trans ?_
    simp
  refine (mul_le_mul_right h2 _).trans ?_
  rw [← mul_assoc]
  norm_num

end ClosedNS.Flat
