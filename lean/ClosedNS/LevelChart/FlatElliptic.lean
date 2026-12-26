-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelChart.SobCalc

/-!
# An elliptic estimate with an explicit constant

For smooth coefficients within `1/12` of the identity matrix, the norm of order `m + 2` of a
smooth function with compact support is bounded by the norm of order `m` of the second order
operator and the norm of order `m + 1`. The square integral of all second derivatives is the square
integral of the Laplacian, which gives order zero. Higher orders follow by differentiation.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS.Flat

theorem levelChart_pd_comm (i j : Fin 3) {f : E → E} (hf : ContDiff ℝ ∞ f) :
    levelChart_pd i (levelChart_pd j f) = levelChart_pd j (levelChart_pd i f) := by
  have h1 : ∀ i j y, levelChart_pd i (levelChart_pd j f) y
      = fderiv ℝ (fderiv ℝ f) y (ee i) (ee j) := by
    intro i j y
    have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
      (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y).hasFDerivAt
    have h2 := ((ContinuousLinearMap.apply ℝ E (ee j)).hasFDerivAt.comp y hd).fderiv
    change fderiv ℝ (levelChart_pd j f) y = _ at h2
    rw [levelChart_pd, h2]
    rfl
  funext y
  rw [h1, h1]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- The second order operator with coefficients `a`. -/
def levelChart_Q (a : Fin 3 → Fin 3 → E → ℝ) (f : E → E) (y : E) : E :=
  ∑ i, ∑ j, a i j y • levelChart_pd i (levelChart_pd j f) y

variable {f : E → E}

theorem levelChart_parts (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i j : Fin 3) :
    ∫ y, ‖levelChart_pd i (levelChart_pd j f) y‖ ^ 2
      = ∫ y, inner ℝ (levelChart_pd i (levelChart_pd i f) y)
          (levelChart_pd j (levelChart_pd j f) y) := by
  have hs := fun k => levelChart_pd_smooth k hf
  have hcs := fun k => flow_compact_partial hc k
  have h1 := flow_parts (levelChart_pd_smooth i (hs j)) (flow_compact_partial (hcs j) i) (hs j) i
  have h2 := flow_parts (hs j) (hcs j) (levelChart_pd_smooth i (hs i)) j
  have h3 : levelChart_pd i (levelChart_pd i (levelChart_pd j f))
      = levelChart_pd j (levelChart_pd i (levelChart_pd i f)) := by
    rw [levelChart_pd_comm i j hf, levelChart_pd_comm i j (hs i)]
  change ∫ y, inner ℝ (levelChart_pd i (levelChart_pd j f) y)
    (levelChart_pd i (levelChart_pd j f) y) = - ∫ y, inner ℝ
      (levelChart_pd i (levelChart_pd i (levelChart_pd j f)) y) (levelChart_pd j f y) at h1
  change ∫ y, inner ℝ (levelChart_pd j f y)
    (levelChart_pd j (levelChart_pd i (levelChart_pd i f)) y)
    = - ∫ y, inner ℝ (levelChart_pd j (levelChart_pd j f) y)
      (levelChart_pd i (levelChart_pd i f) y) at h2
  simp only [real_inner_self_eq_norm_sq] at h1
  rw [h1, h3]
  simp_rw [real_inner_comm (levelChart_pd j f _)]
  rw [h2, neg_neg]
  simp_rw [real_inner_comm]

theorem levelChart_integrable_sq {g : E → E} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun y => ‖g y‖ ^ 2) (volume : Measure E) :=
  (hg.norm.pow 2).integrable_of_hasCompactSupport
    (hc.mono fun x hx h0 => hx (by simp [h0]))

/-- The square integral of all second derivatives is that of the Laplacian. -/
theorem levelChart_second (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∑ i, ∑ j, ∫ y, ‖levelChart_pd i (levelChart_pd j f) y‖ ^ 2 = ∫ y, ‖lap f y‖ ^ 2 := by
  have hs := fun k => levelChart_pd_smooth k (levelChart_pd_smooth k hf)
  have hcs := fun k => flow_compact_partial (flow_compact_partial hc k) k
  have h1 : ∀ y, ‖lap f y‖ ^ 2 = ∑ i, ∑ j, inner ℝ (levelChart_pd i (levelChart_pd i f) y)
      (levelChart_pd j (levelChart_pd j f) y) := by
    intro y
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (∑ i, levelChart_pd i (levelChart_pd i f) y)
      (∑ i, levelChart_pd i (levelChart_pd i f) y) = _
    simp_rw [sum_inner, inner_sum]
  have hint : ∀ i j, Integrable (fun y => inner ℝ (levelChart_pd i (levelChart_pd i f) y)
      (levelChart_pd j (levelChart_pd j f) y)) (volume : Measure E) := by
    intro i j
    refine Continuous.integrable_of_hasCompactSupport
      ((hs i).continuous.inner (hs j).continuous) ?_
    exact (hcs i).mono fun x hx h0 => hx (by
      change levelChart_pd i (levelChart_pd i f) x = 0 at h0
      simp [h0])
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  exact Finset.sum_congr rfl fun j _ => levelChart_parts hf hc i j

variable {a : Fin 3 → Fin 3 → E → ℝ}

theorem levelChart_Q_smooth (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (levelChart_Q a f) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (ha i j).smul (levelChart_pd_smooth i (levelChart_pd_smooth j hf))

theorem levelChart_Q_support (a : Fin 3 → Fin 3 → E → ℝ) (f : E → E) :
    tsupport (levelChart_Q a f) ⊆ tsupport f := by
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport f)
  by_contra h0
  refine hy ?_
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h1 : y ∉ tsupport (levelChart_pd i (levelChart_pd j f)) := fun h =>
    h0 (levelChart_pd_tsupport j f (levelChart_pd_tsupport i _ h))
  rw [image_eq_zero_of_notMem_tsupport h1, smul_zero]

theorem levelChart_near (hclose : ∀ i j y, |a i j y - if i = j then 1 else 0| ≤ 1 / 12) (y : E) :
    ‖lap f y‖ ^ 2 ≤ 2 * ‖levelChart_Q a f y‖ ^ 2
      + (1 / 8) * ∑ i, ∑ j, ‖levelChart_pd i (levelChart_pd j f) y‖ ^ 2 := by
  set H := fun i j => levelChart_pd i (levelChart_pd j f) y with hH
  have h1 : lap f y = levelChart_Q a f y
      - ∑ i, ∑ j, (a i j y - if i = j then 1 else 0) • H i j := by
    have h2 : lap f y = ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) • H i j := by
      simp only [hH, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rfl
    rw [h2, levelChart_Q, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hH]
    module
  have h3 : ‖∑ i, ∑ j, (a i j y - if i = j then 1 else 0) • H i j‖
      ≤ (1 / 12) * ∑ i, ∑ j, ‖H i j‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hclose i j y) (norm_nonneg _)
  have h4 : (∑ i, ∑ j, ‖H i j‖) ^ 2 ≤ 9 * ∑ i, ∑ j, ‖H i j‖ ^ 2 := by
    have h5 : (∑ i, ∑ j, ‖H i j‖) ^ 2 ≤ 3 * ∑ i, (∑ j, ‖H i j‖) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
        (f := fun i => ∑ j, ‖H i j‖)
    have h6 : ∀ i, (∑ j, ‖H i j‖) ^ 2 ≤ 3 * ∑ j, ‖H i j‖ ^ 2 := fun i => by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
        (f := fun j => ‖H i j‖)
    calc _ ≤ 3 * ∑ i, (∑ j, ‖H i j‖) ^ 2 := h5
      _ ≤ 3 * ∑ i, 3 * ∑ j, ‖H i j‖ ^ 2 := by
        gcongr with i _
        exact h6 i
      _ = _ := by rw [← Finset.mul_sum]; ring
  have h7 : 0 ≤ ∑ i, ∑ j, ‖H i j‖ := by positivity
  have h8 := norm_sub_le (levelChart_Q a f y)
    (∑ i, ∑ j, (a i j y - if i = j then 1 else 0) • H i j)
  rw [← h1] at h8
  have h9 : ‖lap f y‖ ≤ ‖levelChart_Q a f y‖ + (1 / 12) * ∑ i, ∑ j, ‖H i j‖ :=
    h8.trans (by gcongr)
  have h10 := norm_nonneg (lap f y)
  have h11 : ‖lap f y‖ ^ 2 ≤ (‖levelChart_Q a f y‖ + (1 / 12) * ∑ i, ∑ j, ‖H i j‖) ^ 2 := by
    gcongr
  nlinarith [sq_nonneg (‖levelChart_Q a f y‖ - (1 / 12) * ∑ i, ∑ j, ‖H i j‖)]

/-- The estimate of order zero. -/
theorem levelChart_order_zero (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hclose : ∀ i j y, |a i j y - if i = j then 1 else 0| ≤ 1 / 12) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i j : Fin 3) :
    eLpNorm (levelChart_pd i (levelChart_pd j f)) 2 volume
      ≤ 2 * eLpNorm (levelChart_Q a f) 2 volume := by
  have hs := fun i j => levelChart_pd_smooth i (levelChart_pd_smooth j hf)
  have hcs := fun i j => flow_compact_partial (flow_compact_partial hc j) i
  have hQs := levelChart_Q_smooth ha hf
  have hQc : HasCompactSupport (levelChart_Q a f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (levelChart_Q_support a f)
  have hI := fun i j => levelChart_integrable_sq (hs i j).continuous (hcs i j)
  have hIQ := levelChart_integrable_sq hQs.continuous hQc
  have h1 : ∫ y, ‖lap f y‖ ^ 2 ≤ 2 * (∫ y, ‖levelChart_Q a f y‖ ^ 2)
      + (1 / 8) * ∑ i, ∑ j, ∫ y, ‖levelChart_pd i (levelChart_pd j f) y‖ ^ 2 := by
    have h2 : Integrable (fun y => ∑ i, ∑ j, ‖levelChart_pd i (levelChart_pd j f) y‖ ^ 2)
        (volume : Measure E) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j
    refine (integral_mono (levelChart_integrable_sq (flow_continuous_lap hf)
      (flow_compact_lap hc)) ((hIQ.const_mul 2).add (h2.const_mul (1 / 8)))
      (levelChart_near hclose)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (hIQ.const_mul 2) (h2.const_mul (1 / 8)), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
    congr 2
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hI i j
  rw [← levelChart_second hf hc] at h1
  have h3 : ∫ y, ‖levelChart_pd i (levelChart_pd j f) y‖ ^ 2
      ≤ ∑ i, ∑ j, ∫ y, ‖levelChart_pd i (levelChart_pd j f) y‖ ^ 2 := by
    have h4 : ∀ i j, 0 ≤ ∫ y, ‖levelChart_pd i (levelChart_pd j f) y‖ ^ 2 :=
      fun i j => integral_nonneg fun y => by positivity
    exact (Finset.single_le_sum (f := fun j => ∫ y, ‖levelChart_pd i (levelChart_pd j f) y‖ ^ 2)
      (fun j _ => h4 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∫ y, ‖levelChart_pd i (levelChart_pd j f) y‖ ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => h4 i j) (Finset.mem_univ i))
  have h5 : ∫ y, ‖levelChart_pd i (levelChart_pd j f) y‖ ^ 2
      ≤ 4 * ∫ y, ‖levelChart_Q a f y‖ ^ 2 := by
    have h6 : 0 ≤ ∫ y, ‖levelChart_Q a f y‖ ^ 2 := integral_nonneg fun y => by positivity
    linarith
  have h7 : ∀ g : E → E, Continuous g → HasCompactSupport g →
      eLpNorm g 2 volume = ENNReal.ofReal (√(∫ y, ‖g y‖ ^ 2)) := by
    intro g hg hgc
    rw [(hg.memLp_of_hasCompactSupport hgc).eLpNorm_eq_integral_rpow_norm (by norm_num)
      (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  have h8 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h7 _ (hs i j).continuous (hcs i j), h7 _ hQs.continuous hQc]
  refine le_of_le_of_eq ?_ (congrArg (· * ENNReal.ofReal √(∫ y, ‖levelChart_Q a f y‖ ^ 2)) h8.symm)
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt h5).trans (le_of_eq ?_))
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The derivative of the operator. -/
theorem levelChart_pd_Q (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hf : ContDiff ℝ ∞ f) (k : Fin 3) :
    levelChart_Q a (levelChart_pd k f) = fun y => levelChart_pd k (levelChart_Q a f) y
      + ∑ i, ∑ j, ((-1 : ℝ) • levelChart_pd k (a i j) y)
        • levelChart_pd i (levelChart_pd j f) y := by
  have hs := fun i j => levelChart_pd_smooth i (levelChart_pd_smooth j hf)
  funext y
  have h1 : ∀ i j, HasFDerivAt (fun y => a i j y • levelChart_pd i (levelChart_pd j f) y)
      (a i j y • fderiv ℝ (levelChart_pd i (levelChart_pd j f)) y
        + (fderiv ℝ (a i j) y).smulRight (levelChart_pd i (levelChart_pd j f) y)) y :=
    fun i j => (((ha i j).differentiable (by simp)) y).hasFDerivAt.smul
      (((hs i j).differentiable (by simp)) y).hasFDerivAt
  have h2 : HasFDerivAt (levelChart_Q a f) _ y :=
    HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h1 i j
  have h3 : ∀ i j, levelChart_pd i (levelChart_pd j (levelChart_pd k f))
      = levelChart_pd k (levelChart_pd i (levelChart_pd j f)) := by
    intro i j
    rw [levelChart_pd_comm j k hf, levelChart_pd_comm i k (levelChart_pd_smooth j hf)]
  rw [levelChart_pd, h2.fderiv, levelChart_Q]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, h3]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [levelChart_pd]
  module

/-- The elliptic estimate of all orders. -/
theorem levelChart_elliptic (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hclose : ∀ i j y, |a i j y - if i = j then 1 else 0| ≤ 1 / 12) {K : Set E}
    (hK : IsCompact K) (m : ℕ) :
    levelChart_Dom (levelChart_T K E) (sobE (m + 2))
      (fun f => sobE m (levelChart_Q a f) + sobE (m + 1) f) := by
  have hcomp : ∀ f ∈ levelChart_T K E, HasCompactSupport f := fun f hf =>
    hK.of_isClosed_subset (isClosed_tsupport f) hf.2
  have hlow : ∀ m, levelChart_Dom (levelChart_T K E) (fun f => eLpNorm f 2 volume)
      (fun f => sobE m (levelChart_Q a f) + sobE (m + 1) f) := fun m =>
    levelChart_dom_of_le fun f hf => by
      rw [← levelChart_sobE_zero hf.1]
      exact (levelChart_sobE_mono (Nat.zero_le _) f).trans le_add_self
  induction m with
  | zero =>
    refine levelChart_dom_trans (levelChart_dom_succ 1 K)
      (levelChart_dom_add (hlow 0) (levelChart_dom_sum fun i _ => ?_))
    have h1 := levelChart_dom_comp (levelChart_dom_succ (F := E) 0 K)
      (φ := levelChart_pd i) (s := levelChart_T K E) fun f hf => levelChart_pd_mem hf i
    refine levelChart_dom_trans h1 (levelChart_dom_add ?_ (levelChart_dom_sum fun j _ => ?_))
    · refine levelChart_dom_trans (levelChart_dom_trans
        (levelChart_dom_of_le (Y := fun f => sobE 0 (levelChart_pd i f)) fun f hf => ?_)
        (levelChart_dom_pd 0 K i)) (levelChart_dom_of_le fun f _ => le_add_self)
      rw [levelChart_sobE_zero (levelChart_pd_smooth i hf.1)]
    · refine levelChart_dom_const (C := 2) (by norm_num) fun f hf => ?_
      rw [levelChart_sobE_zero (levelChart_pd_smooth j (levelChart_pd_smooth i hf.1)),
        levelChart_sobE_zero (levelChart_Q_smooth ha hf.1)]
      refine (levelChart_order_zero ha hclose hf.1 (hcomp f hf) j i).trans ?_
      gcongr
      exact le_self_add
  | succ m ih =>
    refine levelChart_dom_trans (levelChart_dom_succ (m + 2) K)
      (levelChart_dom_add (hlow (m + 1)) (levelChart_dom_sum fun k _ => ?_))
    have h1 := levelChart_dom_comp ih (φ := levelChart_pd k) (s := levelChart_T K E)
      fun f hf => levelChart_pd_mem hf k
    refine levelChart_dom_trans h1 (levelChart_dom_add ?_ ?_)
    · have hs : ∀ f ∈ levelChart_T K E, ∀ i j, ContDiff ℝ ∞
          (fun y => ((-1 : ℝ) • levelChart_pd k (a i j) y)
            • levelChart_pd i (levelChart_pd j f) y) := fun f hf i j =>
        ((levelChart_pd_smooth k (ha i j)).const_smul (-1 : ℝ)).smul
          (levelChart_pd_smooth i (levelChart_pd_smooth j hf.1))
      refine levelChart_dom_trans (levelChart_dom_of_le
        (Y := fun f => sobE m (levelChart_pd k (levelChart_Q a f)) + ∑ i, ∑ j, sobE m
          (fun y => ((-1 : ℝ) • levelChart_pd k (a i j) y)
            • levelChart_pd i (levelChart_pd j f) y)) fun f hf => ?_)
        (levelChart_dom_add ?_ (levelChart_dom_sum fun i _ => levelChart_dom_sum fun j _ => ?_))
      · rw [levelChart_pd_Q ha hf.1]
        refine (levelChart_sobE_add m (levelChart_pd_smooth k (levelChart_Q_smooth ha hf.1))
          (ContDiff.sum fun i _ => ContDiff.sum fun j _ => hs f hf i j)).trans ?_
        gcongr
        refine (levelChart_sobE_sum m _ fun i _ => ContDiff.sum fun j _ => hs f hf i j).trans ?_
        exact Finset.sum_le_sum fun i _ => levelChart_sobE_sum m _ fun j _ => hs f hf i j
      · exact levelChart_dom_trans (levelChart_dom_comp (levelChart_dom_pd (F := E) m K k)
          (φ := levelChart_Q a) fun f hf =>
            ⟨levelChart_Q_smooth ha hf.1, (levelChart_Q_support a f).trans hf.2⟩)
          (levelChart_dom_of_le fun f _ => le_self_add)
      · have h2 := levelChart_dom_smooth (F := E) (F' := E) m isOpen_univ hK (subset_univ K)
          (ContinuousLinearMap.lsmul ℝ ℝ)
          (a := fun y => (-1 : ℝ) • levelChart_pd k (a i j) y)
          (((levelChart_pd_smooth k (ha i j)).const_smul (-1 : ℝ)).contDiffOn)
        have h3 := levelChart_dom_comp h2
          (φ := fun f => levelChart_pd i (levelChart_pd j f)) (s := levelChart_T K E)
          fun f hf => levelChart_pd_mem (levelChart_pd_mem hf j) i
        have h4 := levelChart_dom_comp (levelChart_dom_pd (F := E) m K i)
          (φ := levelChart_pd j) (s := levelChart_T K E) fun f hf => levelChart_pd_mem hf j
        refine levelChart_dom_trans h3 (levelChart_dom_trans h4 (levelChart_dom_trans
          (levelChart_dom_pd (F := E) (m + 1) K j) (levelChart_dom_of_le fun f _ => le_add_self)))
    · exact levelChart_dom_trans (levelChart_dom_pd (F := E) (m + 1) K k)
        (levelChart_dom_of_le fun f _ => le_add_self)

end ClosedNS.Flat
