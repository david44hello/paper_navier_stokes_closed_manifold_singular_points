-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.SobNorm
public import ClosedNS.Flat.Flow.Basic

/-!
# Comparison of norms up to a constant

A relation "bounded by a constant times" for families of extended nonnegative numbers, and the
simple rules for the Sobolev norms of integer order.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS.Flat

/-- `X i` is at most a constant times `Y i` for all `i` in `s`. -/
def levelChart_Dom {ι : Type*} (s : Set ι) (X Y : ι → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ i ∈ s, X i ≤ C * Y i

section Dom

variable {ι κ : Type*} {s : Set ι} {X X' Y Z : ι → ℝ≥0∞}

theorem levelChart_dom_of_le (h : ∀ i ∈ s, X i ≤ Y i) : levelChart_Dom s X Y :=
  ⟨1, fun i hi => by simpa using h i hi⟩

theorem levelChart_dom_trans (h : levelChart_Dom s X Y) (h' : levelChart_Dom s Y Z) :
    levelChart_Dom s X Z := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C * C', fun i hi => (hC i hi).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hC' i hi

theorem levelChart_dom_add (h : levelChart_Dom s X Y) (h' : levelChart_Dom s X' Y) :
    levelChart_Dom s (fun i => X i + X' i) Y := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun i hi => ?_⟩
  rw [ENNReal.coe_add, add_mul]
  exact add_le_add (hC i hi) (hC' i hi)

theorem levelChart_dom_sum {t : Finset κ} {W : κ → ι → ℝ≥0∞}
    (h : ∀ k ∈ t, levelChart_Dom s (W k) Y) : levelChart_Dom s (fun i => ∑ k ∈ t, W k i) Y := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun i _ => by simp⟩
  | insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact levelChart_dom_add (h k (Finset.mem_insert_self k t))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem levelChart_dom_const {C : ℝ≥0∞} (hC : C ≠ (⊤ : ℝ≥0∞)) (h : ∀ i ∈ s, X i ≤ C * Y i) :
    levelChart_Dom s X Y :=
  ⟨C.toNNReal, fun i hi => by rw [ENNReal.coe_toNNReal hC]; exact h i hi⟩

theorem levelChart_dom_mul {C : ℝ≥0∞} (hC : C ≠ (⊤ : ℝ≥0∞)) (h : levelChart_Dom s X Y) :
    levelChart_Dom s (fun i => C * X i) Y :=
  levelChart_dom_trans (levelChart_dom_const (Y := X) hC fun _ _ => le_rfl) h

theorem levelChart_dom_real {C : ℝ} (h : ∀ i ∈ s, X i ≤ ENNReal.ofReal C * Y i) :
    levelChart_Dom s X Y := levelChart_dom_const ENNReal.ofReal_ne_top h

theorem levelChart_dom_comp {s' : Set κ} {X Y : κ → ℝ≥0∞} (h : levelChart_Dom s' X Y) {φ : ι → κ}
    (hφ : ∀ i ∈ s, φ i ∈ s') : levelChart_Dom s (fun i => X (φ i)) fun i => Y (φ i) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun i hi => hC _ (hφ i hi)⟩

theorem levelChart_dom_exists (h : levelChart_Dom s X Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ s, X i ≤ ENNReal.ofReal C * Y i := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 1, by positivity, fun i hi => (hC i hi).trans ?_⟩
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Dom

section Sob

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

theorem levelChart_meas {X : Type*} [NormedAddCommGroup X] {g : E → X} (hg : Continuous g) :
    AEStronglyMeasurable g (volume : Measure E) := hg.aestronglyMeasurable

theorem levelChart_continuous_iter {f : E → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    Continuous (iteratedFDeriv ℝ k f) :=
  hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)

theorem levelChart_sobE_zero {f : E → F} (hf : ContDiff ℝ ∞ f) :
    sobE 0 f = eLpNorm f 2 volume := by
  rw [sobE, Finset.sum_range_one]
  exact eLpNorm_congr_norm_ae (levelChart_meas (levelChart_continuous_iter hf 0))
    (levelChart_meas hf.continuous) (ae_of_all _ fun y => norm_iteratedFDeriv_zero)

theorem levelChart_sobE_succ (m : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    sobE (m + 1) f = eLpNorm f 2 volume + sobE m (fderiv ℝ f) := by
  rw [sobE, Finset.sum_range_succ', add_comm, ← levelChart_sobE_zero hf, sobE, sobE,
    Finset.sum_range_one]
  congr 1
  exact Finset.sum_congr rfl fun k _ =>
    eLpNorm_congr_norm_ae (levelChart_meas (levelChart_continuous_iter hf (k + 1)))
      (levelChart_meas (levelChart_continuous_iter (hf.fderiv_right (m := ∞) (by simp)) k))
      (ae_of_all _ fun y => norm_iteratedFDeriv_fderiv.symm)

theorem levelChart_sobE_mono {m n : ℕ} (h : m ≤ n) (f : E → F) : sobE m f ≤ sobE n f :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem levelChart_sobE_add (m : ℕ) {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sobE m (fun y => f y + g y) ≤ sobE m f + sobE m g := by
  rw [sobE, sobE, sobE, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : iteratedFDeriv ℝ k (fun y => f y + g y)
      = iteratedFDeriv ℝ k f + iteratedFDeriv ℝ k g := by
    funext y
    exact iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
      (hg.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [h1]
  exact eLpNorm_add_le (by norm_num)

theorem levelChart_sobE_zero_fun (m : ℕ) : sobE m (fun _ : E => (0 : F)) = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 : iteratedFDeriv ℝ k (fun _ : E => (0 : F)) = 0 := by
    cases k with
    | zero => funext y; ext v; simp
    | succ k => exact iteratedFDeriv_succ_const k 0
  rw [h1]
  exact eLpNorm_zero

theorem levelChart_sobE_sum {κ : Type*} (m : ℕ) (t : Finset κ) {f : κ → E → F}
    (hf : ∀ k ∈ t, ContDiff ℝ ∞ (f k)) :
    sobE m (fun y => ∑ k ∈ t, f k y) ≤ ∑ k ∈ t, sobE m (f k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [levelChart_sobE_zero_fun]
  | insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    refine (levelChart_sobE_add m (hf k (Finset.mem_insert_self k t))
      (ContDiff.sum fun l hl => hf l (Finset.mem_insert_of_mem hl))).trans ?_
    gcongr
    exact ih fun l hl => hf l (Finset.mem_insert_of_mem hl)

theorem levelChart_sobE_clm (m : ℕ) (L : F →L[ℝ] F') {f : E → F} (hf : ContDiff ℝ ∞ f) :
    sobE m (fun y => L (f y)) ≤ ‖L‖ₑ * sobE m f := by
  rw [sobE, sobE, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : Continuous (iteratedFDeriv ℝ k fun y => L (f y)) :=
    (L.contDiff.comp hf).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := ‖L‖) (levelChart_meas h1)
    (ae_of_all _ fun y => L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (x := y))
      (by exact_mod_cast le_top)) 2).trans ?_
  rw [ofReal_norm]

/-- The partial derivative in the direction of a coordinate. -/
def levelChart_pd (i : Fin 3) (f : E → F) : E → F := fun y => fderiv ℝ f y (ee i)

theorem levelChart_pd_smooth (i : Fin 3) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (levelChart_pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem levelChart_pd_tsupport (i : Fin 3) (f : E → F) :
    tsupport (levelChart_pd i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (ee i)

/-- Smooth functions with support in `K`. -/
def levelChart_T (K : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Set (E → F) := {f | ContDiff ℝ ∞ f ∧ tsupport f ⊆ K}

theorem levelChart_pd_mem {K : Set E} {f : E → F} (hf : f ∈ levelChart_T K F) (i : Fin 3) :
    levelChart_pd i f ∈ levelChart_T K F :=
  ⟨levelChart_pd_smooth i hf.1, (levelChart_pd_tsupport i f).trans hf.2⟩

theorem levelChart_fderiv_mem {K : Set E} {f : E → F} (hf : f ∈ levelChart_T K F) :
    fderiv ℝ f ∈ levelChart_T K (E →L[ℝ] F) :=
  ⟨hf.1.fderiv_right (m := ∞) (by simp), (tsupport_fderiv_subset ℝ).trans hf.2⟩

theorem levelChart_sum_ee (y : E) : y = ∑ i, y i • ee i := by
  ext j
  fin_cases j <;> simp [ee, Fin.sum_univ_three]

theorem levelChart_fderiv_sum (f : E → F) (y : E) :
    fderiv ℝ f y = ∑ i, ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (EuclideanSpace.proj i)
      (levelChart_pd i f y) := by
  ext v
  conv_lhs => rw [levelChart_sum_ee v]
  simp [levelChart_pd]

theorem levelChart_dom_pd (m : ℕ) (K : Set E) (i : Fin 3) :
    levelChart_Dom (levelChart_T K F) (fun f => sobE m (levelChart_pd i f)) (sobE (m + 1)) := by
  refine levelChart_dom_const (C := ‖ContinuousLinearMap.apply ℝ F (ee i)‖ₑ) eNorm_ne_top
    fun f hf => (levelChart_sobE_clm m (ContinuousLinearMap.apply ℝ F (ee i))
      (levelChart_fderiv_mem hf).1).trans ?_
  gcongr
  rw [levelChart_sobE_succ m hf.1]
  exact le_add_self

theorem levelChart_dom_succ (m : ℕ) (K : Set E) :
    levelChart_Dom (levelChart_T K F) (sobE (m + 1))
      (fun f => eLpNorm f 2 volume + ∑ i, sobE m (levelChart_pd i f)) := by
  have h1 : levelChart_Dom (levelChart_T K F) (fun f => sobE m (fderiv ℝ f))
      (fun f => eLpNorm f 2 volume + ∑ i, sobE m (levelChart_pd i f)) := by
    refine levelChart_dom_trans (levelChart_dom_of_le (Y := fun f => ∑ i : Fin 3,
      ‖ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (EuclideanSpace.proj i)‖ₑ
        * sobE m (levelChart_pd i f)) fun f hf => ?_) (levelChart_dom_sum fun i _ => ?_)
    · rw [show fderiv ℝ f = fun y => ∑ i, ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F
        (EuclideanSpace.proj i) (levelChart_pd i f y) from funext (levelChart_fderiv_sum f)]
      refine (levelChart_sobE_sum m _ fun i _ => ?_).trans (Finset.sum_le_sum fun i _ => ?_)
      · exact (ContinuousLinearMap.contDiff _).comp (levelChart_pd_smooth i hf.1)
      · exact levelChart_sobE_clm m _ (levelChart_pd_smooth i hf.1)
    · refine levelChart_dom_const (C := ‖ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F
        (EuclideanSpace.proj i)‖ₑ) eNorm_ne_top fun f _ => ?_
      gcongr
      exact (Finset.single_le_sum (f := fun i => sobE m (levelChart_pd i f))
        (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_add_self
  refine levelChart_dom_trans (levelChart_dom_of_le (Y := fun f => eLpNorm f 2 volume
    + sobE m (fderiv ℝ f)) fun f hf => (levelChart_sobE_succ m hf.1).le) ?_
  exact levelChart_dom_add (levelChart_dom_of_le fun f _ => le_self_add) h1

/-- Multiplication by a smooth function, as a comparison of norms. -/
theorem levelChart_dom_smooth {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] (m : ℕ)
    {W K : Set E} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) (L : F₁ →L[ℝ] F →L[ℝ] F')
    {a : E → F₁} (ha : ContDiffOn ℝ ∞ a W) :
    levelChart_Dom (levelChart_T K F) (fun g => sobE m fun y => L (a y) (g y)) (sobE m) := by
  obtain ⟨C, -, hC⟩ := sobE_smooth_mul L m hW hK hKW ha
  exact levelChart_dom_real fun g hg => hC g hg.1 hg.2

/-- A smooth function on an open set, times a smooth function with compact support in the set,
is smooth everywhere. -/
theorem levelChart_mul_mem {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {W K : Set E} (hW : IsOpen W) (hKW : K ⊆ W) (L : F₁ →L[ℝ] F →L[ℝ] F')
    {a : E → F₁} (ha : ContDiffOn ℝ ∞ a W) {g : E → F} (hg : g ∈ levelChart_T K F) :
    (fun y => L (a y) (g y)) ∈ levelChart_T K F' := by
  have hsub : tsupport (fun y => L (a y) (g y)) ⊆ tsupport g := by
    refine closure_mono fun y hy h0 => hy ?_
    simp [h0]
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, hsub.trans hg.2⟩
  by_cases hy : y ∈ tsupport g
  · exact (L.contDiff.contDiffAt.comp y (ha.contDiffAt (hW.mem_nhds (hKW (hg.2 hy))))).clm_apply
      hg.1.contDiffAt
  · refine (contDiffAt_const (c := (0 : F'))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hy] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, map_zero]

end Sob

end ClosedNS.Flat
