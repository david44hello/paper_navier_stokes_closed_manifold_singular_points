-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.SobNorm

/-!
# A recursive form of the Sobolev norms

`localReg_N m f` is the sum of the `L²` norms of all iterated partial derivatives of `f` up to
order `m`. It is comparable to `sobE m f`, and the recursion in `m` makes proofs by induction
short.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

variable {F F₁ F₂ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- The partial derivative in the direction of the `i`-th coordinate. -/
def localReg_d (i : Fin 3) (f : E → F) (x : E) : F := fderiv ℝ f x (ee i)

/-- The sum of the `L²` norms of the iterated partial derivatives up to order `m`. -/
def localReg_N : ℕ → (E → F) → ℝ≥0∞
  | 0, f => eLpNorm f 2 volume
  | m + 1, f => eLpNorm f 2 volume + ∑ i, localReg_N m (localReg_d i f)

theorem localReg_d_smooth {f : E → F} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (localReg_d i f) := bridge_smooth_partial hf (ee i)

theorem localReg_d_support (f : E → F) (i : Fin 3) : tsupport (localReg_d i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (ee i)

theorem localReg_d_compact {f : E → F} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (localReg_d i f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (localReg_d_support f i)

theorem localReg_d_add {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    localReg_d i (fun x => f x + g x) = fun x => localReg_d i f x + localReg_d i g x := by
  ext1 x
  simp only [localReg_d]
  rw [fderiv_fun_add (bridge_smooth_diff hf x) (bridge_smooth_diff hg x)]
  rfl

theorem localReg_d_sub {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    localReg_d i (fun x => f x - g x) = fun x => localReg_d i f x - localReg_d i g x := by
  ext1 x
  simp only [localReg_d]
  rw [fderiv_fun_sub (bridge_smooth_diff hf x) (bridge_smooth_diff hg x)]
  rfl

theorem localReg_d_clm (L : F₁ →L[ℝ] F₂) {f : E → F₁} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    localReg_d i (fun x => L (f x)) = fun x => L (localReg_d i f x) :=
  funext fun x => bridge_fderiv_clm L hf x (ee i)

/-- The product rule for a field of linear maps applied to a field of vectors. -/
theorem localReg_d_mul {a : E → F₁ →L[ℝ] F₂} {f : E → F₁} (ha : ContDiff ℝ ∞ a)
    (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    localReg_d i (fun x => a x (f x)) = fun x => localReg_d i a x (f x) + a x (localReg_d i f x) := by
  ext1 x
  simp only [localReg_d]
  rw [fderiv_clm_apply (bridge_smooth_diff ha x) (bridge_smooth_diff hf x)]
  simp [add_comm]

theorem localReg_mul_smooth {a : E → F₁ →L[ℝ] F₂} {f : E → F₁} (ha : ContDiff ℝ ∞ a)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x => a x (f x)) := ha.clm_apply hf

theorem localReg_N_zero_le (m : ℕ) (f : E → F) : eLpNorm f 2 volume ≤ localReg_N m f := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact le_self_add

theorem localReg_N_succ_le (m : ℕ) (f : E → F) : localReg_N m f ≤ localReg_N (m + 1) f := by
  induction m generalizing f with
  | zero => exact le_self_add
  | succ m ih =>
    rw [localReg_N, localReg_N]
    gcongr with i
    exact ih _

theorem localReg_N_mono {m k : ℕ} (h : m ≤ k) (f : E → F) : localReg_N m f ≤ localReg_N k f :=
  monotone_nat_of_le_succ (f := fun m => localReg_N m f) (fun m => localReg_N_succ_le m f) h

theorem localReg_N_d (m : ℕ) (f : E → F) (i : Fin 3) :
    localReg_N m (localReg_d i f) ≤ localReg_N (m + 1) f := by
  rw [localReg_N]
  exact (Finset.single_le_sum (f := fun i => localReg_N m (localReg_d i f))
    (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_add_self

theorem localReg_N_add (m : ℕ) {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    localReg_N m (fun x => f x + g x) ≤ localReg_N m f + localReg_N m g := by
  induction m generalizing f g with
  | zero => exact eLpNorm_add_le one_le_two
  | succ m ih =>
    simp only [localReg_N]
    have h1 := eLpNorm_add_le (f := f) (g := g) (μ := (volume : Measure E)) (p := 2) one_le_two
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    refine add_le_add h1 (Finset.sum_le_sum fun i _ => ?_)
    rw [localReg_d_add hf hg]
    exact ih (localReg_d_smooth hf i) (localReg_d_smooth hg i)

theorem localReg_N_clm (L : F₁ →L[ℝ] F₂) (m : ℕ) {f : E → F₁} (hf : ContDiff ℝ ∞ f) :
    localReg_N m (fun x => L (f x)) ≤ ‖L‖₊ * localReg_N m f := by
  have h0 : ∀ g : E → F₁, ContDiff ℝ ∞ g →
      eLpNorm (fun x => L (g x)) 2 (volume : Measure E) ≤ ‖L‖₊ * eLpNorm g 2 volume := fun g hg =>
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (L.continuous.comp hg.continuous).aestronglyMeasurable
      (ae_of_all _ fun x => L.le_opNorm (g x)) 2
  induction m generalizing f with
  | zero => exact h0 f hf
  | succ m ih =>
    simp only [localReg_N]
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (h0 f hf) (Finset.sum_le_sum fun i _ => ?_)
    rw [localReg_d_clm L hf]
    exact ih (localReg_d_smooth hf i)

theorem localReg_N_neg (m : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    localReg_N m (fun x => -f x) ≤ localReg_N m f := by
  have h := localReg_N_clm (-ContinuousLinearMap.id ℝ F) m hf
  refine h.trans ?_
  have h1 : ‖-ContinuousLinearMap.id ℝ F‖₊ ≤ 1 := by
    rw [nnNorm_neg]
    exact ContinuousLinearMap.norm_id_le
  calc (‖-ContinuousLinearMap.id ℝ F‖₊ : ℝ≥0∞) * localReg_N m f ≤ 1 * localReg_N m f := by
        gcongr
        exact_mod_cast h1
    _ = _ := one_mul _

theorem localReg_N_sub (m : ℕ) {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    localReg_N m (fun x => f x - g x) ≤ localReg_N m f + localReg_N m g := by
  simp only [sub_eq_add_neg]
  exact (localReg_N_add m hf hg.neg).trans (add_le_add le_rfl (localReg_N_neg m hg))

theorem localReg_N_sum {ι : Type*} (m : ℕ) (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    localReg_N m (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, localReg_N m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := localReg_N_clm (0 : F →L[ℝ] F) m (contDiff_const (c := (0 : F)))
    simpa using h
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (localReg_N_add m (hf i) (ContDiff.sum fun j _ => hf j)).trans (add_le_add le_rfl ih)

theorem localReg_sum_ee (v : E) : ∑ i, v i • ee i = v := by
  ext j
  simp [ee, Pi.single_apply]

/-- The recursive norm controls the norm of all derivatives. -/
theorem localReg_sobE_le (m : ℕ) : ∃ C : ℝ≥0, ∀ f : E → F, ContDiff ℝ ∞ f →
    sobE m f ≤ C * localReg_N m f := by
  induction m with
  | zero =>
    refine ⟨1, fun f hf => ?_⟩
    rw [sobE, zero_add, Finset.sum_range_one, sobNorm_zero_eq hf, ENNReal.coe_one, one_mul]
    exact le_rfl
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    set S : Fin 3 → F →L[ℝ] E →L[ℝ] F := fun i =>
      StrongDual.smulRightL ℝ E F (EuclideanSpace.proj i)
    refine ⟨∑ i, ‖S i‖₊ * C + 1, fun f hf => ?_⟩
    have h1 : fderiv ℝ f = fun y => ∑ i, S i (localReg_d i f y) := by
      ext1 y
      ext1 v
      conv_lhs => rw [← localReg_sum_ee v, map_sum]
      simp [S, localReg_d]
    have h2 : sobE m (fderiv ℝ f) ≤ ((∑ i, ‖S i‖₊ * C : ℝ≥0) : ℝ≥0∞) * localReg_N (m + 1) f := by
      rw [h1, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
      refine (sobNorm_sum _ (fun i => (S i).contDiff.comp (localReg_d_smooth hf i)) m).trans
        (Finset.sum_le_sum fun i _ => ?_)
      refine (sobNorm_clm (S i) (localReg_d_smooth hf i) m).trans ?_
      rw [ENNReal.coe_mul, mul_assoc]
      gcongr
      refine (hC _ (localReg_d_smooth hf i)).trans ?_
      gcongr
      exact localReg_N_d m f i
    rw [sobNorm_succ hf, ENNReal.coe_add, add_mul, ENNReal.coe_one, one_mul]
    exact add_le_add h2 (localReg_N_zero_le _ f)

/-- The norm of all derivatives controls the recursive norm. -/
theorem localReg_N_le_sobE (m : ℕ) : ∃ C : ℝ≥0, ∀ f : E → F, ContDiff ℝ ∞ f →
    localReg_N m f ≤ C * sobE m f := by
  induction m with
  | zero =>
    refine ⟨1, fun f hf => ?_⟩
    rw [sobE, zero_add, Finset.sum_range_one, sobNorm_zero_eq hf, ENNReal.coe_one, one_mul]
    exact le_rfl
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    set S : Fin 3 → (E →L[ℝ] F) →L[ℝ] F := fun i => ContinuousLinearMap.apply ℝ F (ee i)
    refine ⟨1 + ∑ i, C * ‖S i‖₊, fun f hf => ?_⟩
    rw [localReg_N, ENNReal.coe_add, add_mul, ENNReal.coe_one, one_mul,
      ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    have h1 := sobNorm_succ hf m
    refine add_le_add (by rw [h1]; exact le_add_self) (Finset.sum_le_sum fun i _ => ?_)
    refine (hC _ (localReg_d_smooth hf i)).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    refine (sobNorm_clm (S i) (bridge_smooth_fderiv hf) m).trans ?_
    gcongr
    rw [h1]
    exact le_self_add

theorem localReg_N_lt_top (m : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    localReg_N m f < ⊤ := by
  induction m generalizing f with
  | zero => exact (hf.continuous.memLp_of_hasCompactSupport hc).eLpNorm_lt_top
  | succ m ih =>
    rw [localReg_N]
    exact ENNReal.add_lt_top.2 ⟨(hf.continuous.memLp_of_hasCompactSupport hc).eLpNorm_lt_top,
      ENNReal.sum_lt_top.2 fun i _ => ih (localReg_d_smooth hf i) (localReg_d_compact hc i)⟩

omit [NormedSpace ℝ F] in
theorem localReg_bdd {a : E → F} (ha : Continuous a) (hc : HasCompactSupport a) :
    ∃ M : ℝ≥0, ∀ x, ‖a x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous ha
  exact ⟨M.toNNReal, fun x => (hM x).trans (Real.le_coe_toNNReal M)⟩

theorem localReg_mul_norm {a : E → F₁ →L[ℝ] F₂} {M : ℝ≥0} (hM : ∀ x, ‖a x‖ ≤ M)
    (ha : Continuous a) {f : E → F₁} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => a x (f x)) 2 (volume : Measure E) ≤ M * eLpNorm f 2 volume :=
  eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    ((ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)).aestronglyMeasurable_comp₂
      ha.aestronglyMeasurable hf)
    (ae_of_all _ fun x => (a x).le_of_opNorm_le (hM x) (f x)) 2

/-- Multiplication by a smooth coefficient with compact support is bounded in every order. -/
theorem localReg_N_mul (m : ℕ) {a : E → F₁ →L[ℝ] F₂} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : ∃ C : ℝ≥0, ∀ f : E → F₁, ContDiff ℝ ∞ f →
      localReg_N m (fun x => a x (f x)) ≤ C * localReg_N m f := by
  induction m generalizing a with
  | zero =>
    obtain ⟨M, hM⟩ := localReg_bdd ha.continuous hc
    exact ⟨M, fun f hf => localReg_mul_norm hM ha.continuous hf.continuous.aestronglyMeasurable⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := localReg_bdd ha.continuous hc
    obtain ⟨C, hC⟩ := ih ha hc
    choose D hD using fun i => ih (localReg_d_smooth ha i) (localReg_d_compact hc i)
    refine ⟨M + ∑ i, (D i + C), fun f hf => ?_⟩
    rw [localReg_N, ENNReal.coe_add, add_mul, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine add_le_add ((localReg_mul_norm hM ha.continuous
      hf.continuous.aestronglyMeasurable).trans ?_) (Finset.sum_le_sum fun i _ => ?_)
    · gcongr
      exact localReg_N_zero_le _ f
    · rw [localReg_d_mul ha hf]
      refine (localReg_N_add m ((localReg_d_smooth ha i).clm_apply hf)
        (ha.clm_apply (localReg_d_smooth hf i))).trans ?_
      rw [ENNReal.coe_add, add_mul]
      refine add_le_add ((hD i f hf).trans ?_) ((hC _ (localReg_d_smooth hf i)).trans ?_)
      · gcongr
        exact localReg_N_succ_le m f
      · gcongr
        exact localReg_N_d m f i

end ClosedNS.Flat
