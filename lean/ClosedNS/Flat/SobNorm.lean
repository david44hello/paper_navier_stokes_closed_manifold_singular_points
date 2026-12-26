-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defs
public import ClosedNS.Flat.SobNorm.Hess
public import ClosedNS.Flat.SobNorm.Prod
public import ClosedNS.Flat.SobNorm.Sup

/-!
# Sobolev norms of integer order for smooth functions with compact support

Bounds of the maximum, products, multiplication by smooth functions, and the elliptic
estimate for operators close to the Laplacian.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS.Flat

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The sum of the `L²` norms of the derivatives up to order `m`. -/
def sobE (m : ℕ) (f : E → F) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (m + 1), eLpNorm (iteratedFDeriv ℝ k f) 2 volume

/-! ## Simple properties of the norm -/

theorem sobNorm_real (C : ℝ≥0) : ∃ C' : ℝ, 0 < C' ∧ (C : ℝ≥0∞) ≤ ENNReal.ofReal C' :=
  ⟨C + 1, by positivity, by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩

theorem sobNorm_term_le {k m : ℕ} (h : k ≤ m) (f : E → F) :
    eLpNorm (iteratedFDeriv ℝ k f) 2 (volume : Measure E) ≤ sobE m f :=
  Finset.single_le_sum (f := fun k => eLpNorm (iteratedFDeriv ℝ k f) 2 (volume : Measure E))
    (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le h))

theorem sobNorm_mono {k m : ℕ} (h : k ≤ m) (f : E → F) : sobE k f ≤ sobE m f :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

theorem sobNorm_zero_eq {f : E → F} (hf : ContDiff ℝ ∞ f) :
    eLpNorm (iteratedFDeriv ℝ 0 f) 2 (volume : Measure E) = eLpNorm f 2 volume :=
  eLpNorm_congr_norm_ae (sobNorm_meas_iterated hf 0) hf.continuous.aestronglyMeasurable
    (ae_of_all _ fun _ => norm_iteratedFDeriv_zero)

theorem sobNorm_fderiv_eq {f : E → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    eLpNorm (iteratedFDeriv ℝ k (fderiv ℝ f)) 2 (volume : Measure E)
      = eLpNorm (iteratedFDeriv ℝ (k + 1) f) 2 volume :=
  eLpNorm_congr_norm_ae
    (sobNorm_meas_iterated (hf.fderiv_right (m := ∞) (by simp)) k)
    (sobNorm_meas_iterated hf (k + 1)) (ae_of_all _ fun _ => norm_iteratedFDeriv_fderiv)

/-- The norm of order `m + 1` is the norm of the function and that of its derivative. -/
theorem sobNorm_succ {f : E → F} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    sobE (m + 1) f = sobE m (fderiv ℝ f) + eLpNorm f 2 volume := by
  unfold sobE
  rw [Finset.sum_range_succ', sobNorm_zero_eq hf]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (sobNorm_fderiv_eq hf k).symm

theorem sobNorm_clm {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F →L[ℝ] F')
    {f : E → F} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    sobE m (fun y => L (f y)) ≤ ‖L‖₊ * sobE m f := by
  unfold sobE
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    (sobNorm_meas_iterated (L.contDiff.comp hf) k) (ae_of_all _ fun x => ?_) 2
  exact L.norm_iteratedFDeriv_comp_left hf.contDiffAt (by exact_mod_cast le_top)

theorem sobNorm_add {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    sobE m (fun y => f y + g y) ≤ sobE m f + sobE m g := by
  unfold sobE
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h : iteratedFDeriv ℝ k (fun y => f y + g y) = iteratedFDeriv ℝ k f + iteratedFDeriv ℝ k g :=
    funext fun x => iteratedFDeriv_add_apply
      (hf.contDiffAt.of_le (by exact_mod_cast le_top))
      (hg.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [h]
  exact eLpNorm_add_le one_le_two

theorem sobNorm_sum {ι : Type*} (s : Finset ι) {f : ι → E → F} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (m : ℕ) : sobE m (fun y => ∑ i ∈ s, f i y) ≤ ∑ i ∈ s, sobE m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, sobE]
    refine le_of_eq (Finset.sum_eq_zero fun k _ => ?_)
    rw [sobNorm_iterated_zero k]
    exact eLpNorm_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (sobNorm_add (hf i) (ContDiff.sum fun j _ => hf j) m).trans (add_le_add le_rfl ih)

/-! ## The bound of the maximum -/

theorem sobNorm_sup_order (k : ℕ) : ∃ C : ℝ≥0, ∀ f : E → F,
    ContDiff ℝ ∞ f → HasCompactSupport f → ∀ y,
      ‖iteratedFDeriv ℝ k f y‖ₑ ≤ C * sobE (k + 2) f := by
  obtain ⟨C, hC⟩ := sobNorm_sup (F := E [×k]→L[ℝ] F)
  refine ⟨C * 2, fun f hf hc y => ?_⟩
  refine (hC _ (sobNorm_smooth_iterated hf k) (hc.iteratedFDeriv k) y).trans ?_
  rw [sobNorm_eLpNorm_iterated hf, ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.coe_ofNat, two_mul]
  exact add_le_add (sobNorm_term_le (by omega) f) (sobNorm_term_le le_rfl f)

/-! ## Products -/

section Products

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]

/-- The product of two derivatives: one factor in the maximum norm, or one derivative more on each
factor. -/
theorem sobNorm_mul_term (p q a b : ℕ)
    (h : (p + 2 ≤ a ∧ q ≤ b) ∨ (p + 1 ≤ a ∧ q + 1 ≤ b) ∨ (p ≤ a ∧ q + 2 ≤ b)) :
    ∃ C : ℝ≥0, ∀ (f : E → F₁) (g : E → F₂), ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
      eLpNorm (fun x => ‖iteratedFDeriv ℝ p f x‖ * ‖iteratedFDeriv ℝ q g x‖) 2 (volume : Measure E)
        ≤ C * (sobE a f * sobE b g) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨C, hC⟩ := sobNorm_sup_order (F := F₁) p
    refine ⟨C, fun f g hf hfc hg hgc => ?_⟩
    refine (sobNorm_prod_sup (sobNorm_meas_iterated hf p) (sobNorm_meas_iterated hg q)
      (hC f hf hfc)).trans ?_
    rw [mul_assoc]
    gcongr
    · exact sobNorm_mono h1 f
    · exact sobNorm_term_le h2 g
  · have := sobNorm_finite_multilinear (F := F₁) p
    have := sobNorm_finite_multilinear (F := F₂) q
    obtain ⟨C, hC⟩ := sobNorm_prod (F := E [×p]→L[ℝ] F₁) (F' := E [×q]→L[ℝ] F₂)
    refine ⟨C * 2, fun f g hf hfc hg hgc => ?_⟩
    refine (hC _ _ (sobNorm_smooth_iterated hf p) (hfc.iteratedFDeriv p)
      (sobNorm_smooth_iterated hg q) (hgc.iteratedFDeriv q)).trans ?_
    rw [sobNorm_eLpNorm_iterated hf, sobNorm_eLpNorm_iterated hg, ENNReal.coe_mul, mul_assoc,
      mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← mul_assoc, ENNReal.coe_ofNat, two_mul]
    exact mul_le_mul' (add_le_add (sobNorm_term_le (by omega) f) (sobNorm_term_le h1 f))
      (sobNorm_term_le h2 g)
  · obtain ⟨C, hC⟩ := sobNorm_sup_order (F := F₂) q
    refine ⟨C, fun f g hf hfc hg hgc => ?_⟩
    simp only [mul_comm ‖iteratedFDeriv ℝ p f _‖]
    refine (sobNorm_prod_sup (sobNorm_meas_iterated hg q) (sobNorm_meas_iterated hf p)
      (hC g hg hgc)).trans ?_
    rw [mul_assoc, mul_comm (sobE a f)]
    gcongr
    · exact sobNorm_mono h2 g
    · exact sobNorm_term_le h1 f

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
theorem sobNorm_smooth_bilin (L : F₁ →L[ℝ] F₂ →L[ℝ] F) {f : E → F₁} {g : E → F₂}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun y => L (f y) (g y)) :=
  (L.contDiff.comp hf).clm_apply hg

/-- Products in the norm of order `m`, when every term of the Leibniz rule is of one of the three
kinds above. -/
theorem sobNorm_mul (L : F₁ →L[ℝ] F₂ →L[ℝ] F) (m a b : ℕ)
    (h : ∀ p q, p + q ≤ m →
      (p + 2 ≤ a ∧ q ≤ b) ∨ (p + 1 ≤ a ∧ q + 1 ≤ b) ∨ (p ≤ a ∧ q + 2 ≤ b)) :
    ∃ C : ℝ≥0, ∀ (f : E → F₁) (g : E → F₂), ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
      sobE m (fun y => L (f y) (g y)) ≤ C * (sobE a f * sobE b g) := by
  have h1 : ∀ p q, ∃ C : ℝ≥0, p + q ≤ m → ∀ (f : E → F₁) (g : E → F₂), ContDiff ℝ ∞ f →
      HasCompactSupport f → ContDiff ℝ ∞ g → HasCompactSupport g →
      eLpNorm (fun x => ‖iteratedFDeriv ℝ p f x‖ * ‖iteratedFDeriv ℝ q g x‖) 2 (volume : Measure E)
        ≤ C * (sobE a f * sobE b g) := fun p q => by
    by_cases hpq : p + q ≤ m
    · obtain ⟨C, hC⟩ := sobNorm_mul_term (F₁ := F₁) (F₂ := F₂) p q a b (h p q hpq)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hpq⟩
  choose C hC using h1
  refine ⟨∑ n ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (n + 1),
    ‖L‖₊ * (n.choose i : ℝ≥0) * C i (n - i), fun f g hf hfc hg hgc => ?_⟩
  unfold sobE
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' : n ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  refine (sobNorm_sum_bound (Finset.range (n + 1)) (fun i => ‖L‖₊ * (n.choose i : ℝ≥0))
    (v := fun i x => ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖)
    (sobNorm_meas_iterated (sobNorm_smooth_bilin L hf hg) n) fun x => ?_).trans ?_
  · refine (L.norm_iteratedFDeriv_le_of_bilinear hf hg x (by exact_mod_cast le_top)).trans
      (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  · rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [ENNReal.coe_mul _ (C i (n - i)), mul_assoc]
    exact mul_le_mul_right (hC i (n - i) (by omega) f g hf hfc hg hgc) _

end Products

/-- The derivatives of order `k` are bounded by the norm of order `k + 2`. -/
theorem sobE_sup [FiniteDimensional ℝ F] (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ f : E → F,
    ContDiff ℝ ∞ f → HasCompactSupport f → ∀ y,
      ‖iteratedFDeriv ℝ k f y‖ₑ ≤ ENNReal.ofReal C * sobE (k + 2) f := by
  obtain ⟨C, hC⟩ := sobNorm_sup_order (F := F) k
  obtain ⟨C', h0, h1⟩ := sobNorm_real C
  exact ⟨C', h0, fun f hf hc y => (hC f hf hc y).trans (by gcongr)⟩

/-- Products, one factor in the norm of order `m + 1` and one in that of order `m`, for `m ≥ 1`. For
`m ≥ 2` the norm of order `m` is enough for both. -/
theorem sobE_mul [FiniteDimensional ℝ F] {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [FiniteDimensional ℝ F₂] (L : F₁ →L[ℝ] F₂ →L[ℝ] F) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → F₁) (g : E → F₂), ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
      sobE m (fun y => L (f y) (g y)) ≤ ENNReal.ofReal C * sobE (m + 1) f * sobE m g ∧
        (2 ≤ m → sobE m (fun y => L (f y) (g y)) ≤ ENNReal.ofReal C * sobE m f * sobE m g) := by
  obtain ⟨C₁, h1⟩ := sobNorm_mul L m (m + 1) m fun p q hpq => by omega
  have h2 : ∃ C₂ : ℝ≥0, 2 ≤ m → ∀ (f : E → F₁) (g : E → F₂), ContDiff ℝ ∞ f →
      HasCompactSupport f → ContDiff ℝ ∞ g → HasCompactSupport g →
      sobE m (fun y => L (f y) (g y)) ≤ C₂ * (sobE m f * sobE m g) := by
    by_cases hm2 : 2 ≤ m
    · obtain ⟨C₂, h2⟩ := sobNorm_mul L m m m fun p q hpq => by omega
      exact ⟨C₂, fun _ => h2⟩
    · exact ⟨0, fun h => absurd h hm2⟩
  obtain ⟨C₂, h2⟩ := h2
  obtain ⟨C', h0, h3⟩ := sobNorm_real (C₁ + C₂)
  rw [ENNReal.coe_add] at h3
  refine ⟨C', h0, fun f g hf hfc hg hgc => ⟨?_, fun hm2 => ?_⟩⟩
  · rw [mul_assoc]
    exact (h1 f g hf hfc hg hgc).trans (mul_le_mul_left (le_self_add.trans h3) _)
  · rw [mul_assoc]
    exact (h2 hm2 f g hf hfc hg hgc).trans (mul_le_mul_left (le_add_self.trans h3) _)

/-- A product with a factor that is smooth only near the support of the other factor. -/
theorem sobNorm_smooth_cut {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] F₂ →L[ℝ] F) {a : E → F₁} {W : Set E}
    (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W) {g : E → F₂} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ W) : ContDiff ℝ ∞ (fun y => L (a y) (g y)) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport g
  · exact (L.contDiff.contDiffAt.comp x (ha.contDiffAt (hW.mem_nhds (hs hx)))).clm_apply
      hg.contDiffAt
  · have h : (fun y => L (a y) (g y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, map_zero]
    exact contDiffAt_const.congr_of_eventuallyEq h

theorem sobNorm_smooth_mul {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] F₂ →L[ℝ] F) (m : ℕ) {a : E → F₁}
    {W K : Set E} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) (ha : ContDiffOn ℝ ∞ a W) :
    ∃ C : ℝ≥0, ∀ g : E → F₂, ContDiff ℝ ∞ g → tsupport g ⊆ K →
      sobE m (fun y => L (a y) (g y)) ≤ C * sobE m g := by
  have h1 : ∀ i : ℕ, ∃ M : ℝ≥0, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i a W x‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((ha.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
        hW.uniqueDiffOn).mono hKW)
    exact ⟨M.toNNReal, fun x hx => (hM x hx).trans (Real.le_coe_toNNReal M)⟩
  choose M hM using h1
  refine ⟨∑ n ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (n + 1),
    ‖L‖₊ * (n.choose i : ℝ≥0) * M i, fun g hg hgK => ?_⟩
  have hsm := sobNorm_smooth_cut L hW ha hg (hgK.trans hKW)
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' : n ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  refine (sobNorm_sum_bound (Finset.range (n + 1)) (fun i => ‖L‖₊ * (n.choose i : ℝ≥0) * M i)
    (v := fun i x => ‖iteratedFDeriv ℝ (n - i) g x‖)
    (sobNorm_meas_iterated hsm n) fun x => ?_).trans ?_
  · by_cases hx : x ∈ K
    · have hxW := hKW hx
      have h2 := L.norm_iteratedFDerivWithin_le_of_bilinear ha hg.contDiffOn hW.uniqueDiffOn hxW
        (n := n) (by exact_mod_cast le_top)
      rw [iteratedFDerivWithin_of_isOpen n hW hxW, Finset.mul_sum] at h2
      refine h2.trans (Finset.sum_le_sum fun i _ => ?_)
      rw [iteratedFDerivWithin_of_isOpen (n - i) hW hxW]
      push_cast
      rw [mul_assoc, mul_assoc, mul_assoc]
      gcongr
      exact hM i x hx
    · have h3 : (fun y => L (a y) (g y)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds fun h => hx (hgK h)] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, map_zero]
      have h4 := (h3.iteratedFDeriv ℝ n).eq_of_nhds
      rw [h4, sobNorm_iterated_zero n,
        Pi.zero_apply, norm_zero]
      exact Finset.sum_nonneg fun i _ => by positivity
  · rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_right ?_ _
    exact (eLpNorm_norm _ (sobNorm_meas_iterated hg (n - i))).le.trans
      (sobNorm_term_le (by omega) g)

/-- Multiplication by a function that is smooth near a fixed compact set. -/
theorem sobE_smooth_mul {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] F₂ →L[ℝ] F) (m : ℕ) {a : E → F₁}
    {W K : Set E} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) (ha : ContDiffOn ℝ ∞ a W) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : E → F₂, ContDiff ℝ ∞ g → tsupport g ⊆ K →
      sobE m (fun y => L (a y) (g y)) ≤ ENNReal.ofReal C * sobE m g := by
  obtain ⟨C, hC⟩ := sobNorm_smooth_mul L m hW hK hKW ha
  obtain ⟨C', h0, h1⟩ := sobNorm_real C
  exact ⟨C', h0, fun g hg hgK => (hC g hg hgK).trans (by gcongr)⟩

/-- The norm of the derivative. -/
theorem sobE_fderiv (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ f : E → F, ContDiff ℝ ∞ f →
    sobE m (fderiv ℝ f) ≤ ENNReal.ofReal C * sobE (m + 1) f := by
  refine ⟨1, one_pos, fun f hf => ?_⟩
  rw [ENNReal.ofReal_one, one_mul, sobNorm_succ hf]
  exact le_self_add

/-! ## The elliptic estimate -/

/-- A partial derivative of a field. -/
abbrev sobNorm_d (i : Fin 3) (f : E → E) : E → E := fun z => fderiv ℝ f z (ee i)

/-- The Laplacian with a perturbation of second order. -/
def sobNorm_op (A : Fin 3 → E → G →L[ℝ] E) (f : E → E) (y : E) : E :=
  lap f y + ∑ i, A i y (grad (sobNorm_d i f) y)

theorem sobNorm_d_support (i : Fin 3) (f : E → E) : tsupport (sobNorm_d i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (ee i)

theorem sobNorm_grad_off {f : E → E} {x : E} (hx : x ∉ tsupport f) : grad f x = 0 := by
  rw [bridge_grad_eq, fderiv_of_notMem_tsupport ℝ hx, map_zero]

theorem sobNorm_grad_support (f : E → E) : tsupport (grad f) ⊆ tsupport f :=
  closure_minimal (fun _ hx => by_contra fun h => hx (sobNorm_grad_off h)) (isClosed_tsupport f)

theorem sobNorm_op_off (A : Fin 3 → E → G →L[ℝ] E) {f : E → E} {x : E} (hx : x ∉ tsupport f) :
    sobNorm_op A f x = 0 := by
  have h1 : ∀ i, x ∉ tsupport (sobNorm_d i f) := fun i h => hx (sobNorm_d_support i f h)
  have h2 : lap f x = 0 := Finset.sum_eq_zero fun i _ => by
    rw [fderiv_of_notMem_tsupport ℝ (h1 i)]
    rfl
  rw [sobNorm_op, h2, zero_add]
  exact Finset.sum_eq_zero fun i _ => by rw [sobNorm_grad_off (h1 i), map_zero]

/-- The gradient commutes with partial derivatives. -/
theorem sobNorm_grad_partial {f : E → E} (hf : ContDiff ℝ ∞ f) (v x : E) :
    fderiv ℝ (grad f) x v = grad (fun y => fderiv ℝ f y v) x := by
  have h1 : grad f = fun y => bridge_gradL (fderiv ℝ f y) := funext fun y => bridge_grad_eq f y
  rw [h1, bridge_fderiv_clm bridge_gradL (bridge_smooth_fderiv hf), bridge_grad_eq]
  congr 1
  ext1 w
  rw [bridge_partial_partial hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) v w

section Elliptic

variable {A : Fin 3 → E → G →L[ℝ] E} {W K : Set E} {f : E → E}

theorem sobNorm_d_smooth (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (sobNorm_d i f) :=
  bridge_smooth_partial hf (ee i)

theorem sobNorm_term_smooth (hW : IsOpen W) {B : E → G →L[ℝ] E} (hB : ContDiffOn ℝ ∞ B W)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ W) (i : Fin 3) (L : (G →L[ℝ] E) →L[ℝ] G →L[ℝ] E) :
    ContDiff ℝ ∞ (fun y => L (B y) (grad (sobNorm_d i f) y)) :=
  sobNorm_smooth_cut L hW hB (bridge_grad_smooth (sobNorm_d_smooth hf i))
    ((sobNorm_grad_support _).trans ((sobNorm_d_support i f).trans hs))

theorem sobNorm_op_smooth (hW : IsOpen W) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) W)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ W) : ContDiff ℝ ∞ (sobNorm_op A f) :=
  (bridge_lap_smooth hf).add (ContDiff.sum fun i _ =>
    sobNorm_term_smooth hW (hA i) hf hs i (ContinuousLinearMap.id ℝ _))

/-- The operator applied to a partial derivative: in the remaining terms a derivative falls on
a coefficient. -/
theorem sobNorm_op_partial (hW : IsOpen W) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) W)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ W) (i : Fin 3) (x : E) :
    sobNorm_op A (sobNorm_d i f) x = fderiv ℝ (sobNorm_op A f) x (ee i)
      + ∑ j, (-(ContinuousLinearMap.id ℝ (G →L[ℝ] E))) (fderiv ℝ (A j) x (ee i))
          (grad (sobNorm_d j f) x) := by
  by_cases hx : x ∈ tsupport f
  · have hg : ∀ j, ContDiff ℝ ∞ (grad (sobNorm_d j f)) := fun j =>
      bridge_grad_smooth (sobNorm_d_smooth hf j)
    have h1 : ∀ j, HasFDerivAt (A j) (fderiv ℝ (A j) x) x := fun j =>
      (((hA j).contDiffAt (hW.mem_nhds (hs hx))).differentiableAt (by simp)).hasFDerivAt
    have h2 : ∀ j, HasFDerivAt (grad (sobNorm_d j f)) (fderiv ℝ (grad (sobNorm_d j f)) x) x :=
      fun j => ((hg j).differentiable (by simp) x).hasFDerivAt
    have h3 : HasFDerivAt (lap f) (fderiv ℝ (lap f) x) x :=
      ((bridge_lap_smooth hf).differentiable (by simp) x).hasFDerivAt
    have h4 : HasFDerivAt (sobNorm_op A f) _ x :=
      h3.add (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (h1 j).clm_apply (h2 j))
    have h5 : ∀ j, fderiv ℝ (grad (sobNorm_d j f)) x (ee i)
        = grad (sobNorm_d j (sobNorm_d i f)) x := fun j => by
      rw [sobNorm_grad_partial (sobNorm_d_smooth hf j)]
      congr 1
      exact funext fun y => bridge_partial_comm hf (ee j) (ee i) y
    have h6 : fderiv ℝ (sobNorm_op A f) x (ee i) = fderiv ℝ (lap f) x (ee i)
        + ∑ j, (A j x (grad (sobNorm_d j (sobNorm_d i f)) x)
          + fderiv ℝ (A j) x (ee i) (grad (sobNorm_d j f) x)) := by
      rw [h4.fderiv, add_apply, sum_apply]
      simp only [← h5]
      rfl
    have h7 : ∀ j, (-(ContinuousLinearMap.id ℝ (G →L[ℝ] E))) (fderiv ℝ (A j) x (ee i))
        (grad (sobNorm_d j f) x) = -(fderiv ℝ (A j) x (ee i) (grad (sobNorm_d j f) x)) :=
      fun j => rfl
    rw [h6, sobNorm_op, show lap (sobNorm_d i f) x = _ from bridge_lap_partial hf (ee i) x]
    simp only [h7, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel
  · have h1 : ∀ j, x ∉ tsupport (sobNorm_d j f) := fun j h => hx (sobNorm_d_support j f h)
    have h2 : sobNorm_op A f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
      exact sobNorm_op_off A hy
    rw [sobNorm_op_off A (h1 i), h2.fderiv_eq]
    simp [fun j => sobNorm_grad_off (h1 j)]

/-- The estimate of order two, with a constant that does not depend on the coefficients. -/
theorem sobNorm_elliptic_zero (hA : ∀ i, ∀ y ∈ W, ‖A i y‖ ≤ 1 / 6) (hW : IsOpen W)
    (hAs : ∀ i, ContDiffOn ℝ ∞ (A i) W) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ W)
    (hc : HasCompactSupport f) :
    eLpNorm (iteratedFDeriv ℝ 2 f) 2 (volume : Measure E)
      ≤ (18 : ℝ≥0) * eLpNorm (sobNorm_op A f) 2 volume := by
  set l := eLpNorm (lap f) 2 (volume : Measure E)
  set p := eLpNorm (sobNorm_op A f) 2 (volume : Measure E)
  have hl : l ≠ ⊤ := ((flow_continuous_lap hf).memLp_of_hasCompactSupport
    (flow_compact_lap hc)).eLpNorm_ne_top
  have hgm : ∀ i, AEStronglyMeasurable (grad (sobNorm_d i f)) (volume : Measure E) := fun i =>
    (bridge_grad_smooth (sobNorm_d_smooth hf i)).continuous.aestronglyMeasurable
  have h1 : l ≤ p + 2⁻¹ * l := by
    have h2 := sobNorm_sum_bound (Finset.univ : Finset (Option (Fin 3)))
      (fun o => o.elim 1 fun _ => 1 / 6) (u := lap f)
      (v := fun o x => o.elim ‖sobNorm_op A f x‖ fun i => ‖grad (sobNorm_d i f) x‖)
      (flow_continuous_lap hf).aestronglyMeasurable fun x => ?_
    · refine h2.trans ?_
      rw [Fintype.sum_option]
      refine add_le_add ?_ ?_
      · simp only [Option.elim_none, ENNReal.coe_one, one_mul]
        exact (eLpNorm_norm _
          (sobNorm_op_smooth hW hAs hf hs).continuous.aestronglyMeasurable).le
      · simp only [Option.elim_some]
        refine (Finset.sum_le_sum fun i _ => mul_le_mul_right
          ((eLpNorm_norm _ (hgm i)).le.trans (sobNorm_partial_le hf hc i)) _).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_left (le_of_eq ?_) _
        rw [show ((3 : ℕ) : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_mul,
          show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp]
        congr 1
        norm_num
    · rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, NNReal.coe_one, one_mul]
      have h3 : lap f x = sobNorm_op A f x - ∑ i, A i x (grad (sobNorm_d i f) x) := by
        rw [sobNorm_op, add_sub_cancel_right]
      conv_lhs => rw [h3]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le_of_le _ fun i _ => ?_))
      by_cases hx : x ∈ W
      · refine ((A i x).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        simpa using hA i x hx
      · rw [sobNorm_grad_off fun h => hx (hs (sobNorm_d_support i f h)), map_zero, norm_zero]
        positivity
  have h4 : l ≤ 2 * p := by
    have hp : 2⁻¹ * l ≠ ⊤ := ENNReal.mul_ne_top (by simp) hl
    have h5 : 2⁻¹ * l + 2⁻¹ * l = l := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    have h6 : 2⁻¹ * l ≤ p := by
      refine (ENNReal.add_le_add_iff_right hp).1 ?_
      rw [h5]
      exact h1
    calc l = 2 * (2⁻¹ * l) := by rw [two_mul, h5]
      _ ≤ 2 * p := mul_le_mul_right h6 _
  refine (sobNorm_hess hf hc).trans ((mul_le_mul_right h4 _).trans (le_of_eq ?_))
  rw [← mul_assoc]
  norm_num

end Elliptic

/-- The norm of a partial derivative. -/
theorem sobNorm_d_le (m : ℕ) {f : E → E} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    sobE m (sobNorm_d i f)
      ≤ (‖ContinuousLinearMap.apply ℝ E (ee i)‖₊ : ℝ≥0) * sobE (m + 1) f := by
  refine (sobNorm_clm (ContinuousLinearMap.apply ℝ E (ee i)) (bridge_smooth_fderiv hf) m).trans
    (mul_le_mul_right ?_ _)
  rw [sobNorm_succ hf]
  exact le_self_add

/-- The partial derivatives control the derivative. -/
theorem sobNorm_fderiv_le (m : ℕ) : ∃ C : ℝ≥0, ∀ f : E → E, ContDiff ℝ ∞ f →
    sobE m (fderiv ℝ f) ≤ C * ∑ i, sobE m (sobNorm_d i f) := by
  set S : Fin 3 → E →L[ℝ] E →L[ℝ] E := fun i =>
    StrongDual.smulRightL ℝ E E (EuclideanSpace.proj i)
  refine ⟨∑ i, ‖S i‖₊, fun f hf => ?_⟩
  have h1 : fderiv ℝ f = fun y => ∑ i, S i (sobNorm_d i f y) := by
    ext1 y
    ext1 v
    conv_lhs => rw [sobNorm_sum_ee v]
    simp [S, sobNorm_d]
  conv_lhs => rw [h1]
  refine (sobNorm_sum _ (fun i => (S i).contDiff.comp (sobNorm_d_smooth hf i)) m).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (sobNorm_clm (S i) (sobNorm_d_smooth hf i) m).trans ?_
  refine mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _
  exact Finset.single_le_sum (f := fun i => ‖S i‖₊) (fun _ _ => zero_le) (Finset.mem_univ i)

/-- One step of the induction: the operator applied to a partial derivative. -/
theorem sobNorm_op_step {A : Fin 3 → E → G →L[ℝ] E} {W K : Set E} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) W) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ f : E → E, ContDiff ℝ ∞ f → tsupport f ⊆ K → ∀ i,
      sobE m (sobNorm_op A (sobNorm_d i f))
        ≤ C * (sobE (m + 1) (sobNorm_op A f) + sobE (m + 2) f) := by
  set L : (G →L[ℝ] E) →L[ℝ] G →L[ℝ] E := -(ContinuousLinearMap.id ℝ (G →L[ℝ] E))
  have hB : ∀ i j, ContDiffOn ℝ ∞ (fun x => fderiv ℝ (A j) x (ee i)) W := fun i j =>
    ((hA j).fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const
  have h1 := fun i j => sobNorm_smooth_mul L m hW hK hKW (hB i j)
  choose C hC using h1
  set c : Fin 3 → ℝ≥0 := fun i => ‖ContinuousLinearMap.apply ℝ E (ee i)‖₊
  refine ⟨∑ i, (c i + ∑ j, C i j * (‖bridge_gradL‖₊ * c j)), fun f hf hfK i => ?_⟩
  have hfW := hfK.trans hKW
  set T := sobE (m + 1) (sobNorm_op A f) + sobE (m + 2) f
  have h2 : sobNorm_op A (sobNorm_d i f) = fun x => sobNorm_d i (sobNorm_op A f) x
      + ∑ j, L (fderiv ℝ (A j) x (ee i)) (grad (sobNorm_d j f) x) :=
    funext (sobNorm_op_partial hW hA hf hfW i)
  have h3 : ∀ j, ContDiff ℝ ∞ (fun x => L (fderiv ℝ (A j) x (ee i)) (grad (sobNorm_d j f) x)) :=
    fun j => sobNorm_term_smooth hW (hB i j) hf hfW j L
  have hP := sobNorm_op_smooth hW hA hf hfW
  have h4 : ∀ j, sobE m (fun x => L (fderiv ℝ (A j) x (ee i)) (grad (sobNorm_d j f) x))
      ≤ (C i j * (‖bridge_gradL‖₊ * c j) : ℝ≥0) * T := fun j => by
    have hd := sobNorm_d_smooth hf j
    refine (hC i j _ (bridge_grad_smooth hd)
      ((sobNorm_grad_support _).trans ((sobNorm_d_support j f).trans hfK))).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (sobNorm_clm bridge_gradL (bridge_smooth_fderiv hd) m).trans (mul_le_mul_right ?_ _)
    have h5 : sobE m (fderiv ℝ (sobNorm_d j f)) ≤ sobE (m + 1) (sobNorm_d j f) := by
      rw [sobNorm_succ hd]
      exact le_self_add
    exact h5.trans ((sobNorm_d_le (m + 1) hf j).trans (mul_le_mul_right le_add_self _))
  have h6 : sobE m (sobNorm_op A (sobNorm_d i f))
      ≤ (c i + ∑ j, C i j * (‖bridge_gradL‖₊ * c j) : ℝ≥0) * T := by
    rw [h2, ENNReal.coe_add, ENNReal.ofNNReal_finsetSum, add_mul, Finset.sum_mul]
    refine (sobNorm_add (sobNorm_d_smooth hP i) (ContDiff.sum fun j _ => h3 j) m).trans
      (add_le_add ?_ ((sobNorm_sum _ h3 m).trans (Finset.sum_le_sum fun j _ => h4 j)))
    exact (sobNorm_d_le m hP i).trans (mul_le_mul_right le_self_add _)
  refine h6.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _)
  exact Finset.single_le_sum (f := fun i => c i + ∑ j, C i j * (‖bridge_gradL‖₊ * c j))
    (fun _ _ => zero_le) (Finset.mem_univ i)

theorem sobNorm_elliptic {A : Fin 3 → E → G →L[ℝ] E} {W K : Set E} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) W)
    (hs : ∀ i, ∀ y ∈ W, ‖A i y‖ ≤ 1 / 6) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ f : E → E, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      sobE (m + 2) f ≤ C * (sobE m (sobNorm_op A f) + sobE (m + 1) f) := by
  induction m with
  | zero =>
    refine ⟨18, fun f hf hfK => ?_⟩
    have hc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hfK
    have h1 := sobNorm_elliptic_zero hs hW hA hf (hfK.trans hKW) hc
    have h2 : sobE 0 (sobNorm_op A f) = eLpNorm (sobNorm_op A f) 2 (volume : Measure E) := by
      rw [← sobNorm_zero_eq (sobNorm_op_smooth hW hA hf (hfK.trans hKW))]
      simp [sobE]
    have h3 : sobE (0 + 2) f
        = sobE (0 + 1) f + eLpNorm (iteratedFDeriv ℝ 2 f) 2 (volume : Measure E) :=
      Finset.sum_range_succ _ 2
    rw [h3, h2, mul_add, add_comm]
    exact add_le_add h1 (le_mul_of_one_le_left zero_le (by norm_num))
  | succ m ih =>
    obtain ⟨C₁, h1⟩ := ih
    obtain ⟨C₂, h2⟩ := sobNorm_op_step hW hK hKW hA m
    obtain ⟨C₃, h3⟩ := sobNorm_fderiv_le (m + 2)
    set c : Fin 3 → ℝ≥0 := fun i => ‖ContinuousLinearMap.apply ℝ E (ee i)‖₊
    refine ⟨C₃ * ∑ i, C₁ * (C₂ + c i) + 1, fun f hf hfK => ?_⟩
    set T := sobE (m + 1) (sobNorm_op A f) + sobE (m + 1 + 1) f
    have h4 : ∀ i, sobE (m + 2) (sobNorm_d i f) ≤ (C₁ * (C₂ + c i) : ℝ≥0) * T := fun i => by
      refine (h1 _ (sobNorm_d_smooth hf i) ((sobNorm_d_support i f).trans hfK)).trans ?_
      rw [ENNReal.coe_mul, mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [ENNReal.coe_add, add_mul]
      exact add_le_add (h2 f hf hfK i)
        ((sobNorm_d_le (m + 1) hf i).trans (mul_le_mul_right le_add_self _))
    have h5 : eLpNorm f 2 (volume : Measure E) ≤ T := by
      rw [← sobNorm_zero_eq hf]
      exact (sobNorm_term_le (Nat.zero_le _) f).trans le_add_self
    rw [show m + 1 + 2 = m + 2 + 1 from rfl, sobNorm_succ hf, ENNReal.coe_add, ENNReal.coe_one,
      add_mul, one_mul]
    refine add_le_add ((h3 f hf).trans ?_) h5
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => h4 i

/-- The elliptic estimate. There is one `θ` for all orders `m`. -/
theorem sobE_elliptic : ∃ θ : ℝ, 0 < θ ∧ ∀ (m : ℕ) (A : Fin 3 → E → G →L[ℝ] E) (W K : Set E),
    IsOpen W → IsCompact K → K ⊆ W → (∀ i, ContDiffOn ℝ ∞ (A i) W) →
    (∀ i, ∀ y ∈ W, ‖A i y‖ ≤ θ) →
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → E, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      sobE (m + 2) f ≤ ENNReal.ofReal C *
        (sobE m (fun y => lap f y + ∑ i, A i y (grad (fun z => fderiv ℝ f z (ee i)) y))
          + sobE (m + 1) f) := by
  refine ⟨1 / 6, by norm_num, fun m A W K hW hK hKW hA hs => ?_⟩
  obtain ⟨C, hC⟩ := sobNorm_elliptic hW hK hKW hA hs m
  obtain ⟨C', h0, h1⟩ := sobNorm_real C
  exact ⟨C', h0, fun f hf hfK => (hC f hf hfK).trans (mul_le_mul_left h1 _)⟩

end ClosedNS.Flat
