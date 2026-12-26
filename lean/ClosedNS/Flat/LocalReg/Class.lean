-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.LocalReg.Comm

/-!
# The Sobolev classes

`localReg_H m f` says that `f` is square integrable, vanishes far away, and has mollifications
that are bounded in the norm of order `m`. The class is closed under sums and under
multiplication by smooth coefficients, and the commutator with mollification is bounded on it.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

variable {F F₁ F₂ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- The Sobolev class of order `m`. -/
structure localReg_H (m : ℕ) (f : E → F) : Prop where
  memLp : MemLp f 2 volume
  support : ∃ R : ℝ, ∀ x, R < ‖x‖ → f x = 0
  bound : ∃ C : ℝ≥0, ∀ n, localReg_N m (localReg_moll n f) ≤ C

theorem localReg_moll_compact (n : ℕ) {f : E → F} (hf : ∃ R : ℝ, ∀ x, R < ‖x‖ → f x = 0) :
    HasCompactSupport (localReg_moll n f) := by
  obtain ⟨R, hR⟩ := hf
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + 1)) fun x hx => ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact localReg_moll_support n hR hx

omit [NormedSpace ℝ F] in
theorem localReg_far {f : E → F} (hc : HasCompactSupport f) :
    ∃ R : ℝ, ∀ x, R < ‖x‖ → f x = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : E)
  refine ⟨R, fun x hx => by_contra fun h => ?_⟩
  have := hR (subset_tsupport f h)
  rw [mem_closedBall_zero_iff] at this
  exact absurd this (not_le.2 hx)

/-- A linear operator that is bounded from `L²` and from order `m` on smooth fields is bounded
with the second constant on the class. -/
theorem localReg_lim [CompleteSpace F₁] {m k : ℕ} {T : (E → F₁) → E → F₂} {B C D : ℝ≥0}
    {f : E → F₁} (hf : MemLp f 2 volume) (hR : ∃ R : ℝ, ∀ x, R < ‖x‖ → f x = 0)
    (hD : ∀ n, localReg_N m (localReg_moll n f) ≤ D)
    (hT : ∀ g, MemLp g 2 volume → ContDiff ℝ ∞ (T g))
    (hsub : ∀ g h, MemLp g 2 volume → MemLp h 2 volume →
      T (fun x => g x - h x) = fun x => T g x - T h x)
    (hB : ∀ g, MemLp g 2 volume → localReg_N k (T g) ≤ B * eLpNorm g 2 volume)
    (hC : ∀ g, ContDiff ℝ ∞ g → HasCompactSupport g → localReg_N k (T g) ≤ C * localReg_N m g) :
    localReg_N k (T f) ≤ C * D := by
  have h1 : ∀ n, localReg_N k (T f)
      ≤ B * eLpNorm (fun x => localReg_moll n f x - f x) 2 volume + C * D := fun n => by
    have hn := localReg_moll_memLp n hf
    have h2 : T f = fun x => T (localReg_moll n f) x - T (fun x => localReg_moll n f x - f x) x := by
      rw [hsub _ _ hn hf]
      exact funext fun x => (sub_sub_cancel _ _).symm
    rw [h2, add_comm]
    refine (localReg_N_sub k (hT _ hn) (hT _ (hn.sub hf))).trans
      (add_le_add ((hC _ (localReg_moll_smooth n hf) (localReg_moll_compact n hR)).trans ?_)
        (hB _ (hn.sub hf)))
    gcongr
    exact hD n
  have h3 : Tendsto (fun n => B * eLpNorm (fun x => localReg_moll n f x - f x) 2
      (volume : Measure E) + C * D) atTop (𝓝 (B * 0 + C * D)) :=
    (ENNReal.Tendsto.const_mul (localReg_moll_tendsto hf) (Or.inr ENNReal.coe_ne_top)).add_const _
  rw [mul_zero, zero_add] at h3
  exact ge_of_tendsto' h3 h1

theorem localReg_moll_sub (n : ℕ) {f g : E → F} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    localReg_moll n (fun x => f x - g x) = fun x => localReg_moll n f x - localReg_moll n g x :=
  localReg_conv_sub (localReg_ker_ker n) (localReg_locInt hf) (localReg_locInt hg)

theorem localReg_moll_add (n : ℕ) {f g : E → F} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    localReg_moll n (fun x => f x + g x) = fun x => localReg_moll n f x + localReg_moll n g x :=
  localReg_conv_add (localReg_ker_ker n) (localReg_locInt hf) (localReg_locInt hg)

/-- Multiplication by a smooth coefficient with compact support maps the class to itself. -/
theorem localReg_H.mul [CompleteSpace F₁] {m : ℕ} {f : E → F₁} (hf : localReg_H m f)
    {a : E → F₁ →L[ℝ] F₂} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    localReg_H m (fun x => a x (f x)) := by
  obtain ⟨D, hD⟩ := hf.bound
  obtain ⟨C, hC⟩ := localReg_N_mul m ha hc
  obtain ⟨M, hM⟩ := localReg_bdd ha.continuous hc
  refine ⟨localReg_mul_memLp ha hc hf.memLp, ?_, C * D, fun n => ?_⟩
  · obtain ⟨R, hR⟩ := hf.support
    exact ⟨R, fun x hx => by rw [hR x hx, map_zero]⟩
  obtain ⟨B, hB⟩ := localReg_conv_N (F := F₂) m (localReg_ker_ker n)
  rw [ENNReal.coe_mul]
  refine localReg_lim (T := fun g => localReg_moll n fun x => a x (g x)) (B := B * M)
    hf.memLp hf.support hD
    (fun g hg => localReg_moll_smooth n (localReg_mul_memLp ha hc hg)) (fun g h hg hh => ?_)
    (fun g hg => ?_) fun g hg hgc => ?_
  · simp only [map_sub]
    exact localReg_moll_sub n (localReg_mul_memLp ha hc hg) (localReg_mul_memLp ha hc hh)
  · refine (hB _ (localReg_mul_memLp ha hc hg)).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    exact localReg_mul_norm hM ha.continuous hg.aestronglyMeasurable
  · refine (localReg_moll_N m n (ha.clm_apply hg) ?_).trans (hC g hg)
    exact hgc.mono fun x hx h => hx (by simp [h])

/-- The commutator is bounded in one order more, uniformly in the scale. -/
theorem localReg_H.comm [CompleteSpace F₁] [CompleteSpace F₂] {m : ℕ} {f : E → F₁}
    (hf : localReg_H m f) {a : E → F₁ →L[ℝ] F₂} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ C : ℝ≥0, ∀ n, localReg_N (m + 1) (localReg_comm n a f) ≤ C := by
  obtain ⟨D, hD⟩ := hf.bound
  obtain ⟨C, hC⟩ := localReg_comm_N m ha hc
  obtain ⟨C', hC'⟩ := localReg_N_mul (m + 1) ha hc
  obtain ⟨M, hM⟩ := localReg_bdd ha.continuous hc
  refine ⟨C * D, fun n => ?_⟩
  obtain ⟨B, hB⟩ := localReg_conv_N (F := F₂) (m + 1) (localReg_ker_ker n)
  obtain ⟨B', hB'⟩ := localReg_conv_N (F := F₁) (m + 1) (localReg_ker_ker n)
  rw [ENNReal.coe_mul]
  refine localReg_lim (T := localReg_comm n a) (B := C' * B' + B * M) hf.memLp hf.support hD
    (fun g hg => localReg_comm_smooth n ha hc hg) (fun g h hg hh => ?_) (fun g hg => ?_)
    fun g hg hgc => hC n g hg hgc
  · ext1 x
    simp only [localReg_comm, map_sub]
    rw [localReg_moll_sub n hg hh, localReg_moll_sub n (localReg_mul_memLp ha hc hg)
      (localReg_mul_memLp ha hc hh)]
    simp only [map_sub]
    abel
  · have hs := localReg_moll_smooth n hg
    have hag := localReg_mul_memLp ha hc hg
    refine (localReg_N_sub _ (ha.clm_apply hs) (localReg_moll_smooth n hag)).trans ?_
    rw [ENNReal.coe_add, add_mul, ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    refine add_le_add ((hC' _ hs).trans ?_) ((hB _ hag).trans ?_)
    · gcongr
      exact hB' g hg
    · gcongr
      exact localReg_mul_norm hM ha.continuous hg.aestronglyMeasurable

theorem localReg_H.mono {m k : ℕ} (h : m ≤ k) {f : E → F} (hf : localReg_H k f) :
    localReg_H m f :=
  ⟨hf.memLp, hf.support, hf.bound.imp fun _ hC n => (localReg_N_mono h _).trans (hC n)⟩

theorem localReg_H.add {m : ℕ} {f g : E → F} (hf : localReg_H m f) (hg : localReg_H m g) :
    localReg_H m (fun x => f x + g x) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  obtain ⟨R, hR⟩ := hf.support
  obtain ⟨S, hS⟩ := hg.support
  refine ⟨hf.memLp.add hg.memLp, ⟨max R S, fun x hx => ?_⟩, C + D, fun n => ?_⟩
  · rw [hR x ((le_max_left _ _).trans_lt hx), hS x ((le_max_right _ _).trans_lt hx), add_zero]
  · rw [localReg_moll_add n hf.memLp hg.memLp, ENNReal.coe_add]
    exact (localReg_N_add m (localReg_moll_smooth n hf.memLp)
      (localReg_moll_smooth n hg.memLp)).trans (add_le_add (hC n) (hD n))

theorem localReg_H.sub {m : ℕ} {f g : E → F} (hf : localReg_H m f) (hg : localReg_H m g) :
    localReg_H m (fun x => f x - g x) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  obtain ⟨R, hR⟩ := hf.support
  obtain ⟨S, hS⟩ := hg.support
  refine ⟨hf.memLp.sub hg.memLp, ⟨max R S, fun x hx => ?_⟩, C + D, fun n => ?_⟩
  · rw [hR x ((le_max_left _ _).trans_lt hx), hS x ((le_max_right _ _).trans_lt hx), sub_zero]
  · rw [localReg_moll_sub n hf.memLp hg.memLp, ENNReal.coe_add]
    exact (localReg_N_sub m (localReg_moll_smooth n hf.memLp)
      (localReg_moll_smooth n hg.memLp)).trans (add_le_add (hC n) (hD n))

theorem localReg_H.clm [CompleteSpace F₁] [CompleteSpace F₂] {m : ℕ} {f : E → F₁}
    (hf : localReg_H m f) (L : F₁ →L[ℝ] F₂) : localReg_H m (fun x => L (f x)) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨R, hR⟩ := hf.support
  refine ⟨L.comp_memLp' hf.memLp, ⟨R, fun x hx => by rw [hR x hx, map_zero]⟩, ‖L‖₊ * C,
    fun n => ?_⟩
  rw [localReg_moll, localReg_conv_clm (localReg_ker_ker n) L (localReg_locInt hf.memLp),
    ENNReal.coe_mul]
  refine (localReg_N_clm L m (localReg_moll_smooth n hf.memLp)).trans ?_
  gcongr
  exact hC n

theorem localReg_H.sum {ι : Type*} {m : ℕ} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i, localReg_H m (f i)) (h0 : localReg_H m (fun _ : E => (0 : F))) :
    localReg_H m (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

/-- Smooth fields with compact support belong to every class. -/
theorem localReg_H_smooth (m : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    localReg_H m f := by
  refine ⟨localReg_memLp hf hc, localReg_far hc, (localReg_N m f).toNNReal, fun n => ?_⟩
  rw [ENNReal.coe_toNNReal (localReg_N_lt_top m hf hc).ne]
  exact localReg_moll_N m n hf hc

/-- Square integrable fields with bounded support form the class of order zero. -/
theorem localReg_H_zero {f : E → F} (hf : MemLp f 2 volume)
    (hR : ∃ R : ℝ, ∀ x, R < ‖x‖ → f x = 0) : localReg_H 0 f := by
  refine ⟨hf, hR, (eLpNorm f 2 (volume : Measure E)).toNNReal, fun n => ?_⟩
  rw [ENNReal.coe_toNNReal hf.eLpNorm_lt_top.ne]
  exact localReg_moll_le n hf

theorem localReg_moll_WD (n : ℕ) {f g : E → F} (hf : MemLp f 2 volume) {i : Fin 3}
    (hw : localReg_WD i f g) : localReg_d i (localReg_moll n f) = localReg_moll n g := by
  rw [localReg_moll, localReg_conv_d (localReg_ker_ker n) (localReg_locInt hf)]
  exact localReg_conv_weak (localReg_ker_ker n) hw

/-- A weak derivative of a field of order `m + 1` has order `m`. -/
theorem localReg_H.weak {m : ℕ} {f g : E → F} (hf : localReg_H (m + 1) f) {i : Fin 3}
    (hw : localReg_WD i f g) (hg : MemLp g 2 volume) (hR : ∃ R : ℝ, ∀ x, R < ‖x‖ → g x = 0) :
    localReg_H m g := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨hg, hR, C, fun n => ?_⟩
  rw [← localReg_moll_WD n hf.memLp hw]
  exact (localReg_N_d m _ i).trans (hC n)

/-- A field whose weak derivatives have order `m` has order `m + 1`. -/
theorem localReg_H_succ {m : ℕ} {f : E → F} (hf : localReg_H 0 f) {g : Fin 3 → E → F}
    (hw : ∀ i, localReg_WD i f (g i)) (hg : ∀ i, localReg_H m (g i)) : localReg_H (m + 1) f := by
  obtain ⟨C, hC⟩ := hf.bound
  choose D hD using fun i => (hg i).bound
  refine ⟨hf.memLp, hf.support, C + ∑ i, D i, fun n => ?_⟩
  rw [localReg_N, ENNReal.coe_add, ENNReal.ofNNReal_finsetSum]
  refine add_le_add (hC n) (Finset.sum_le_sum fun i _ => ?_)
  rw [localReg_moll_WD n hf.memLp (hw i)]
  exact hD i n

end ClosedNS.Flat
