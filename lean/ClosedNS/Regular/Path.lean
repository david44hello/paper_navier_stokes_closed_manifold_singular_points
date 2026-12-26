-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Joint smoothness from smoothness in time with values in a scale of spaces

A linear map sends elements of a space `W` to smooth functions with compact support. If the
derivatives of order `k` are bounded in the norm of the space of level `m` for `k + 2 ≤ m`, then
a path that is smooth in time at every level gives a function that is smooth in time and space.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff BoundedContinuousFunction

noncomputable section

namespace ClosedNS

set_option linter.unusedSectionVars false

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a function given by a differentiable path of bounded functions. -/
theorem regular_path_deriv {I : Set ℝ} (A : H →L[ℝ] (X →ᵇ F)) {Y : ℝ → H} {Y' : H} {t : ℝ}
    (hY : HasDerivWithinAt Y Y' I t) {y : X} {B B' : X →L[ℝ] F} (hB : HasFDerivAt (A (Y t)) B y)
    (hB' : HasFDerivAt (A Y') B' y) :
    HasFDerivWithinAt (fun z : ℝ × X => A (Y z.1) z.2)
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (A Y' y) + B ∘L ContinuousLinearMap.snd ℝ ℝ X)
      (I ×ˢ univ) (t, y) := by
  have h1 : HasFDerivWithinAt (fun z : ℝ × X => A (Y t) z.2) (B ∘L ContinuousLinearMap.snd ℝ ℝ X)
      (I ×ˢ univ) (t, y) :=
    (HasFDerivAt.comp (t, y) (f := fun z : ℝ × X => z.2) hB hasFDerivAt_snd).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun z : ℝ × X => (z.1 - t) • A Y' z.2)
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (A Y' y)) (I ×ˢ univ) (t, y) := by
    have h3 : HasFDerivAt (fun z : ℝ × X => A Y' z.2) (B' ∘L ContinuousLinearMap.snd ℝ ℝ X)
        (t, y) := HasFDerivAt.comp (t, y) (f := fun z : ℝ × X => z.2) hB' hasFDerivAt_snd
    have h4 : HasFDerivAt (fun z : ℝ × X => z.1 - t) (ContinuousLinearMap.fst ℝ ℝ X) (t, y) :=
      hasFDerivAt_fst.sub_const t
    have h5 := h4.fun_smul h3
    simp only [sub_self, zero_smul, zero_add] at h5
    exact h5.hasFDerivWithinAt
  have h3 : HasFDerivWithinAt (fun z : ℝ × X => A (Y z.1 - Y t - (z.1 - t) • Y') z.2)
      (0 : ℝ × X →L[ℝ] F) (I ×ˢ univ) (t, y) := by
    rw [hasFDerivWithinAt_iff_isLittleO]
    have h4 := (hasDerivWithinAt_iff_isLittleO.1 hY)
    have h5 : Tendsto (fun z : ℝ × X => z.1) (𝓝[I ×ˢ univ] (t, y)) (𝓝[I] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (continuous_fst.tendsto (t, y)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using hz.1
    have h6 := h4.comp_tendsto h5
    have h7 : (fun z : ℝ × X => A (Y z.1 - Y t - (z.1 - t) • Y') z.2)
        =O[𝓝[I ×ˢ univ] (t, y)] fun z => Y z.1 - Y t - (z.1 - t) • Y' := by
      refine Asymptotics.IsBigO.of_bound ‖A‖ (Eventually.of_forall fun z => ?_)
      exact ((A _).norm_coe_le_norm z.2).trans (A.le_opNorm _)
    have h8 : (fun z : ℝ × X => z.1 - t) =O[𝓝[I ×ˢ univ] (t, y)] fun z => z - (t, y) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
      rw [one_mul]
      exact norm_fst_le (z - (t, y))
    have h9 := (h7.trans_isLittleO h6).trans_isBigO h8
    refine h9.congr_left fun z => ?_
    simp
  have h := (h2.fun_add h1).fun_add h3
  rw [add_zero] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_) ?_
  · change _ = (z.1 - t) • A Y' z.2 + A (Y t) z.2 + A (Y z.1 - Y t - (z.1 - t) • Y') z.2
    rw [map_sub, map_sub, map_smul]
    change _ = (z.1 - t) • A Y' z.2 + A (Y t) z.2
      + (A (Y z.1) z.2 - A (Y t) z.2 - (z.1 - t) • A Y' z.2)
    abel
  · simp

/-- The first variable of a multilinear map, separated from the others. -/
def regular_curry (X F : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => X) F →L[ℝ]
      X →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => X) F :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => X) F).toContinuousLinearEquiv

theorem regular_curry_smooth (k n : ℕ) : ContDiff ℝ n
    (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => X) F => f.curryLeft) := by
  have h := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => X) F)
    (F := X →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => X) F) (n := n) (regular_curry X F k)
  exact h

theorem regular_curry_uniform (k : ℕ) : UniformContinuous
    (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => X) F => f.curryLeft) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => X) F).isometry.uniformContinuous

/-- A path of functions whose derivatives in space are given by bounded maps is smooth. -/
theorem regular_path_smooth {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {m : ℕ}
    (P : ∀ k : ℕ, H →L[ℝ] (X →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin k => X) F))
    (hP : ∀ k, k + 3 ≤ m → ∀ x y, HasFDerivAt (P k x) (P (k + 1) x y).curryLeft y) :
    ∀ n k : ℕ, k + n + 2 ≤ m → ∀ Y : ℝ → H, ContDiffOn ℝ ∞ Y I →
      ContDiffOn ℝ n (fun z : ℝ × X => P k (Y z.1) z.2) (I ×ˢ univ) := by
  intro n
  induction n with
  | zero =>
    intro k _ Y hY
    refine contDiffOn_zero.2 ?_
    have h0 : ContinuousOn (fun z : ℝ × X => Y z.1) (I ×ˢ univ) :=
      hY.continuousOn.comp continuousOn_fst fun z hz => hz.1
    have h1 : ContinuousOn (fun z : ℝ × X => (P k (Y z.1), z.2)) (I ×ˢ univ) :=
      ((P k).continuous.comp_continuousOn h0).prodMk continuousOn_snd
    exact continuous_eval.comp_continuousOn h1
  | succ n ih =>
    intro k hk Y hY
    have hS : UniqueDiffOn ℝ (I ×ˢ (univ : Set X)) := hI.prod uniqueDiffOn_univ
    have hY' : ContDiffOn ℝ ∞ (derivWithin Y I) I :=
      ((contDiffOn_infty_iff_derivWithin hI).1 hY).2
    have hd : ∀ z ∈ I ×ˢ (univ : Set X), HasFDerivWithinAt (fun z : ℝ × X => P k (Y z.1) z.2)
        ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (P k (derivWithin Y I z.1) z.2)
          + (P (k + 1) (Y z.1) z.2).curryLeft ∘L ContinuousLinearMap.snd ℝ ℝ X)
        (I ×ˢ univ) z := by
      rintro ⟨t, y⟩ hz
      exact regular_path_deriv (P k)
        ((hY.differentiableOn (by simp) t hz.1).hasDerivWithinAt) (hP k (by omega) _ y)
        (hP k (by omega) _ y)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hS]
    refine ⟨fun z hz => (hd z hz).differentiableWithinAt, by simp, ?_⟩
    have h1 := ih k (by omega) _ hY'
    have h2 := ih (k + 1) (by omega) Y hY
    have h3 : ContDiffOn ℝ n (fun z : ℝ × X => (P (k + 1) (Y z.1) z.2).curryLeft) (I ×ˢ univ) :=
      (regular_curry_smooth k n).comp_contDiffOn h2
    have h4 : ContDiffOn ℝ n (fun z : ℝ × X =>
        (ContinuousLinearMap.fst ℝ ℝ X).smulRight (P k (derivWithin Y I z.1) z.2)
          + (P (k + 1) (Y z.1) z.2).curryLeft ∘L ContinuousLinearMap.snd ℝ ℝ X) (I ×ˢ univ) :=
      (contDiffOn_const.smulRight h1).add (h3.clm_comp contDiffOn_const)
    exact h4.congr fun z hz => (hd z hz).fderivWithin (hS z hz)

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [CompleteSpace F]

/-- The pairs of an element of `W` and its preimage under the map `J`. -/
def regular_pairs (e : W →ₗ[ℝ] H) (J : H →L[ℝ] H) : Submodule ℝ (W × H) :=
  LinearMap.eqLocus (e ∘ₗ LinearMap.fst ℝ W H) (J.toLinearMap ∘ₗ LinearMap.snd ℝ W H)

theorem regular_pairs_dense {e : W →ₗ[ℝ] H} {J : H →L[ℝ] H} (h : Dense {x : H | ∃ u, e u = J x}) :
    DenseRange (LinearMap.snd ℝ W H ∘ₗ (regular_pairs e J).subtype) := by
  refine h.mono ?_
  rintro x ⟨u, hu⟩
  exact ⟨⟨(u, x), hu⟩, rfl⟩

/-- The derivatives of order `k` as bounded functions. -/
def regular_jet (L : W →ₗ[ℝ] (X → F)) (hL : ∀ u, ContDiff ℝ ∞ (L u))
    (hc : ∀ u, HasCompactSupport (L u)) (k : ℕ) :
    W →ₗ[ℝ] (X →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin k => X) F) where
  toFun u := BoundedContinuousFunction.ofNormedAddCommGroup (iteratedFDeriv ℝ k (L u))
    ((hL u).continuous_iteratedFDeriv (by exact_mod_cast le_top))
    (((hL u).continuous_iteratedFDeriv (m := k)
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((hc u).iteratedFDeriv k)).choose
    (((hL u).continuous_iteratedFDeriv (m := k)
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((hc u).iteratedFDeriv k)).choose_spec
  map_add' u v := by
    ext1 y
    change iteratedFDeriv ℝ k (L (u + v)) y
      = iteratedFDeriv ℝ k (L u) y + iteratedFDeriv ℝ k (L v) y
    rw [map_add, iteratedFDeriv_add ((hL u).of_le (by exact_mod_cast le_top))
      ((hL v).of_le (by exact_mod_cast le_top))]
    rfl
  map_smul' r u := by
    ext1 y
    change iteratedFDeriv ℝ k (L (r • u)) y = r • iteratedFDeriv ℝ k (L u) y
    rw [map_smul, iteratedFDeriv_const_smul_apply
      ((hL u).contDiffAt.of_le (by exact_mod_cast le_top))]

theorem regular_jet_apply (L : W →ₗ[ℝ] (X → F)) (hL : ∀ u, ContDiff ℝ ∞ (L u))
    (hc : ∀ u, HasCompactSupport (L u)) (k : ℕ) (u : W) (y : X) :
    regular_jet L hL hc k u y = iteratedFDeriv ℝ k (L u) y := rfl

/-- The extension of a linear map by density. -/
def regular_extend {R G : Type*} [AddCommGroup R] [Module ℝ R] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (s : R →ₗ[ℝ] H) (f : R →ₗ[ℝ] (X →ᵇ G)) :
    H →L[ℝ] (X →ᵇ G) := f.extendOfNorm s

theorem regular_extend_eq {R G : Type*} [AddCommGroup R] [Module ℝ R] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {s : R →ₗ[ℝ] H} {f : R →ₗ[ℝ] (X →ᵇ G)} (hs : DenseRange s)
    (h : ∃ C : ℝ, ∀ a, ‖f a‖ ≤ C * ‖s a‖) (a : R) : regular_extend s f (s a) = f a :=
  LinearMap.extendOfNorm_eq hs h a

/-- The function of time and space given by a path that is smooth at every level is smooth. -/
theorem regular_path_joint {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (e : W →ₗ[ℝ] H)
    (J : ℕ → H →L[ℝ] H) (L : W →ₗ[ℝ] (X → F)) (hL : ∀ u, ContDiff ℝ ∞ (L u))
    (hc : ∀ u, HasCompactSupport (L u)) (hdense : ∀ m, Dense {x : H | ∃ u, e u = J m x})
    (hbound : ∀ m k, k + 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ u x, e u = J m x →
      ∀ y, ‖iteratedFDeriv ℝ k (L u) y‖ ≤ C * ‖x‖) {w : ℝ → W}
    (hw : ∀ m, ∃ Y : ℝ → H, ContDiffOn ℝ ∞ Y I ∧ ∀ t ∈ I, e (w t) = J m (Y t)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => L (w z.1) z.2) (I ×ˢ univ) := by
  refine contDiffOn_infty.2 fun n => ?_
  obtain ⟨Y, hY, hYw⟩ := hw (n + 2)
  set R := regular_pairs e (J (n + 2)) with hR
  set s : R →ₗ[ℝ] H := LinearMap.snd ℝ W H ∘ₗ R.subtype with hs
  set f : ∀ k : ℕ, R →ₗ[ℝ] (X →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin k => X) F) :=
    fun k => regular_jet L hL hc k ∘ₗ LinearMap.fst ℝ W H ∘ₗ R.subtype with hf
  have hsd : DenseRange s := regular_pairs_dense (hdense (n + 2))
  have hfb : ∀ k, k + 2 ≤ n + 2 → ∃ C : ℝ, ∀ a : R, ‖f k a‖ ≤ C * ‖s a‖ := by
    intro k hk
    obtain ⟨C, hC0, hC⟩ := hbound (n + 2) k hk
    refine ⟨C, fun a => ?_⟩
    exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun y => hC a.1.1 a.1.2 a.2 y
  set P : ∀ k : ℕ, H →L[ℝ] (X →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin k => X) F) :=
    fun k => regular_extend s (f k) with hPdef
  have hPe : ∀ k, k + 2 ≤ n + 2 → ∀ a : R, P k (s a) = f k a := fun k hk a =>
    regular_extend_eq hsd (hfb k hk) a
  have hP : ∀ k, k + 3 ≤ n + 2 → ∀ x y, HasFDerivAt (P k x) (P (k + 1) x y).curryLeft y := by
    intro k hk x
    obtain ⟨a, ha, hax⟩ := mem_closure_iff_seq_limit.1 (hsd x)
    choose b hb using ha
    have h1 : ∀ j y, HasFDerivAt (P k (a j)) (P (k + 1) (a j) y).curryLeft y := by
      intro j y
      rw [← hb j, hPe k (by omega), hPe (k + 1) (by omega)]
      have h2 : DifferentiableAt ℝ (iteratedFDeriv ℝ k (L (b j).1.1)) y :=
        ((hL (b j).1.1).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) y
      have h3 := h2.hasFDerivAt
      rw [fderiv_iteratedFDeriv] at h3
      exact h3
    have h2 : TendstoUniformly (fun j y => (P (k + 1) (a j) y).curryLeft)
        (fun y => (P (k + 1) x y).curryLeft) atTop := by
      have h3 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
        (((P (k + 1)).continuous.tendsto x).comp hax)
      exact (regular_curry_uniform k).comp_tendstoUniformly h3
    have h3 : ∀ y, Tendsto (fun j => P k (a j) y) atTop (𝓝 (P k x y)) := fun y =>
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
        (((P k).continuous.tendsto x).comp hax)).tendsto_at y
    exact hasFDerivAt_of_tendstoUniformly h2 h1 h3
  have hmain := regular_path_smooth hI (m := n + 2) P hP n 0 (by omega) Y hY
  have h5 : ContDiffOn ℝ n (fun z : ℝ × X => (P 0 (Y z.1) z.2) 0) (I ×ˢ univ) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => X) F 0).contDiff.comp_contDiffOn hmain
  refine h5.congr fun z hz => ?_
  have h6 := hPe 0 (by omega) ⟨(w z.1, Y z.1), hYw z.1 hz.1⟩
  have h7 : P 0 (Y z.1) = regular_jet L hL hc 0 (w z.1) := h6
  rw [h7, regular_jet_apply, iteratedFDeriv_zero_apply]

end ClosedNS
