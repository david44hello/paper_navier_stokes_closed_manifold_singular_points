-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defs
public import ClosedNS.Flat.LocalReg.Induct

/-!
# Weak solutions of elliptic systems are smooth

Interior regularity for systems in divergence form whose principal part is close to the
Laplacian in every component, with smooth coefficients.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS.Flat

/-- A coefficient that is smooth on an open set, multiplied by a cutoff function, is smooth on
the whole space. -/
theorem localReg_cut_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E → F}
    {W : Set E} (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ W) : ContDiff ℝ ∞ (fun y => χ y • a y) :=
  sobNorm_smooth_cut (ContinuousLinearMap.lsmul ℝ ℝ).flip hW ha hχ hs

theorem localReg_cut_compact {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E → F)
    {χ : E → ℝ} (hχ : HasCompactSupport χ) : HasCompactSupport (fun y => χ y • a y) :=
  hχ.smul_right

/-- Cutoff functions between two balls. -/
theorem localReg_exists_cut {r s : ℝ} (hr : 0 < r) (hs : r < s) : ∃ χ : E → ℝ,
    localReg_Cut (ball 0 s) χ ∧ (∀ y ∈ ball (0 : E) r, χ y = 1) ∧ ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := by
  let β : ContDiffBump (0 : E) := ⟨r, (r + s) / 2, hr, by linarith⟩
  refine ⟨fun y => β y, ⟨β.contDiff, β.hasCompactSupport, ?_⟩, fun y hy =>
    β.one_of_mem_closedBall (ball_subset_closedBall hy), fun y => ⟨β.nonneg, β.le_one⟩⟩
  exact β.tsupport_eq.subset.trans (closedBall_subset_ball (by change (r + s) / 2 < s; linarith))

theorem localReg_indicator_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E)
    (φ : E → ℝ) (g : E → F) (y : E) :
    φ y • S.indicator g y = S.indicator (fun y => φ y • g y) y := by
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy, indicator_of_mem hy]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]

/-- The system on the ball of radius four, with coefficients cut off outside the ball of radius
three, is a system on the whole space. -/
theorem localReg_sys_of_weak {A : E → G →L[ℝ] G} {b : E → G →L[ℝ] E} {c : E → E →L[ℝ] G}
    {e : E → E →L[ℝ] E} {f w : E → E} {Dw : E → G} {χ : E → ℝ}
    (hχ : ∀ y ∈ ball (0 : E) 3, χ y = 1)
    (hco : localReg_Coef (fun y => χ y • (A y - 1)) (fun y => χ y • b y) (fun y => χ y • c y)
      (fun y => χ y • e y) (fun y => χ y • f y))
    (hw : MemLp w 2 (volume.restrict (ball 0 4))) (hDw : MemLp Dw 2 (volume.restrict (ball 0 4)))
    (hweak : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 4 → ∀ i,
      ∫ y in ball 0 4, (fderiv ℝ ψ y (ee i)) • w y = - ∫ y in ball 0 4, ψ y • Dw y i)
    (heqn : ∀ ψ : E → E, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 4 →
      ∫ y in ball 0 4, (inner ℝ (A y (Dw y)) (grad ψ y) + inner ℝ (b y (Dw y)) (ψ y)
        + inner ℝ (c y (w y)) (grad ψ y) + inner ℝ (e y (w y)) (ψ y))
        = ∫ y in ball 0 4, inner ℝ (f y) (ψ y)) :
    localReg_Sys (ball 0 3) ((ball 0 4).indicator w) ((ball 0 4).indicator Dw)
      (localReg_V (fun y => χ y • (A y - 1)) (fun y => χ y • c y) ((ball 0 4).indicator w)
        ((ball 0 4).indicator Dw))
      (localReg_U (fun y => χ y • b y) (fun y => χ y • e y) ((ball 0 4).indicator w)
        ((ball 0 4).indicator Dw)) (fun y => χ y • f y) := by
  have h34 : ball (0 : E) 3 ⊆ ball 0 4 := ball_subset_ball (by norm_num)
  have hw' := (memLp_indicator_iff_restrict (p := 2)
    (measurableSet_ball (x := (0 : E)) (ε := 4)).nullMeasurableSet).2 hw
  have hDw' :=
    (memLp_indicator_iff_restrict (p := 2)
      (measurableSet_ball (x := (0 : E)) (ε := 4)).nullMeasurableSet).2 hDw
  refine ⟨hw', hDw', (hDw'.add (localReg_mul_memLp hco.B_smooth hco.B_compact hDw')).add
      (localReg_mul_memLp hco.c_smooth hco.c_compact hw'),
    (localReg_mul_memLp hco.b_smooth hco.b_compact hDw').add
      (localReg_mul_memLp hco.e_smooth hco.e_compact hw'),
    localReg_memLp hco.f_smooth hco.f_compact, fun ψ hψ hc hs i => ?_, fun ψ hψ hc hs => ?_⟩
  · have h1 := hweak ψ hψ hc (hs.trans h34) i
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball] at h1
    have h2 : ∀ y, ψ y • (ball (0 : E) 4).indicator Dw y i
        = (ball (0 : E) 4).indicator (fun y => ψ y • Dw y i) y := fun y => by
      by_cases hy : y ∈ ball (0 : E) 4
      · rw [indicator_of_mem hy, indicator_of_mem hy]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, PiLp.zero_apply, smul_zero]
    simp only [localReg_indicator_smul, h2]
    exact h1
  · have h1 := heqn ψ hψ hc (hs.trans h34)
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball] at h1
    have hoff : ∀ y, y ∉ ball (0 : E) 3 → ψ y = 0 ∧ grad ψ y = 0 := fun y hy =>
      ⟨image_eq_zero_of_notMem_tsupport fun h => hy (hs h), sobNorm_grad_off fun h => hy (hs h)⟩
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans
      (h1.trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
    · beta_reduce
      by_cases hy : y ∈ ball (0 : E) 3
      · simp only [localReg_V, localReg_U, indicator_of_mem (h34 hy), hχ y hy, one_smul]
        have h3 : Dw y + (A y - 1) (Dw y) = A y (Dw y) := add_sub_cancel (Dw y) (A y (Dw y))
        rw [h3, inner_add_left, inner_add_left]
        ring
      · obtain ⟨h3, h4⟩ := hoff y hy
        rw [h3, h4, inner_zero_right, inner_zero_right, add_zero]
        by_cases hy4 : y ∈ ball (0 : E) 4
        · simp only [indicator_of_mem hy4, h3, h4, inner_zero_right, add_zero]
        · rw [indicator_of_notMem hy4]
    · beta_reduce
      by_cases hy : y ∈ ball (0 : E) 3
      · rw [indicator_of_mem (h34 hy), hχ y hy, one_smul]
      · rw [(hoff y hy).1, inner_zero_right]
        by_cases hy4 : y ∈ ball (0 : E) 4
        · rw [indicator_of_mem hy4, (hoff y hy).1, inner_zero_right]
        · rw [indicator_of_notMem hy4]

/-- The coefficients multiplied by the cutoff function. -/
theorem localReg_coef_cut {A : E → G →L[ℝ] G} {b : E → G →L[ℝ] E} {c : E → E →L[ℝ] G}
    {e : E → E →L[ℝ] E} {f : E → E} {χ : E → ℝ} (hχ : localReg_Cut (ball 0 4) χ)
    (hA : ContDiffOn ℝ ∞ A (ball 0 4)) (hb : ContDiffOn ℝ ∞ b (ball 0 4))
    (hc : ContDiffOn ℝ ∞ c (ball 0 4)) (he : ContDiffOn ℝ ∞ e (ball 0 4))
    (hf : ContDiffOn ℝ ∞ f (ball 0 4)) :
    localReg_Coef (fun y => χ y • (A y - 1)) (fun y => χ y • b y) (fun y => χ y • c y)
      (fun y => χ y • e y) (fun y => χ y • f y) where
  B_smooth := localReg_cut_smooth (a := fun y => A y - 1) isOpen_ball
    (hA.sub contDiffOn_const) hχ.smooth hχ.support
  B_compact := localReg_cut_compact (fun y => A y - 1) hχ.compact
  b_smooth := localReg_cut_smooth isOpen_ball hb hχ.smooth hχ.support
  b_compact := localReg_cut_compact b hχ.compact
  c_smooth := localReg_cut_smooth isOpen_ball hc hχ.smooth hχ.support
  c_compact := localReg_cut_compact c hχ.compact
  e_smooth := localReg_cut_smooth isOpen_ball he hχ.smooth hχ.support
  e_compact := localReg_cut_compact e hχ.compact
  f_smooth := localReg_cut_smooth isOpen_ball hf hχ.smooth hχ.support
  f_compact := localReg_cut_compact f hχ.compact

theorem localReg_cut_bound {A : E → G →L[ℝ] G} {θ : ℝ} (hθ : 0 ≤ θ) {χ : E → ℝ}
    (hχ : localReg_Cut (ball 0 4) χ) (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (hA : ∀ y ∈ ball (0 : E) 4, ‖A y - 1‖ ≤ θ) (y : E) : ‖χ y • (A y - 1)‖ ≤ θ := by
  by_cases hy : y ∈ ball (0 : E) 4
  · rw [norm_smul, Real.norm_of_nonneg (hχ01 y).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 y).2).trans (hA y hy)
  · rw [norm_smul, image_eq_zero_of_notMem_tsupport fun h => hy (hχ.support h), norm_zero,
      zero_mul]
    exact hθ

/-- There is a number `θ > 0` such that weak solutions `w`, with weak gradient `Dw`, of a system with
smooth coefficients and principal part within `θ` of the Laplacian are smooth inside. -/
theorem weak_smooth : ∃ θ : ℝ, 0 < θ ∧ ∀ (A : E → G →L[ℝ] G) (b : E → G →L[ℝ] E)
    (c : E → E →L[ℝ] G) (e : E → E →L[ℝ] E) (f w : E → E) (Dw : E → G),
    ContDiffOn ℝ ∞ A (ball 0 4) → ContDiffOn ℝ ∞ b (ball 0 4) → ContDiffOn ℝ ∞ c (ball 0 4) →
    ContDiffOn ℝ ∞ e (ball 0 4) → ContDiffOn ℝ ∞ f (ball 0 4) →
    (∀ y ∈ ball (0 : E) 4, ‖A y - 1‖ ≤ θ) →
    MemLp w 2 (volume.restrict (ball 0 4)) → MemLp Dw 2 (volume.restrict (ball 0 4)) →
    (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 4 → ∀ i,
      ∫ y in ball 0 4, (fderiv ℝ ψ y (ee i)) • w y = - ∫ y in ball 0 4, ψ y • Dw y i) →
    (∀ ψ : E → E, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 4 →
      ∫ y in ball 0 4, (inner ℝ (A y (Dw y)) (grad ψ y) + inner ℝ (b y (Dw y)) (ψ y)
        + inner ℝ (c y (w y)) (grad ψ y) + inner ℝ (e y (w y)) (ψ y))
        = ∫ y in ball 0 4, inner ℝ (f y) (ψ y)) →
    ∃ w' : E → E, ContDiffOn ℝ ∞ w' (ball 0 2) ∧ w =ᵐ[volume.restrict (ball 0 2)] w' := by
  obtain ⟨θ, hθ, hall⟩ := localReg_all
  refine ⟨θ, hθ, fun A b c e f w Dw hA hb hc he hf hAθ hw hDw hweak heqn => ?_⟩
  obtain ⟨χ, hχ, hχ1, hχ01⟩ := localReg_exists_cut (r := 3) (s := 4) (by norm_num) (by norm_num)
  have hco := localReg_coef_cut hχ hA hb hc he hf
  have hBθ := localReg_cut_bound hθ.le hχ hχ01 hAθ
  have hsys := localReg_sys_of_weak hχ1 hco hw hDw hweak heqn
  obtain ⟨ζ, hζ, hζ1, -⟩ := localReg_exists_cut (r := 2) (s := 3) (by norm_num) (by norm_num)
  obtain ⟨v, hv, hzv⟩ := localReg_smooth_of_H fun m =>
    (hall _ _ _ _ _ _ _ _ hco hBθ hsys m ζ hζ).1
  refine ⟨v, hv.contDiffOn, (ae_restrict_iff' measurableSet_ball).2 ?_⟩
  filter_upwards [hzv] with y hy hy2
  rw [← hy, hζ1 y hy2, one_smul,
    indicator_of_mem (ball_subset_ball (by norm_num) hy2)]

end ClosedNS.Flat
