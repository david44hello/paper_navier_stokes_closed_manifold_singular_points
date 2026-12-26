-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelChart.Base
public import ClosedNS.LevelChart.Formula

/-!
# All orders in a chart, by induction

A smooth solenoidal field that is `J^m x`, cut off in a chart, has derivatives up to order `m` that
are bounded by the norm of `x`. The step from `m` and `m + 1` to `m + 2` is the elliptic estimate.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

namespace Flat

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {W K : Set E}

theorem levelChart_dom_clm (m : ℕ) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {a : E → F →L[ℝ] F'} (ha : ContDiffOn ℝ ∞ a W) :
    levelChart_Dom (levelChart_T K F) (fun g => sobE m fun y => a y (g y)) (sobE m) :=
  levelChart_dom_smooth m hW hK hKW (ContinuousLinearMap.id ℝ (F →L[ℝ] F')) ha

theorem levelChart_clm_mem (hW : IsOpen W) (hKW : K ⊆ W) {a : E → F →L[ℝ] F'}
    (ha : ContDiffOn ℝ ∞ a W) {g : E → F} (hg : g ∈ levelChart_T K F) :
    (fun y => a y (g y)) ∈ levelChart_T K F' :=
  levelChart_mul_mem hW hKW (ContinuousLinearMap.id ℝ (F →L[ℝ] F')) ha hg

theorem levelChart_dom_fun (m : ℕ) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a W) :
    levelChart_Dom (levelChart_T K F) (fun g => sobE m fun y => a y • g y) (sobE m) :=
  levelChart_dom_smooth m hW hK hKW (ContinuousLinearMap.lsmul ℝ ℝ) ha

theorem levelChart_fun_mem (hW : IsOpen W) (hKW : K ⊆ W) {a : E → ℝ}
    (ha : ContDiffOn ℝ ∞ a W) {g : E → F} (hg : g ∈ levelChart_T K F) :
    (fun y => a y • g y) ∈ levelChart_T K F :=
  levelChart_mul_mem hW hKW (ContinuousLinearMap.lsmul ℝ ℝ) ha hg

theorem levelChart_dom_three {ι : Type*} {s : Set ι} (m : ℕ) {f f₁ f₂ f₃ : ι → E → F}
    {n : ι → ℝ≥0∞} (hf : ∀ i ∈ s, f i = fun y => f₁ i y + f₂ i y + f₃ i y)
    (h₁ : ∀ i ∈ s, ContDiff ℝ ∞ (f₁ i)) (h₂ : ∀ i ∈ s, ContDiff ℝ ∞ (f₂ i))
    (h₃ : ∀ i ∈ s, ContDiff ℝ ∞ (f₃ i)) (d₁ : levelChart_Dom s (fun i => sobE m (f₁ i)) n)
    (d₂ : levelChart_Dom s (fun i => sobE m (f₂ i)) n)
    (d₃ : levelChart_Dom s (fun i => sobE m (f₃ i)) n) :
    levelChart_Dom s (fun i => sobE m (f i)) n := by
  refine levelChart_dom_trans (levelChart_dom_of_le fun i hi => ?_)
    (levelChart_dom_add (levelChart_dom_add d₁ d₂) d₃)
  rw [hf i hi]
  exact (levelChart_sobE_add m ((h₁ i hi).add (h₂ i hi)) (h₃ i hi)).trans
    (add_le_add (levelChart_sobE_add m (h₁ i hi) (h₂ i hi)) le_rfl)

theorem levelChart_dom_order_one {ι : Type*} {s : Set ι} {f : ι → E → F} {n : ι → ℝ≥0∞}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (h₀ : levelChart_Dom s (fun i => eLpNorm (f i) 2 volume) n)
    (h₁ : levelChart_Dom s (fun i => eLpNorm (fderiv ℝ (f i)) 2 volume) n) :
    levelChart_Dom s (fun i => sobE 1 (f i)) n := by
  refine levelChart_dom_trans (levelChart_dom_of_le fun i hi => ?_) (levelChart_dom_add h₀ h₁)
  rw [levelChart_sobE_succ 0 (hf i hi),
    levelChart_sobE_zero ((hf i hi).fderiv_right (m := ∞) (by simp))]

end Flat

open Flat (levelChart_Dom levelChart_T sobE)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {𝓜 : EnergyModel M} {J : 𝓜.H →L[ℝ] 𝓜.H} {T N D' : ℝ → 𝓜.H →L[ℝ] 𝓜.H}
  {U : 𝓜.V ≃ₗᵢ[ℝ] 𝓜.H}

/-- The pairs of a smooth solenoidal field `u` and an element `x` with `u = J^m x`. -/
def levelChart_S (J : 𝓜.H →L[ℝ] 𝓜.H) (m : ℕ) : Set (Sol M × 𝓜.H) :=
  {i | 𝓜.toH i.1 = (J ^ m) i.2}

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem levelChart_l2Sq_eq (u : Sol M) : l2Sq u.1 = ‖𝓜.toH u‖ₑ ^ 2 := by
  rw [levelChart_l2Sq u.2.1, ← levelChart_norm_zero (𝓜 := 𝓜),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- A bound of the square integral as a comparison of norms. -/
theorem levelChart_dom_sq {ι F : Type*} [NormedAddCommGroup F] {s : Set ι} {f : ι → E → F}
    (hf : ∀ i ∈ s, Continuous (f i)) {C : ℝ} {n : ι → ℝ≥0∞}
    (h : ∀ i ∈ s, ∫⁻ y, ‖f i y‖ₑ ^ 2 ≤ ENNReal.ofReal C * n i ^ 2) :
    levelChart_Dom s (fun i => eLpNorm (f i) 2 volume) n := by
  refine ⟨(√C).toNNReal, fun i hi => levelChart_eLpNorm_le
    (Flat.levelChart_meas (hf i hi)) ((h i hi).trans ?_)⟩
  gcongr
  rw [← ENNReal.ofReal, ← ENNReal.ofReal_pow (Real.sqrt_nonneg C)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total 0 C with h0 | h0
  · rw [Real.sq_sqrt h0]
  · exact h0.trans (sq_nonneg _)

theorem levelChart_P_zero (h : IsScaledChart p ℓ ρ A Φ G) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ) :
    levelChart_Dom (levelChart_S J 0) (fun i => sobE 0 (levelChart_cut ℓ ρ Φ G χ i.1.1))
      fun i => ‖i.2‖ₑ := by
  obtain ⟨C, hC, hb⟩ := levelChart_base_zero h hχ hs
  refine Flat.levelChart_dom_trans (Flat.levelChart_dom_of_le (Y := fun i =>
    eLpNorm (levelChart_cut ℓ ρ Φ G χ i.1.1) 2 volume) fun i _ => ?_)
    (levelChart_dom_sq (C := C) (fun i _ => ?_) fun i hi => ?_)
  · rw [Flat.levelChart_sobE_zero (levelChart_cut_mem h hχ hs i.1.2.1).1]
  · exact (levelChart_cut_mem h hχ hs i.1.2.1).1.continuous
  · refine (hb i.1.1 i.1.2.1).1.trans (le_of_eq ?_)
    rw [levelChart_l2Sq_eq (𝓜 := 𝓜), show 𝓜.toH i.1 = i.2 from hi]

theorem levelChart_S_one {i : Sol M × 𝓜.H} (hi : i ∈ levelChart_S J 1) : 𝓜.toH i.1 = J i.2 := by
  have h2 : 𝓜.toH i.1 = (J ^ 1) i.2 := hi
  rwa [pow_one] at h2

theorem levelChart_one_l2 (hF : IsRootFlow J T N D') {i : Sol M × 𝓜.H}
    (hi : i ∈ levelChart_S J 1) : l2Sq i.1.1 ≤ ‖i.2‖ₑ ^ 2 := by
  have h1 : ‖𝓜.toH i.1‖ₑ ≤ ‖i.2‖ₑ := by
    refine eNorm_le_iff_norm_le.2 ?_
    have h2 : 𝓜.toH i.1 = (J ^ 1) i.2 := hi
    rw [h2]
    exact levelChart_pow_norm hF 1 i.2
  rw [levelChart_l2Sq_eq (𝓜 := 𝓜)]
  gcongr

theorem levelChart_one_grad (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) {C : ℝ}
    (hC : 0 < C) (hg : ∀ u : VF M, IsSmooth u → gradSq u ≤ ENNReal.ofReal (C * fullEnergy u))
    {i : Sol M × 𝓜.H} (hi : i ∈ levelChart_S J 1) :
    gradSq i.1.1 ≤ ENNReal.ofReal C * ‖i.2‖ₑ ^ 2 := by
  have h1 := hg i.1.1 i.1.2.1
  rw [levelChart_fullEnergy i.1 (levelChart_twoInner_continuous i.1.2.1 i.1.2.1),
    ← levelChart_norm_one hF hU (levelChart_S_one hi), ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h1
  exact h1

/-- The derivative of the cut off field. -/
theorem levelChart_one_fderiv (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v))
    (h : IsScaledChart p ℓ ρ A Φ G) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ) :
    levelChart_Dom (levelChart_S J 1)
      (fun i => eLpNorm (fderiv ℝ (levelChart_cut ℓ ρ Φ G χ i.1.1)) 2 volume)
      fun i => ‖i.2‖ₑ := by
  obtain ⟨C, hC, hb⟩ := levelChart_base_zero h hχ hs
  obtain ⟨C', hC', hg⟩ := gaffney (M := M)
  refine levelChart_dom_sq (C := C * (C' + 1)) (fun i _ =>
    (levelChart_cut_mem h hχ hs i.1.2.1).1.continuous_fderiv (by simp)) fun i hi => ?_
  have h1 := levelChart_one_grad hF hU hC' hg hi
  have h2 := levelChart_one_l2 hF hi
  calc _ ≤ ENNReal.ofReal C * (gradSq i.1.1 + l2Sq i.1.1) := (hb i.1.1 i.1.2.1).2
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C' * ‖i.2‖ₑ ^ 2 + ‖i.2‖ₑ ^ 2) :=
      mul_le_mul' le_rfl (add_le_add h1 h2)
    _ = _ := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add hC'.le zero_le_one, ENNReal.ofReal_one]
      ring

theorem levelChart_one_field (hF : IsRootFlow J T N D')
    (h : IsScaledChart p ℓ ρ A Φ G) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ) :
    levelChart_Dom (levelChart_S J 1)
      (fun i => eLpNorm (levelChart_cut ℓ ρ Φ G χ i.1.1) 2 volume) fun i => ‖i.2‖ₑ := by
  obtain ⟨C, hC, hb⟩ := levelChart_base_zero h hχ hs
  refine levelChart_dom_sq (C := C) (fun i _ =>
    (levelChart_cut_mem h hχ hs i.1.2.1).1.continuous) fun i hi =>
      (hb i.1.1 i.1.2.1).1.trans ?_
  exact mul_le_mul' le_rfl (levelChart_one_l2 hF hi)

theorem levelChart_P_one (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v))
    (h : IsScaledChart p ℓ ρ A Φ G) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ) :
    levelChart_Dom (levelChart_S J 1) (fun i => sobE 1 (levelChart_cut ℓ ρ Φ G χ i.1.1))
      fun i => ‖i.2‖ₑ :=
  Flat.levelChart_dom_order_one (fun i _ => (levelChart_cut_mem h hχ hs i.1.2.1).1)
    (levelChart_one_field hF h hχ hs) (levelChart_one_fderiv hF hU h hχ hs)

set_option maxHeartbeats 800000 in
/-- The step by two orders. -/
theorem levelChart_step (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v))
    (h : IsScaledChart p ℓ ρ A Φ G) (hsmall : A * ℓ * ρ ≤ 1 / 100) (m : ℕ)
    (h0 : ∀ χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ Φ '' ball 0 ρ →
      levelChart_Dom (levelChart_S J m) (fun i => sobE m (levelChart_cut ℓ ρ Φ G χ i.1.1))
        fun i => ‖i.2‖ₑ)
    (h1 : ∀ χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ Φ '' ball 0 ρ →
      levelChart_Dom (levelChart_S J (m + 1))
        (fun i => sobE (m + 1) (levelChart_cut ℓ ρ Φ G χ i.1.1)) fun i => ‖i.2‖ₑ)
    {χ : M → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ) :
    levelChart_Dom (levelChart_S J (m + 2))
      (fun i => sobE (m + 2) (levelChart_cut ℓ ρ Φ G χ i.1.1)) fun i => ‖i.2‖ₑ := by
  obtain ⟨η, hη, hηs, hη1, hηI⟩ := levelChart_cutoff (isClosed_tsupport χ)
    (h.isOpen_image _ subset_rfl isOpen_ball) hs
  obtain ⟨a, c₂, c₁, c₀, ha, hclose, hc₂, hc₁, hc₀, hform⟩ :=
    levelChart_formula h hsmall hχ hs hη hηs hη1 hηI
  have hKχ := levelChart_K_compact h hs
  have hKη := levelChart_K_compact h hηs
  have hmχ := fun u : Sol M => levelChart_cut_mem h hχ hs u.2.1
  have hmη := fun u : Sol M => levelChart_cut_mem h hη hηs u.2.1
  -- the bounds of order `m + 1` for the pair `(u, J x)`
  have low : ∀ {ζ : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ζ → tsupport ζ ⊆ Φ '' ball 0 ρ →
      levelChart_Dom (levelChart_S J (m + 2))
        (fun i => sobE (m + 1) (levelChart_cut ℓ ρ Φ G ζ i.1.1)) fun i => ‖i.2‖ₑ := by
    intro ζ hζ hζs
    refine Flat.levelChart_dom_trans (Flat.levelChart_dom_comp (h1 ζ hζ hζs)
      (φ := fun i => (i.1, J i.2)) (s := levelChart_S J (m + 2)) fun i hi => ?_)
      (Flat.levelChart_dom_of_le fun i _ => ?_)
    · have h2 : 𝓜.toH i.1 = (J ^ (m + 2)) i.2 := hi
      change 𝓜.toH i.1 = (J ^ (m + 1)) (J i.2)
      rw [h2, show m + 2 = (m + 1) + 1 from rfl, levelChart_pow_add, pow_one]
    · refine eNorm_le_iff_norm_le.2 ?_
      have h2 := levelChart_pow_norm hF 1 i.2
      rwa [pow_one] at h2
  -- the three terms of the operator
  have t₂ : levelChart_Dom (levelChart_S J (m + 2)) (fun i => sobE m fun y =>
      c₂ y • levelChart_cut ℓ ρ Φ G χ (levelChart_op i.1).1 y) fun i => ‖i.2‖ₑ := by
    refine Flat.levelChart_dom_trans (Flat.levelChart_dom_comp
      (Flat.levelChart_dom_fun (F := E) m isOpen_ball hKχ levelChart_K_subset hc₂)
      (φ := fun i : Sol M × 𝓜.H => levelChart_cut ℓ ρ Φ G χ (levelChart_op i.1).1)
      (s := levelChart_S J (m + 2)) fun i _ => hmχ _) ?_
    exact Flat.levelChart_dom_comp (h0 χ hχ hs) (φ := fun i => (levelChart_op i.1, i.2))
      (s := levelChart_S J (m + 2)) fun i hi => levelChart_op_level hF hU hi
  have t₁ : levelChart_Dom (levelChart_S J (m + 2)) (fun i => sobE m fun y =>
      c₁ y (fderiv ℝ (levelChart_cut ℓ ρ Φ G η i.1.1) y)) fun i => ‖i.2‖ₑ := by
    refine Flat.levelChart_dom_trans (Flat.levelChart_dom_comp
      (Flat.levelChart_dom_clm (F := E →L[ℝ] E) (F' := E) m isOpen_ball hKη levelChart_K_subset hc₁)
      (φ := fun i : Sol M × 𝓜.H => fderiv ℝ (levelChart_cut ℓ ρ Φ G η i.1.1))
      (s := levelChart_S J (m + 2)) fun i _ => Flat.levelChart_fderiv_mem (hmη _)) ?_
    refine Flat.levelChart_dom_trans (Flat.levelChart_dom_of_le fun i _ => ?_) (low hη hηs)
    rw [Flat.levelChart_sobE_succ m (hmη i.1).1]
    exact le_add_self
  have t₀ : levelChart_Dom (levelChart_S J (m + 2)) (fun i => sobE m fun y =>
      c₀ y (levelChart_cut ℓ ρ Φ G η i.1.1 y)) fun i => ‖i.2‖ₑ := by
    refine Flat.levelChart_dom_trans (Flat.levelChart_dom_comp
      (Flat.levelChart_dom_clm (F := E) (F' := E) m isOpen_ball hKη levelChart_K_subset hc₀)
      (φ := fun i : Sol M × 𝓜.H => levelChart_cut ℓ ρ Φ G η i.1.1)
      (s := levelChart_S J (m + 2)) fun i _ => hmη _) ?_
    exact Flat.levelChart_dom_trans (Flat.levelChart_dom_of_le fun i _ =>
      Flat.levelChart_sobE_mono (Nat.le_succ m) _) (low hη hηs)
  have tQ : levelChart_Dom (levelChart_S J (m + 2)) (fun i => sobE m
      (Flat.levelChart_Q a (levelChart_cut ℓ ρ Φ G χ i.1.1))) fun i => ‖i.2‖ₑ :=
    Flat.levelChart_dom_three m (fun i _ => funext (hform i.1))
      (fun i _ => (Flat.levelChart_fun_mem isOpen_ball levelChart_K_subset hc₂
        (hmχ (levelChart_op i.1))).1)
      (fun i _ => (Flat.levelChart_clm_mem isOpen_ball levelChart_K_subset hc₁
        (Flat.levelChart_fderiv_mem (hmη i.1))).1)
      (fun i _ => (Flat.levelChart_clm_mem isOpen_ball levelChart_K_subset hc₀ (hmη i.1)).1)
      t₂ t₁ t₀
  exact Flat.levelChart_dom_trans (Flat.levelChart_dom_comp
    (Flat.levelChart_elliptic ha hclose hKχ m)
    (φ := fun i : Sol M × 𝓜.H => levelChart_cut ℓ ρ Φ G χ i.1.1)
    (s := levelChart_S J (m + 2)) fun i _ => hmχ _) (Flat.levelChart_dom_add tQ (low hχ hs))

/-- All orders in one chart. -/
theorem levelChart_all (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v))
    (h : IsScaledChart p ℓ ρ A Φ G) (hsmall : A * ℓ * ρ ≤ 1 / 100) (m : ℕ) :
    ∀ χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ Φ '' ball 0 ρ →
      levelChart_Dom (levelChart_S J m) (fun i => sobE m (levelChart_cut ℓ ρ Φ G χ i.1.1))
        fun i => ‖i.2‖ₑ := by
  induction m using Nat.twoStepInduction with
  | zero => exact fun χ hχ hs => levelChart_P_zero h hχ hs
  | one => exact fun χ hχ hs => levelChart_P_one hF hU h hχ hs
  | more m h0 h1 => exact fun χ hχ hs => levelChart_step hF hU h hsmall m h0 h1 hχ hs

end ClosedNS
