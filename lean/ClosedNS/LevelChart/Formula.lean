-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelChart.ChartOp
public import ClosedNS.LevelChart.Powers
public import ClosedNS.LevelChart.FlatElliptic

/-!
# The second order operator on a field that is cut off in a chart

For a smooth solenoidal field `u` and a cutoff function `χ` in a chart, a scalar second order
operator close to the Laplacian sends `χ u` to a multiple of `χ (d* d u + u)` plus terms of first
order in `u`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

namespace Flat

/-- The entry of the identity matrix. -/
def levelChart_delta (i j : Fin 3) : ℝ := if i = j then 1 else 0

theorem levelChart_delta_cof (i j : Fin 3) :
    levelChart_delta (i + 1) (j + 1) * levelChart_delta (i + 2) (j + 2)
      - levelChart_delta (i + 1) (j + 2) * levelChart_delta (i + 2) (j + 1)
      = levelChart_delta i j := by
  fin_cases i <;> fin_cases j <;> simp [levelChart_delta]

theorem levelChart_delta_abs (i j : Fin 3) : |levelChart_delta i j| ≤ 1 := by
  rw [levelChart_delta]
  split_ifs <;> simp

theorem levelChart_cof_near {T : E →L[ℝ] E} (hT : ‖T - 1‖ ≤ 1 / 100) (i j : Fin 3) :
    |levelChart_cof T i j - levelChart_delta i j| ≤ 1 / 12 := by
  have h1 : ∀ i j, |T (ee j) i - levelChart_delta i j| ≤ 1 / 100 := by
    intro i j
    have h2 : T (ee j) i - levelChart_delta i j = (T - 1) (ee j) i := by
      simp [levelChart_delta, ee]
    rw [h2, ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ i).trans (((T - 1).le_opNorm _).trans ?_)
    rw [flow_norm_ee, mul_one]
    exact hT
  rw [← levelChart_delta_cof i j, levelChart_cof]
  have a1 := h1 (i + 1) (j + 1)
  have a2 := h1 (i + 2) (j + 2)
  have a3 := h1 (i + 1) (j + 2)
  have a4 := h1 (i + 2) (j + 1)
  have d1 := levelChart_delta_abs (i + 1) (j + 1)
  have d2 := levelChart_delta_abs (i + 2) (j + 2)
  have d3 := levelChart_delta_abs (i + 1) (j + 2)
  have d4 := levelChart_delta_abs (i + 2) (j + 1)
  generalize T (ee (j + 1)) (i + 1) = t1 at *
  generalize T (ee (j + 2)) (i + 2) = t2 at *
  generalize T (ee (j + 2)) (i + 1) = t3 at *
  generalize T (ee (j + 1)) (i + 2) = t4 at *
  generalize levelChart_delta (i + 1) (j + 1) = e1 at *
  generalize levelChart_delta (i + 2) (j + 2) = e2 at *
  generalize levelChart_delta (i + 1) (j + 2) = e3 at *
  generalize levelChart_delta (i + 2) (j + 1) = e4 at *
  have m : ∀ {a b r s : ℝ}, |a| ≤ r → |b| ≤ s → 0 ≤ r → |a * b| ≤ r * s := by
    intro a b r s ha hb hr
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hr
  have p1 := m a1 d2 (by norm_num)
  have p2 := m d1 a2 (by norm_num)
  have p3 := m a1 a2 (by norm_num)
  have p4 := m a3 d4 (by norm_num)
  have p5 := m d3 a4 (by norm_num)
  have p6 := m a3 a4 (by norm_num)
  rw [abs_le] at p1 p2 p3 p4 p5 p6 ⊢
  constructor <;> nlinarith

theorem levelChart_cof_smooth {W : Set E} {T : E → E →L[ℝ] E} (hT : ContDiffOn ℝ ∞ T W)
    (i j : Fin 3) : ContDiffOn ℝ ∞ (fun y => levelChart_cof (T y) i j) W := by
  have h1 : ∀ i j, ContDiffOn ℝ ∞ (fun y => T y (ee j) i) W := fun i j =>
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hT.clm_apply contDiffOn_const)
  exact ((h1 _ _).mul (h1 _ _)).sub ((h1 _ _).mul (h1 _ _))

theorem levelChart_smul_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {W : Set E}
    {c : E → ℝ} {T : E → X} (hc : ContDiffOn ℝ ∞ c W) (hT : ContDiffOn ℝ ∞ T W) :
    ContDiffOn ℝ ∞ (fun y => c y • T y) W := hc.smul hT

/-- Second derivatives of a product. -/
theorem levelChart_pd_smul {W : Set E} (hW : IsOpen W) {r : E → ℝ} {v w : E → E}
    (hr : ContDiff ℝ ∞ r) (hv : ContDiffOn ℝ ∞ v W) (hw : ∀ y ∈ W, w y = r y • v y) (i j : Fin 3)
    {y : E} (hy : y ∈ W) : levelChart_pd i (levelChart_pd j w) y
      = r y • fderiv ℝ (fderiv ℝ v) y (ee i) (ee j)
        + (levelChart_pd i r y • fderiv ℝ v y (ee j) + levelChart_pd j r y • fderiv ℝ v y (ee i))
        + levelChart_pd i (levelChart_pd j r) y • v y := by
  have hvd : ∀ z ∈ W, HasFDerivAt v (fderiv ℝ v z) z := fun z hz =>
    ((hv.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hrd : ∀ z, HasFDerivAt r (fderiv ℝ r z) z := fun z =>
    ((hr.differentiable (by simp)) z).hasFDerivAt
  have h1 : levelChart_pd j w =ᶠ[𝓝 y] fun z => r z • fderiv ℝ v z (ee j)
      + levelChart_pd j r z • v z := by
    filter_upwards [hW.mem_nhds hy] with z hz
    have h2 : w =ᶠ[𝓝 z] fun x => r x • v x := by
      filter_upwards [hW.mem_nhds hz] with x hx
      exact hw x hx
    rw [levelChart_pd, h2.fderiv_eq, ((hrd z).fun_smul (hvd z hz)).fderiv]
    rfl
  have h3 : HasFDerivAt (fun z => fderiv ℝ v z (ee j))
      ((ContinuousLinearMap.apply ℝ E (ee j)) ∘L fderiv ℝ (fderiv ℝ v) y) y :=
    (ContinuousLinearMap.apply ℝ E (ee j)).hasFDerivAt.comp y
      (((levelChart_fderiv_smooth hW hv).contDiffAt (hW.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (levelChart_pd j r) (fderiv ℝ (levelChart_pd j r) y) y :=
    (((levelChart_pd_smooth j hr).differentiable (by simp)) y).hasFDerivAt
  rw [levelChart_pd, h1.fderiv_eq,
    (((hrd y).fun_smul h3).fun_add (h4.fun_smul (hvd y hy))).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, levelChart_pd]
  module

end Flat

open Flat (ee levelChart_pd levelChart_cof levelChart_delta)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem levelChart_near_one (h : IsScaledChart p ℓ ρ A Φ G) (hsmall : A * ℓ * ρ ≤ 1 / 100) {y : E}
    (hy : y ∈ ball 0 ρ) : ‖G y - 1‖ ≤ 1 / 100 := by
  refine (h.close y hy).trans (le_trans ?_ hsmall)
  have h1 : ‖y‖ ≤ ρ := (mem_ball_zero_iff.1 hy).le
  have h2 := mul_pos h.const_pos h.scale_pos
  gcongr

/-- The principal part of the operator `d* d + 1` in a chart. -/
theorem levelChart_principal (h : IsScaledChart p ℓ ρ A Φ G) (u : Sol M) {y : E}
    (hy : y ∈ ball 0 ρ) :
    ∑ i, ∑ j, levelChart_cof (G y) i j
        • fderiv ℝ (fderiv ℝ (hat ℓ Φ G u.1)) y (ee i) (ee j)
      = dens G y ^ 2 • (Flat.levelChart_R1 (mat G) y (fderiv ℝ (hat ℓ Φ G u.1) y)
        + Flat.levelChart_R0 (mat G) y (hat ℓ Φ G u.1 y) + ℓ ^ 2 • hat ℓ Φ G u.1 y
        - ℓ ^ 2 • hat ℓ Φ G (levelChart_op u).1 y) := by
  have hs := chart_hat_smooth h u.2.1
  have hdiv : ∀ y ∈ ball (0 : E) ρ, Flat.divg (hat ℓ Φ G u.1) y = 0 := fun y hy => by
    rw [chart_hat_divg h u.2.1 hy, u.2.2, mul_zero]
  have h1 := Flat.levelChart_curl_curl isOpen_ball (β := fun z => (dens G z)⁻¹) h.smooth_G
    (levelChart_dens_inv h) h.symm hs hdiv hy
  have h2 := levelChart_hat_op h u.2.1 hy
  have h3 : hat ℓ Φ G (levelChart_op u).1 y = hat ℓ Φ G (codiff (rot u.1)) y + hat ℓ Φ G u.1 y :=
    levelChart_hat_add _ _ y
  have h4 := h2.trans h1
  have hd : dens G y ≠ 0 := by
    have := ((chart_dens h).2 y hy).1
    linarith
  set P := ∑ i, ∑ j, levelChart_cof (G y) i j
    • fderiv ℝ (fderiv ℝ (hat ℓ Φ G u.1)) y (ee i) (ee j) with hP
  change ℓ ^ 2 • hat ℓ Φ G (codiff (rot u.1)) y = -((dens G y)⁻¹ ^ 2) • P
    + Flat.levelChart_R1 (mat G) y (fderiv ℝ (hat ℓ Φ G u.1) y)
    + Flat.levelChart_R0 (mat G) y (hat ℓ Φ G u.1 y) at h4
  have h5 : P = dens G y ^ 2 • ((dens G y)⁻¹ ^ 2 • P) := by
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hd, one_pow, one_smul]
  rw [h5]
  congr 1
  rw [h3, smul_add, h4]
  module

variable {χ η : M → ℝ}

/-- The formula for the operator on a field that is cut off in the chart. -/
theorem levelChart_formula (h : IsScaledChart p ℓ ρ A Φ G) (hsmall : A * ℓ * ρ ≤ 1 / 100)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η) (hηs : tsupport η ⊆ Φ '' ball 0 ρ)
    (hη1 : ∀ x ∈ tsupport χ, ∀ᶠ z in 𝓝 x, η z = 1) (hηI : ∀ x, η x ∈ Icc (0 : ℝ) 1) :
    ∃ (a : Fin 3 → Fin 3 → E → ℝ) (c₂ : E → ℝ) (c₁ : E → (E →L[ℝ] E) →L[ℝ] E)
      (c₀ : E → E →L[ℝ] E), (∀ i j, ContDiff ℝ ∞ (a i j)) ∧
      (∀ i j y, |a i j y - if i = j then 1 else 0| ≤ 1 / 12) ∧ ContDiffOn ℝ ∞ c₂ (ball 0 ρ) ∧
      ContDiffOn ℝ ∞ c₁ (ball 0 ρ) ∧ ContDiffOn ℝ ∞ c₀ (ball 0 ρ) ∧
      ∀ (u : Sol M) (y : E), Flat.levelChart_Q a (levelChart_cut ℓ ρ Φ G χ u.1) y
        = c₂ y • levelChart_cut ℓ ρ Φ G χ (levelChart_op u).1 y
          + c₁ y (fderiv ℝ (levelChart_cut ℓ ρ Φ G η u.1) y)
          + c₀ y (levelChart_cut ℓ ρ Φ G η u.1 y) := by
  set r := levelChart_rest ρ Φ χ with hr
  set e := levelChart_rest ρ Φ η with he
  obtain ⟨hrs, hrK⟩ := levelChart_rest_mem h hχ hs
  have heT := levelChart_rest_mem h hη hηs
  have hcof : ∀ i j, ContDiffOn ℝ ∞ (fun y => levelChart_cof (G y) i j - levelChart_delta i j)
      (ball 0 ρ) := fun i j => (Flat.levelChart_cof_smooth h.smooth_G i j).sub contDiffOn_const
  have hds : ContDiffOn ℝ ∞ (fun y => dens G y ^ 2) (ball 0 ρ) := (chart_dens h).1.pow 2
  set a : Fin 3 → Fin 3 → E → ℝ := fun i j y =>
    levelChart_delta i j + (levelChart_cof (G y) i j - levelChart_delta i j) * e y with ha
  have has : ∀ i j, ContDiff ℝ ∞ (a i j) := fun i j =>
    contDiff_const.add (Flat.levelChart_mul_mem isOpen_ball levelChart_K_subset
      (ContinuousLinearMap.mul ℝ ℝ) (hcof i j) heT).1
  have hR1 := Flat.levelChart_R1_smooth isOpen_ball (levelChart_mat_smooth h)
  have hR0 := Flat.levelChart_R0_smooth isOpen_ball (levelChart_mat_smooth h)
  have hp1 : ∀ i, ContDiff ℝ ∞ (levelChart_pd i r) := fun i => Flat.levelChart_pd_smooth i hrs
  have hp2 : ∀ i j, ContDiff ℝ ∞ (levelChart_pd i (levelChart_pd j r)) := fun i j =>
    Flat.levelChart_pd_smooth i (hp1 j)
  refine ⟨a, fun y => -(ℓ ^ 2 * dens G y ^ 2),
    fun y => (r y * dens G y ^ 2) • Flat.levelChart_R1 (mat G) y + ∑ i, ∑ j, a i j y •
      (levelChart_pd i r y • ContinuousLinearMap.apply ℝ E (ee j)
        + levelChart_pd j r y • ContinuousLinearMap.apply ℝ E (ee i)),
    fun y => (r y * dens G y ^ 2) • (Flat.levelChart_R0 (mat G) y
        + ℓ ^ 2 • ContinuousLinearMap.id ℝ E) + ∑ i, ∑ j, (a i j y
          * levelChart_pd i (levelChart_pd j r) y) • ContinuousLinearMap.id ℝ E,
    has, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j y
    change |levelChart_delta i j + (levelChart_cof (G y) i j - levelChart_delta i j) * e y
      - levelChart_delta i j| ≤ 1 / 12
    rw [add_sub_cancel_left]
    by_cases hy : y ∈ ball (0 : E) ρ
    · have h1 := Flat.levelChart_cof_near (levelChart_near_one h hsmall hy) i j
      have h2 : |e y| ≤ 1 := by
        rw [he, levelChart_rest, indicator_of_mem hy, abs_of_nonneg (hηI _).1]
        exact (hηI _).2
      rw [abs_mul]
      calc _ ≤ 1 / 12 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num
    · rw [he, levelChart_rest, indicator_of_notMem hy, mul_zero, abs_zero]
      norm_num
  · exact (contDiffOn_const.mul hds).neg
  · have h1 := Flat.levelChart_smul_smooth (hrs.contDiffOn.mul hds) hR1
    refine h1.add (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_)
    refine Flat.levelChart_smul_smooth (has i j).contDiffOn (ContDiffOn.add ?_ ?_)
    · exact Flat.levelChart_smul_smooth (hp1 i).contDiffOn contDiffOn_const
    · exact Flat.levelChart_smul_smooth (hp1 j).contDiffOn contDiffOn_const
  · refine ((hrs.contDiffOn.mul hds).smul (hR0.add contDiffOn_const)).add (ContDiffOn.sum
      fun i _ => ContDiffOn.sum fun j _ => ?_)
    exact ((has i j).contDiffOn.mul (hp2 i j).contDiffOn).smul contDiffOn_const
  · intro u y
    by_cases hyK : y ∈ levelChart_K ρ Φ χ
    · have hy : y ∈ ball (0 : E) ρ := hyK.1
      have hnear : levelChart_cut ℓ ρ Φ G η u.1 =ᶠ[𝓝 y] hat ℓ Φ G u.1 := by
        filter_upwards [isOpen_ball.mem_nhds hy,
          (levelChart_continuousAt h hy).eventually (hη1 _ hyK.2)] with z hz hz1
        rw [levelChart_cut_apply hz, levelChart_rest, indicator_of_mem hz, hz1, one_smul]
      have hey : e y = 1 := by
        rw [he, levelChart_rest, indicator_of_mem hy]
        exact (hη1 _ hyK.2).self_of_nhds
      have hay : ∀ i j, a i j y = levelChart_cof (G y) i j := fun i j => by
        simp only [ha, hey]
        ring
      rw [hnear.fderiv_eq, hnear.eq_of_nhds, levelChart_cut_apply hy, Flat.levelChart_Q]
      have h1 := levelChart_principal h u hy
      have h2 : ∀ i j, levelChart_pd i (levelChart_pd j (levelChart_cut ℓ ρ Φ G χ u.1)) y = _ :=
        fun i j => Flat.levelChart_pd_smul isOpen_ball hrs (chart_hat_smooth h u.2.1)
          (fun z hz => levelChart_cut_apply hz) i j hy
      simp only [h2]
      have h3 : ∑ i, ∑ j, a i j y • (r y • fderiv ℝ (fderiv ℝ (hat ℓ Φ G u.1)) y (ee i) (ee j)
            + (levelChart_pd i r y • fderiv ℝ (hat ℓ Φ G u.1) y (ee j)
              + levelChart_pd j r y • fderiv ℝ (hat ℓ Φ G u.1) y (ee i))
            + levelChart_pd i (levelChart_pd j r) y • hat ℓ Φ G u.1 y)
          = r y • ∑ i, ∑ j, levelChart_cof (G y) i j
              • fderiv ℝ (fderiv ℝ (hat ℓ Φ G u.1)) y (ee i) (ee j)
            + ∑ i, ∑ j, a i j y • (levelChart_pd i r y • fderiv ℝ (hat ℓ Φ G u.1) y (ee j)
              + levelChart_pd j r y • fderiv ℝ (hat ℓ Φ G u.1) y (ee i))
            + ∑ i, ∑ j, (a i j y * levelChart_pd i (levelChart_pd j r) y) • hat ℓ Φ G u.1 y := by
        simp only [Finset.smul_sum, ← Finset.sum_add_distrib, hay]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        module
      rw [h3, h1]
      simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply,
        ContinuousLinearMap.apply_apply, ContinuousLinearMap.id_apply]
      module
    · have hz : y ∉ tsupport r := fun h1 => hyK (hrK h1)
      have hzc : ∀ v : VF M, IsSmooth v → y ∉ tsupport (levelChart_cut ℓ ρ Φ G χ v) :=
        fun v hv h1 => hyK ((levelChart_cut_mem h hχ hs hv).2 h1)
      have h0 : r y = 0 := image_eq_zero_of_notMem_tsupport hz
      have h1 : ∀ i, levelChart_pd i r y = 0 := fun i =>
        image_eq_zero_of_notMem_tsupport fun h2 => hz (Flat.levelChart_pd_tsupport i r h2)
      have h2 : ∀ i j, levelChart_pd i (levelChart_pd j r) y = 0 := fun i j =>
        image_eq_zero_of_notMem_tsupport fun h2 => hz (Flat.levelChart_pd_tsupport j r
          (Flat.levelChart_pd_tsupport i _ h2))
      rw [image_eq_zero_of_notMem_tsupport fun h3 => hzc u.1 u.2.1
          (Flat.levelChart_Q_support a _ h3),
        image_eq_zero_of_notMem_tsupport (hzc _ (levelChart_op u).2.1)]
      simp [h0, h1, h2]

end ClosedNS
