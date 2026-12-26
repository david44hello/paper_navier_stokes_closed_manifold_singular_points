-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelChart.SobCalc
public import ClosedNS.Flat.HeatPotential.Curl

/-!
# The principal part of the curl of a curl with a metric

For a symmetric matrix field `G` and `B = β G` the operator `v ↦ curl (B curl (B v))` on
solenoidal fields is, up to terms of first order, `- β²` times the scalar operator with the
cofactors of `G` as coefficients.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS.Flat

/-- The cofactors of a matrix. -/
def levelChart_cof (T : E →L[ℝ] E) (i j : Fin 3) : ℝ :=
  T (ee (j + 1)) (i + 1) * T (ee (j + 2)) (i + 2)
    - T (ee (j + 2)) (i + 1) * T (ee (j + 1)) (i + 2)

theorem levelChart_apply_coord (T : E →L[ℝ] E) (v : E) (k : Fin 3) :
    T v k = v 0 * T (ee 0) k + v 1 * T (ee 1) k + v 2 * T (ee 2) k := by
  conv_lhs => rw [levelChart_sum_ee v]
  simp [Fin.sum_univ_three]

/-- The curl of a linear map after a matrix. -/
def levelChart_symb (T : E →L[ℝ] E) : (E →L[ℝ] E) →L[ℝ] E :=
  heatPot_curlL ∘L ContinuousLinearMap.compL ℝ E E E T

theorem levelChart_symb_apply (T M : E →L[ℝ] E) :
    levelChart_symb T M = heatPot_curlL (T ∘L M) := rfl

theorem levelChart_symb_zero (T M : E →L[ℝ] E) :
    levelChart_symb T M 0 = T (M (ee 1)) 2 - T (M (ee 2)) 1 := rfl

theorem levelChart_symb_one (T M : E →L[ℝ] E) :
    levelChart_symb T M 1 = T (M (ee 2)) 0 - T (M (ee 0)) 2 := rfl

theorem levelChart_symb_two (T M : E →L[ℝ] E) :
    levelChart_symb T M 2 = T (M (ee 0)) 1 - T (M (ee 1)) 0 := rfl

theorem levelChart_symb_smul (β : ℝ) (T M : E →L[ℝ] E) :
    levelChart_symb (β • T) M = β • levelChart_symb T M := by
  simp [levelChart_symb]

/-- The algebraic identity behind the principal part. -/
theorem levelChart_alg {T : E →L[ℝ] E} (hT : ∀ v w : E, inner ℝ (T v) w = inner ℝ v (T w))
    {H : E →L[ℝ] E →L[ℝ] E} (hH : ∀ v w, H v w = H w v)
    (hdiv : ∀ x, ∑ j, H x (ee j) j = 0) :
    levelChart_symb T (levelChart_symb T ∘L H)
      = - ∑ i, ∑ j, levelChart_cof T i j • H (ee i) (ee j) := by
  have hs : ∀ i j, T (ee i) j = T (ee j) i := by
    intro i j
    have h := hT (ee i) (ee j)
    simpa [ee, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h
  have h10 := hs 1 0
  have h20 := hs 2 0
  have h21 := hs 2 1
  have H10 := hH (ee 1) (ee 0)
  have H20 := hH (ee 2) (ee 0)
  have H21 := hH (ee 2) (ee 1)
  have d0 := hdiv (ee 0)
  have d1 := hdiv (ee 1)
  have d2 := hdiv (ee 2)
  simp only [Fin.sum_univ_three, H10, H20, H21] at d0 d1 d2
  have key : ∀ x, (levelChart_symb T ∘L H) x = levelChart_symb T (H x) := fun _ => rfl
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (2 : Fin 3) + 1 = 0 := rfl
  have e3 : (1 : Fin 3) + 2 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  ext k
  fin_cases k
  · change levelChart_symb T (levelChart_symb T ∘L H) 0 = _
    rw [levelChart_symb_zero, key, key]
    simp only [levelChart_apply_coord T (levelChart_symb T _), levelChart_symb_zero,
      levelChart_symb_one, levelChart_symb_two]
    simp only [levelChart_apply_coord T (H _ _), Fin.sum_univ_three, levelChart_cof, H10, H20, H21,
      h10, h20, h21, e1, e2, e3, e4, zero_add, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.isValue]
    linear_combination (T (ee 1) 1 * T (ee 2) 2 - T (ee 1) 2 * T (ee 1) 2) * d0
      + (T (ee 0) 2 * T (ee 1) 2 - T (ee 0) 1 * T (ee 2) 2) * d1
      + (T (ee 0) 1 * T (ee 1) 2 - T (ee 0) 2 * T (ee 1) 1) * d2
  · change levelChart_symb T (levelChart_symb T ∘L H) 1 = _
    rw [levelChart_symb_one, key, key]
    simp only [levelChart_apply_coord T (levelChart_symb T _), levelChart_symb_zero,
      levelChart_symb_one, levelChart_symb_two]
    simp only [levelChart_apply_coord T (H _ _), Fin.sum_univ_three, levelChart_cof, H10, H20, H21,
      h10, h20, h21, e1, e2, e3, e4, zero_add, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.mk_one, Fin.isValue]
    linear_combination (T (ee 0) 2 * T (ee 1) 2 - T (ee 0) 1 * T (ee 2) 2) * d0
      + (T (ee 0) 0 * T (ee 2) 2 - T (ee 0) 2 * T (ee 0) 2) * d1
      + (T (ee 0) 1 * T (ee 0) 2 - T (ee 0) 0 * T (ee 1) 2) * d2
  · change levelChart_symb T (levelChart_symb T ∘L H) 2 = _
    rw [levelChart_symb_two, key, key]
    simp only [levelChart_apply_coord T (levelChart_symb T _), levelChart_symb_zero,
      levelChart_symb_one, levelChart_symb_two]
    simp only [levelChart_apply_coord T (H _ _), Fin.sum_univ_three, levelChart_cof, H10, H20, H21,
      h10, h20, h21, e1, e2, e3, e4, zero_add, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.reduceFinMk, Fin.isValue]
    linear_combination (T (ee 0) 1 * T (ee 1) 2 - T (ee 0) 2 * T (ee 1) 1) * d0
      + (T (ee 0) 1 * T (ee 0) 2 - T (ee 0) 0 * T (ee 1) 2) * d1
      + (T (ee 0) 0 * T (ee 1) 1 - T (ee 0) 1 * T (ee 0) 1) * d2

/-- The part of the curl of `B v` that contains no derivative of `v`. -/
def levelChart_low (B : E → E →L[ℝ] E) (y : E) : E →L[ℝ] E :=
  heatPot_curlL ∘L (fderiv ℝ B y).flip

theorem levelChart_curl_mul {B : E → E →L[ℝ] E} {v : E → E} {y : E}
    (hB : DifferentiableAt ℝ B y) (hv : DifferentiableAt ℝ v y) :
    curl (fun z => B z (v z)) y
      = levelChart_symb (B y) (fderiv ℝ v y) + levelChart_low B y (v y) := by
  rw [heatPot_curl_eq, fderiv_clm_apply hB hv, map_add]
  rfl

variable {W : Set E}

theorem levelChart_clm_smooth {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {f : E → X}
    (hf : ContDiffOn ℝ ∞ f W) : ContDiffOn ℝ ∞ (fun y => L (f y)) W :=
  L.contDiff.comp_contDiffOn hf

theorem levelChart_comp_smooth {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : E → Y →L[ℝ] Z} {T : E → X →L[ℝ] Y} (hS : ContDiffOn ℝ ∞ S W) (hT : ContDiffOn ℝ ∞ T W) :
    ContDiffOn ℝ ∞ (fun y => S y ∘L T y) W := hS.clm_comp hT

theorem levelChart_compL_smooth {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : E → Y →L[ℝ] Z} (hT : ContDiffOn ℝ ∞ T W) :
    ContDiffOn ℝ ∞ (fun y => ContinuousLinearMap.compL ℝ X Y Z (T y)) W := by
  have h : ContDiff ℝ ∞ fun S : Y →L[ℝ] Z => ContinuousLinearMap.compL ℝ X Y Z S := by
    fun_prop
  exact h.comp_contDiffOn hT

theorem levelChart_symb_smooth {B : E → E →L[ℝ] E} (hB : ContDiffOn ℝ ∞ B W) :
    ContDiffOn ℝ ∞ (fun y => levelChart_symb (B y)) W :=
  levelChart_comp_smooth contDiffOn_const (levelChart_compL_smooth hB)

theorem levelChart_flip_smooth {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : E → X →L[ℝ] Y →L[ℝ] Z} (hT : ContDiffOn ℝ ∞ T W) :
    ContDiffOn ℝ ∞ (fun y => (T y).flip) W := by
  have h : ContDiff ℝ ∞ fun S : X →L[ℝ] Y →L[ℝ] Z => ContinuousLinearMap.flipₗᵢ ℝ X Y Z S := by
    fun_prop
  exact h.comp_contDiffOn hT

theorem levelChart_fderiv_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hW : IsOpen W) {T : E → X} (hT : ContDiffOn ℝ ∞ T W) : ContDiffOn ℝ ∞ (fderiv ℝ T) W :=
  hT.fderiv_of_isOpen hW (by simp)

theorem levelChart_low_smooth (hW : IsOpen W) {B : E → E →L[ℝ] E} (hB : ContDiffOn ℝ ∞ B W) :
    ContDiffOn ℝ ∞ (levelChart_low B) W :=
  levelChart_comp_smooth contDiffOn_const (levelChart_flip_smooth (levelChart_fderiv_smooth hW hB))

/-- The coefficients of first order in `curl (B curl (B v))`. -/
def levelChart_R1 (B : E → E →L[ℝ] E) (y : E) : (E →L[ℝ] E) →L[ℝ] E :=
  levelChart_symb (B y) ∘L (fderiv ℝ (fun z => levelChart_symb (B z)) y).flip
    + levelChart_symb (B y) ∘L ContinuousLinearMap.compL ℝ E E E (levelChart_low B y)
    + levelChart_low B y ∘L levelChart_symb (B y)

/-- The coefficients of order zero in `curl (B curl (B v))`. -/
def levelChart_R0 (B : E → E →L[ℝ] E) (y : E) : E →L[ℝ] E :=
  levelChart_symb (B y) ∘L (fderiv ℝ (levelChart_low B) y).flip
    + levelChart_low B y ∘L levelChart_low B y

theorem levelChart_R1_smooth (hW : IsOpen W) {B : E → E →L[ℝ] E} (hB : ContDiffOn ℝ ∞ B W) :
    ContDiffOn ℝ ∞ (levelChart_R1 B) W := by
  have h1 := levelChart_symb_smooth hB
  have h2 := levelChart_low_smooth hW hB
  have h3 := levelChart_comp_smooth h1 (levelChart_flip_smooth (levelChart_fderiv_smooth hW h1))
  have h4 := levelChart_comp_smooth h1 (levelChart_compL_smooth (X := E) h2)
  exact (h3.add h4).add (levelChart_comp_smooth h2 h1)

theorem levelChart_R0_smooth (hW : IsOpen W) {B : E → E →L[ℝ] E} (hB : ContDiffOn ℝ ∞ B W) :
    ContDiffOn ℝ ∞ (levelChart_R0 B) W := by
  have h1 := levelChart_symb_smooth hB
  have h2 := levelChart_low_smooth hW hB
  have h3 := levelChart_comp_smooth h1 (levelChart_flip_smooth (levelChart_fderiv_smooth hW h2))
  exact h3.add (levelChart_comp_smooth h2 h2)

theorem levelChart_curl_curl_expand (hW : IsOpen W) {B : E → E →L[ℝ] E}
    (hB : ContDiffOn ℝ ∞ B W) {v : E → E} (hv : ContDiffOn ℝ ∞ v W) {y : E} (hy : y ∈ W) :
    curl (fun z => B z (curl (fun x => B x (v x)) z)) y
      = levelChart_symb (B y) (levelChart_symb (B y) ∘L fderiv ℝ (fderiv ℝ v) y)
        + levelChart_R1 B y (fderiv ℝ v y) + levelChart_R0 B y (v y) := by
  have hd : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E → X},
      ContDiffOn ℝ ∞ f W → ∀ z ∈ W, DifferentiableAt ℝ f z := fun hf z hz =>
    (hf.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
  have h1 := levelChart_symb_smooth hB
  have h2 := levelChart_low_smooth hW hB
  have h3 := levelChart_fderiv_smooth hW hv
  have he : (curl fun x => B x (v x)) =ᶠ[𝓝 y] fun z =>
      levelChart_symb (B z) (fderiv ℝ v z) + levelChart_low B z (v z) := by
    filter_upwards [hW.mem_nhds hy] with z hz
    exact levelChart_curl_mul (hd hB z hz) (hd hv z hz)
  have hs : ContDiffOn ℝ ∞ (fun z => levelChart_symb (B z) (fderiv ℝ v z)
      + levelChart_low B z (v z)) W := (h1.clm_apply h3).add (h2.clm_apply hv)
  rw [levelChart_curl_mul (hd hB y hy) ((hd hs y hy).congr_of_eventuallyEq he), he.fderiv_eq,
    he.eq_of_nhds]
  rw [fderiv_fun_add (hd (h1.clm_apply h3) y hy) (hd (h2.clm_apply hv) y hy),
    fderiv_clm_apply (hd h1 y hy) (hd h3 y hy), fderiv_clm_apply (hd h2 y hy) (hd hv y hy)]
  simp only [map_add, levelChart_R1, levelChart_R0, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  abel

theorem levelChart_hess_symm (hW : IsOpen W) {v : E → E} (hv : ContDiffOn ℝ ∞ v W) {y : E}
    (hy : y ∈ W) (a b : E) : fderiv ℝ (fderiv ℝ v) y a b = fderiv ℝ (fderiv ℝ v) y b a :=
  ((hv.contDiffAt (hW.mem_nhds hy)).isSymmSndFDerivAt (by simp)).eq a b

theorem levelChart_hess_div (hW : IsOpen W) {v : E → E} (hv : ContDiffOn ℝ ∞ v W)
    (hdiv : ∀ y ∈ W, divg v y = 0) {y : E} (hy : y ∈ W) (x : E) :
    ∑ j, fderiv ℝ (fderiv ℝ v) y x (ee j) j = 0 := by
  have hd : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) y) y :=
    (((levelChart_fderiv_smooth hW hv).contDiffAt (hW.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  have h1 := heatPot_divL.hasFDerivAt.comp y hd
  have h2 : (heatPot_divL ∘ fderiv ℝ v) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hW.mem_nhds hy] with z hz
    exact (heatPot_divg_eq v z).symm.trans (hdiv z hz)
  have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_const (0 : ℝ) y)
  have h4 := congrArg (fun L => L x) h3
  simpa [heatPot_divL] using h4

/-- The curl of a curl with a metric, on solenoidal fields. -/
theorem levelChart_curl_curl (hW : IsOpen W) {G : E → E →L[ℝ] E} {β : E → ℝ}
    (hG : ContDiffOn ℝ ∞ G W) (hβ : ContDiffOn ℝ ∞ β W)
    (hsymm : ∀ y ∈ W, ∀ v w : E, inner ℝ (G y v) w = inner ℝ v (G y w)) {v : E → E}
    (hv : ContDiffOn ℝ ∞ v W) (hdiv : ∀ y ∈ W, divg v y = 0) {y : E} (hy : y ∈ W) :
    curl (fun z => (β z • G z) (curl (fun x => (β x • G x) (v x)) z)) y
      = -(β y ^ 2) • ∑ i, ∑ j, levelChart_cof (G y) i j • fderiv ℝ (fderiv ℝ v) y (ee i) (ee j)
        + levelChart_R1 (fun z => β z • G z) y (fderiv ℝ v y)
        + levelChart_R0 (fun z => β z • G z) y (v y) := by
  rw [levelChart_curl_curl_expand hW (B := fun z => β z • G z) (hβ.smul hG) hv hy]
  congr 2
  have h1 : levelChart_symb (β y • G y) ∘L fderiv ℝ (fderiv ℝ v) y
      = β y • (levelChart_symb (G y) ∘L fderiv ℝ (fderiv ℝ v) y) := by
    ext1 x
    exact levelChart_symb_smul _ _ _
  rw [levelChart_symb_smul, h1, map_smul, levelChart_alg (hsymm y hy)
    (levelChart_hess_symm hW hv hy) (levelChart_hess_div hW hv hdiv hy)]
  module

end ClosedNS.Flat
