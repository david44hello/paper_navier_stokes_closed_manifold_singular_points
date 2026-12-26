-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelChart.CurlCurl

/-!
# The coefficients of the form in a chart

The form `⟪T curl (T v), curl (T ψ)⟫ + s div v div ψ` in divergence form. For `T = 1` and `s = 1`
it is the Dirichlet form up to an expression whose integral is zero.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS.Flat

section Adjoint

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

variable (X Y) in
/-- The adjoint as a bounded linear map over the real numbers. -/
def elliptic_adj : (X →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] X) := LinearMap.mkContinuous
  { toFun := fun T => ContinuousLinearMap.adjoint T
    map_add' := fun S T => map_add _ S T
    map_smul' := fun r T => by simp } 1 fun T => by simp

theorem elliptic_adj_left (T : X →L[ℝ] Y) (y : Y) (x : X) :
    inner ℝ (elliptic_adj X Y T y) x = inner ℝ y (T x) :=
  ContinuousLinearMap.adjoint_inner_left T x y

theorem elliptic_adj_right (T : X →L[ℝ] Y) (y : Y) (x : X) :
    inner ℝ x (elliptic_adj X Y T y) = inner ℝ (T x) y :=
  ContinuousLinearMap.adjoint_inner_right T x y

theorem elliptic_adj_smooth {W : Set E} {T : E → X →L[ℝ] Y} (hT : ContDiffOn ℝ ∞ T W) :
    ContDiffOn ℝ ∞ (fun y => elliptic_adj X Y (T y)) W :=
  (elliptic_adj X Y).contDiff.comp_contDiffOn hT

end Adjoint

/-- The derivative with given partial derivatives. -/
def elliptic_J : G →L[ℝ] (E →L[ℝ] E) :=
  ∑ i, (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (EuclideanSpace.proj i)) ∘L
    (PiLp.proj 2 (fun _ : Fin 3 => E) i : G →L[ℝ] E)

theorem elliptic_J_grad (u : E → E) (y : E) : elliptic_J (grad u y) = fderiv ℝ u y := by
  rw [levelChart_fderiv_sum u y]
  ext v
  simp [elliptic_J, levelChart_pd, grad]

theorem elliptic_J_ee (g : G) (i : Fin 3) : elliptic_J g (ee i) = g i := by
  have h1 : elliptic_J g (ee i) = ∑ j, (ee i) j • g j := by simp [elliptic_J]
  rw [h1, Finset.sum_eq_single i]
  · simp [ee]
  · intro j _ hj
    simp [ee, hj]
  · simp

/-- The curl of `T v` in terms of the partial derivatives of `v`, for constant `T`. -/
def elliptic_K (T : E →L[ℝ] E) : G →L[ℝ] E := levelChart_symb T ∘L elliptic_J

/-- The divergence in terms of the partial derivatives. -/
def elliptic_Tr : G →L[ℝ] ℝ := heatPot_divL ∘L elliptic_J

theorem elliptic_Tr_grad (u : E → E) (y : E) : elliptic_Tr (grad u y) = divg u y := by
  rw [heatPot_divg_eq, ← elliptic_J_grad]
  rfl

theorem elliptic_Tr_apply (g : G) : elliptic_Tr g = ∑ i, g i i := by
  change heatPot_divL (elliptic_J g) = _
  simp [heatPot_divL, elliptic_J_ee]

theorem elliptic_curl_mul {B : E → E →L[ℝ] E} {v : E → E} {y : E}
    (hB : DifferentiableAt ℝ B y) (hv : DifferentiableAt ℝ v y) :
    curl (fun z => B z (v z)) y = elliptic_K (B y) (grad v y) + levelChart_low B y (v y) := by
  rw [levelChart_curl_mul hB hv, ← elliptic_J_grad]
  rfl

/-- The part of the Dirichlet form that is not in the form of curl and divergence. -/
def elliptic_N (g h : G) : ℝ :=
  inner ℝ g h - inner ℝ (elliptic_K 1 g) (elliptic_K 1 h) - elliptic_Tr g * elliptic_Tr h

theorem elliptic_N_eq (g h : G) :
    elliptic_N g h = ∑ i, ∑ j, (g i j * h j i - g j j * h i i) := by
  have hK : ∀ g : G, elliptic_K 1 g
      = WithLp.toLp 2 ![g 1 2 - g 2 1, g 2 0 - g 0 2, g 0 1 - g 1 0] := by
    intro g
    have h1 : elliptic_K 1 g = heatPot_curlL (elliptic_J g) := by
      change heatPot_curlL ((1 : E →L[ℝ] E) ∘L elliptic_J g) = _
      congr 1
    rw [h1, ← elliptic_J_ee, ← elliptic_J_ee, ← elliptic_J_ee]
    rfl
  rw [elliptic_N, hK, hK, elliptic_Tr_apply, elliptic_Tr_apply]
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

/-- The principal part of the form in divergence form. -/
def elliptic_A (T : E →L[ℝ] E) (s : ℝ) : G →L[ℝ] G :=
  elliptic_adj G E (elliptic_K T) ∘L T ∘L elliptic_K T
    + s • (elliptic_adj G ℝ elliptic_Tr ∘L elliptic_Tr)
    + (1 - elliptic_adj G E (elliptic_K 1) ∘L elliptic_K 1
      - elliptic_adj G ℝ elliptic_Tr ∘L elliptic_Tr)

theorem elliptic_A_inner (T : E →L[ℝ] E) (s : ℝ) (g h : G) :
    inner ℝ (elliptic_A T s g) h = inner ℝ (T (elliptic_K T g)) (elliptic_K T h)
      + s * (elliptic_Tr g * elliptic_Tr h) + elliptic_N g h := by
  have h1 : elliptic_A T s g = elliptic_adj G E (elliptic_K T) (T (elliptic_K T g))
      + s • elliptic_adj G ℝ elliptic_Tr (elliptic_Tr g)
      + (g - elliptic_adj G E (elliptic_K 1) (elliptic_K 1 g)
        - elliptic_adj G ℝ elliptic_Tr (elliptic_Tr g)) := rfl
  have h2 : inner ℝ (elliptic_adj G ℝ elliptic_Tr (elliptic_Tr g)) h
      = elliptic_Tr g * elliptic_Tr h := by
    rw [elliptic_adj_left]
    simp [mul_comm]
  rw [h1, inner_add_left, inner_add_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
    h2, elliptic_adj_left, elliptic_adj_left, elliptic_N]

theorem elliptic_A_one : elliptic_A 1 1 = 1 := by
  refine ContinuousLinearMap.ext fun g => ext_inner_right ℝ fun h => ?_
  rw [elliptic_A_inner, elliptic_N]
  simp

theorem elliptic_K_smooth {W : Set E} {T : E → E →L[ℝ] E} (hT : ContDiffOn ℝ ∞ T W) :
    ContDiffOn ℝ ∞ (fun y => elliptic_K (T y)) W :=
  levelChart_comp_smooth (levelChart_symb_smooth hT) contDiffOn_const

theorem elliptic_A_smooth {W : Set E} {T : E → E →L[ℝ] E} {s : E → ℝ}
    (hT : ContDiffOn ℝ ∞ T W) (hs : ContDiffOn ℝ ∞ s W) :
    ContDiffOn ℝ ∞ (fun y => elliptic_A (T y) (s y)) W := by
  have hK := elliptic_K_smooth hT
  exact ((levelChart_comp_smooth (elliptic_adj_smooth hK) (levelChart_comp_smooth hT hK)).add
    (hs.smul contDiffOn_const)).add contDiffOn_const

/-- Products of continuous families of operators, with three factors. -/
theorem elliptic_cont_comp {Z X Y : Type*} [TopologicalSpace Z] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : Z → Y →L[ℝ] X}
    {S : Z → Y →L[ℝ] Y} {T : Z → X →L[ℝ] Y} (hR : Continuous R) (hS : Continuous S)
    (hT : Continuous T) : Continuous fun z => R z ∘L S z ∘L T z := hR.clm_comp (hS.clm_comp hT)

theorem elliptic_cont_sum {Z X : Type*} [TopologicalSpace Z] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {R : Z → X} {r : Z → ℝ} (hR : Continuous R) (hr : Continuous r) (P Q : X) :
    Continuous fun z => R z + r z • P + Q := (hR.add (hr.smul continuous_const)).add continuous_const

theorem elliptic_K_continuous : Continuous elliptic_K := by
  have h2 : Continuous fun T : E →L[ℝ] E => ContinuousLinearMap.compL ℝ E E E T :=
    (ContinuousLinearMap.compL ℝ E E E).continuous
  exact (continuous_const.clm_comp h2).clm_comp continuous_const

theorem elliptic_A_continuous :
    Continuous fun z : (E →L[ℝ] E) × ℝ => elliptic_A z.1 z.2 :=
  elliptic_cont_sum (elliptic_cont_comp
    ((elliptic_adj G E).continuous.comp (elliptic_K_continuous.comp continuous_fst))
    continuous_fst (elliptic_K_continuous.comp continuous_fst)) continuous_snd _ _

/-- For a metric close to the flat one the principal part is close to the Dirichlet form. -/
theorem elliptic_A_close {θ : ℝ} (hθ : 0 < θ) : ∃ δ : ℝ, 0 < δ ∧ ∀ g : E →L[ℝ] E, ‖g - 1‖ ≤ δ →
    ‖elliptic_A ((√(LinearMap.det (g : E →ₗ[ℝ] E)))⁻¹ • g)
      (√(LinearMap.det (g : E →ₗ[ℝ] E)))⁻¹ - 1‖ ≤ θ := by
  have hd : ContinuousAt (fun g : E →L[ℝ] E => (√(LinearMap.det (g : E →ₗ[ℝ] E)))⁻¹) 1 := by
    have h1 : Continuous fun g : E →L[ℝ] E => √(LinearMap.det (g : E →ₗ[ℝ] E)) :=
      (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E)).sqrt
    refine h1.continuousAt.inv₀ ?_
    simp
  have h3 : ContinuousAt (fun g : E →L[ℝ] E =>
      elliptic_A ((√(LinearMap.det (g : E →ₗ[ℝ] E)))⁻¹ • g)
        (√(LinearMap.det (g : E →ₗ[ℝ] E)))⁻¹) 1 :=
    ContinuousAt.comp (f := fun g : E →L[ℝ] E =>
      ((√(LinearMap.det (g : E →ₗ[ℝ] E)))⁻¹ • g, (√(LinearMap.det (g : E →ₗ[ℝ] E)))⁻¹))
      (g := fun z : (E →L[ℝ] E) × ℝ => elliptic_A z.1 z.2)
      elliptic_A_continuous.continuousAt ((hd.smul continuousAt_id).prodMk hd)
  obtain ⟨δ, hδ, h4⟩ := Metric.continuousAt_iff.1 h3 θ hθ
  refine ⟨δ / 2, half_pos hδ, fun g hg => ?_⟩
  have h5 := h4 (x := g) (by rw [dist_eq_norm]; linarith)
  have h2 : LinearMap.det ((1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 := LinearMap.det_id
  rw [h2, Real.sqrt_one, inv_one, one_smul, elliptic_A_one, dist_eq_norm] at h5
  exact h5.le

/-- The coefficients of the terms of lower order. -/
def elliptic_b (B : E → E →L[ℝ] E) (y : E) : G →L[ℝ] E :=
  elliptic_adj E E (levelChart_low B y) ∘L B y ∘L elliptic_K (B y)

/-- The coefficients of the terms of lower order. -/
def elliptic_c (B : E → E →L[ℝ] E) (y : E) : E →L[ℝ] G :=
  elliptic_adj G E (elliptic_K (B y)) ∘L B y ∘L levelChart_low B y

/-- The coefficients of order zero. -/
def elliptic_e (r : ℝ) (B : E → E →L[ℝ] E) (y : E) : E →L[ℝ] E :=
  elliptic_adj E E (levelChart_low B y) ∘L B y ∘L levelChart_low B y + r • B y

section Smooth

variable {W : Set E} {B : E → E →L[ℝ] E}

theorem elliptic_b_smooth (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W) :
    ContDiffOn ℝ ∞ (elliptic_b B) W :=
  levelChart_comp_smooth (elliptic_adj_smooth (levelChart_low_smooth hW hB))
    (levelChart_comp_smooth hB (elliptic_K_smooth hB))

theorem elliptic_c_smooth (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W) :
    ContDiffOn ℝ ∞ (elliptic_c B) W :=
  levelChart_comp_smooth (elliptic_adj_smooth (elliptic_K_smooth hB))
    (levelChart_comp_smooth hB (levelChart_low_smooth hW hB))

theorem elliptic_e_smooth (hW : IsOpen W) (r : ℝ) (hB : ContDiffOn ℝ ∞ B W) :
    ContDiffOn ℝ ∞ (elliptic_e r B) W :=
  (levelChart_comp_smooth (elliptic_adj_smooth (levelChart_low_smooth hW hB))
    (levelChart_comp_smooth hB (levelChart_low_smooth hW hB))).add (hB.const_smul r)

end Smooth

/-- The integrand of the system in divergence form. -/
def elliptic_sys (r : ℝ) (B : E → E →L[ℝ] E) (s : E → ℝ) (y : E) (g : G) (v : E) (h : G) (z : E) :
    ℝ :=
  inner ℝ (elliptic_A (B y) (s y) g) h + inner ℝ (elliptic_b B y g) z
    + inner ℝ (elliptic_c B y v) h + inner ℝ (elliptic_e r B y v) z

/-- The integrand is the form of curl and divergence plus the part with integral zero. -/
theorem elliptic_sys_eq (r : ℝ) (B : E → E →L[ℝ] E) (s : E → ℝ) (y : E) (g : G) (v : E) (h : G)
    (z : E) : elliptic_sys r B s y g v h z
      = inner ℝ (B y (elliptic_K (B y) g + levelChart_low B y v))
          (elliptic_K (B y) h + levelChart_low B y z)
        + s y * (elliptic_Tr g * elliptic_Tr h) + r * inner ℝ (B y v) z + elliptic_N g h := by
  have h1 : inner ℝ (elliptic_b B y g) z
      = inner ℝ (B y (elliptic_K (B y) g)) (levelChart_low B y z) := elliptic_adj_left _ _ _
  have h2 : inner ℝ (elliptic_c B y v) h
      = inner ℝ (B y (levelChart_low B y v)) (elliptic_K (B y) h) := elliptic_adj_left _ _ _
  have h3 : inner ℝ (elliptic_e r B y v) z
      = inner ℝ (B y (levelChart_low B y v)) (levelChart_low B y z) + r * inner ℝ (B y v) z := by
    rw [elliptic_e, _root_.add_apply, inner_add_left, _root_.smul_apply, real_inner_smul_left]
    congr 1
    exact elliptic_adj_left _ _ _
  rw [elliptic_sys, h1, h2, h3, elliptic_A_inner, map_add, inner_add_left, inner_add_right,
    inner_add_right]
  ring

/-- The first factor that the system pairs with the gradient. -/
def elliptic_H1 (B : E → E →L[ℝ] E) (s : E → ℝ) (ψ : E → E) (y : E) : G :=
  elliptic_adj G G (elliptic_A (B y) (s y)) (grad ψ y) + elliptic_adj G E (elliptic_b B y) (ψ y)

/-- The second factor that the system pairs with the field. -/
def elliptic_H2 (r : ℝ) (B : E → E →L[ℝ] E) (ψ : E → E) (y : E) : E :=
  elliptic_adj E G (elliptic_c B y) (grad ψ y) + elliptic_adj E E (elliptic_e r B y) (ψ y)

theorem elliptic_sys_pair (r : ℝ) (B : E → E →L[ℝ] E) (s : E → ℝ) (ψ : E → E) (y : E) (g : G)
    (v : E) : elliptic_sys r B s y g v (grad ψ y) (ψ y)
      = inner ℝ g (elliptic_H1 B s ψ y) + inner ℝ v (elliptic_H2 r B ψ y) := by
  rw [elliptic_H1, elliptic_H2, inner_add_right, inner_add_right, elliptic_adj_right,
    elliptic_adj_right, elliptic_adj_right, elliptic_adj_right, elliptic_sys]
  ring

end ClosedNS.Flat
