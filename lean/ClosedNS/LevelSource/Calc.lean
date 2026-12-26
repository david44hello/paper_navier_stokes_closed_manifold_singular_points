-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartInt
public import ClosedNS.LevelSource.Parts

/-!
# The quadratic source and the operator in a chart

The two-form of one field applied to another, a field of endomorphisms applied to a field, and
the codifferential of the two-form, all in terms of the field `hat`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-! ### The matrix of the metric -/

theorem levelSource_dens_pos (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    0 < dens G y := by
  linarith [((chart_dens h).2 y hy).1]

theorem levelSource_mat_smooth (h : IsScaledChart p ℓ ρ A Φ G) :
    ContDiffOn ℝ ∞ (mat G) (ball 0 ρ) :=
  ((chart_dens h).1.inv fun _ hy => (levelSource_dens_pos h hy).ne').smul h.smooth_G

/-- The matrix of the metric is invertible. -/
theorem levelSource_mat_inv (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    (mat G y).IsInvertible := by
  have hinj : Function.Injective (mat G y : E →ₗ[ℝ] E) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : G y v = 0 := by
      have h2 : (dens G y)⁻¹ • G y v = 0 := hv
      exact (smul_eq_zero.1 h2).resolve_left (inv_ne_zero (levelSource_dens_pos h hy).ne')
    have h3 : ‖(G y - 1) v‖ ≤ 1 / 4 * ‖v‖ := (G y - 1).le_of_opNorm_le (h.small y hy) v
    have h4 : (G y - 1) v = - v := by
      rw [_root_.sub_apply, h1]; simp
    rw [h4, norm_neg] at h3
    exact norm_eq_zero.1 (by linarith [norm_nonneg v])
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, by ext v; rfl⟩

theorem levelSource_mat_inverse_smooth (h : IsScaledChart p ℓ ρ A Φ G) :
    ContDiffOn ℝ ∞ (fun y => (mat G y).inverse) (ball 0 ρ) := fun y hy =>
  (levelSource_mat_inv h hy).contDiffAt_map_inverse.comp_contDiffWithinAt y
    (levelSource_mat_smooth h y hy)

/-- The matrix of the metric is symmetric. -/
theorem levelSource_mat_symm (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (v w : E) : ⟪mat G y v, w⟫_ℝ = ⟪v, mat G y w⟫_ℝ := by
  simp only [mat, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right, h.symm y hy]

theorem levelSource_mat_bound (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (v : E) : ⟪mat G y v, v⟫_ℝ ≤ 4 * ‖v‖ ^ 2 := by
  have h1 : ‖G y v‖ ≤ 2 * ‖v‖ := by
    have h3 : ‖(G y - 1) v‖ ≤ 1 / 4 * ‖v‖ := (G y - 1).le_of_opNorm_le (h.small y hy) v
    have h4 : G y v = (G y - 1) v + v := by simp
    rw [h4]
    linarith [norm_add_le ((G y - 1) v) v, norm_nonneg v]
  have h5 : (dens G y)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (levelSource_dens_pos h hy) two_pos]
    linarith [((chart_dens h).2 y hy).1]
  have h6 : ⟪G y v, v⟫_ℝ ≤ 2 * ‖v‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    nlinarith [norm_nonneg v]
  have h7 : 0 ≤ (dens G y)⁻¹ := inv_nonneg.2 (levelSource_dens_pos h hy).le
  rw [mat, _root_.smul_apply, real_inner_smul_left]
  calc _ ≤ (dens G y)⁻¹ * (2 * ‖v‖ ^ 2) := by gcongr
    _ ≤ 2 * (2 * ‖v‖ ^ 2) := by gcongr
    _ = _ := by ring

/-! ### The field `hat` as a linear function -/

/-- The value of `hat` at a point as a linear function of the value of the field. -/
def levelSource_hatL (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (y : E) :
    TangentSpace (𝓡 3) (Φ y) →L[ℝ] E :=
  (ℓ ^ (3 / 2 : ℝ) * dens G y) • (show TangentSpace (𝓡 3) (Φ y) →L[ℝ] E from
    (mfderiv (𝓡 3) (𝓡 3) Φ y).inverse)

theorem levelSource_hat_eq (u : VF M) (y : E) :
    hat ℓ Φ G u y = levelSource_hatL ℓ Φ G y (u (Φ y)) := rfl

theorem levelSource_hat_add (u v : VF M) (y : E) :
    hat ℓ Φ G (fun x => u x + v x) y = hat ℓ Φ G u y + hat ℓ Φ G v y := by
  simp only [levelSource_hat_eq, map_add]

theorem levelSource_hat_smul (r : M → ℝ) (u : VF M) (y : E) :
    hat ℓ Φ G (fun x => r x • u x) y = r (Φ y) • hat ℓ Φ G u y := by
  simp only [levelSource_hat_eq, map_smul]

theorem levelSource_hat_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) (u : ι → VF M) (y : E) :
    hat ℓ Φ G (fun x => ∑ i ∈ s, r i • u i x) y = ∑ i ∈ s, r i • hat ℓ Φ G (u i) y := by
  simp only [levelSource_hat_eq, map_sum, map_smul]

/-- The factor in the definition of `hat`. -/
theorem levelSource_factor_pos (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    0 < ℓ ^ (3 / 2 : ℝ) * dens G y :=
  mul_pos (Real.rpow_pos_of_pos h.scale_pos _) (levelSource_dens_pos h hy)

/-- The field at a point is determined by `hat`. -/
theorem levelSource_hat_inj (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    {u v : VF M} (huv : hat ℓ Φ G u y = hat ℓ Φ G v y) : u (Φ y) = v (Φ y) := by
  have h1 := smul_right_injective E (levelSource_factor_pos h hy).ne' huv
  simp only [chartPull] at h1
  obtain ⟨T, hT⟩ := h.invertible y hy
  rw [← hT, ContinuousLinearMap.inverse_equiv] at h1
  exact T.symm.injective h1

/-- Every vector is a value of `hat`. -/
theorem levelSource_hat_surj (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (e : E) : ∃ v : VF M, hat ℓ Φ G v y = e := by
  classical
  obtain ⟨T, hT⟩ := h.invertible y hy
  have hf := levelSource_factor_pos h hy
  refine ⟨Function.update (0 : VF M) (Φ y) (T ((ℓ ^ (3 / 2 : ℝ) * dens G y)⁻¹ • e)), ?_⟩
  simp only [hat, chartPull, Function.update_self]
  rw [← hT, ContinuousLinearMap.inverse_equiv]
  have h1 : (T.symm : TangentSpace (𝓡 3) (Φ y) →L[ℝ] TangentSpace (𝓡 3) y)
      (T ((ℓ ^ (3 / 2 : ℝ) * dens G y)⁻¹ • e)) = (ℓ ^ (3 / 2 : ℝ) * dens G y)⁻¹ • e :=
    T.symm_apply_apply _
  rw [h1]
  exact smul_inv_smul₀ hf.ne' e

/-! ### The quadratic source -/

/-- The cross product as a bilinear map. -/
def levelSource_cross : E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => LinearMap.toContinuousLinearMap
        { toFun := fun w => cross v w
          map_add' := fun w w' => by
            ext j; fin_cases j <;> simp [cross] <;> ring
          map_smul' := fun r w => by
            ext j; fin_cases j <;> simp [cross] <;> ring }
      map_add' := fun v v' => by
        ext w j; fin_cases j <;> simp [cross] <;> ring
      map_smul' := fun r v => by
        ext w j; fin_cases j <;> simp [cross] <;> ring }

theorem levelSource_cross_apply (v w : E) : levelSource_cross v w = cross v w := rfl

/-- The source in a chart. -/
theorem levelSource_hat_rot [T2Space M] (h : IsScaledChart p ℓ ρ A Φ G) {w : VF M}
    (hw : IsSmooth w) (u : VF M) {y : E} (hy : y ∈ ball 0 ρ) :
    hat ℓ Φ G (fun x => rot w x (u x)) y = ((ℓ ^ (-(3 / 2) : ℝ) * (dens G y)⁻¹) •
      (mat G y).inverse) (cross (chartCurl G (hat ℓ Φ G w) y) (hat ℓ Φ G u y)) := by
  have hl := h.scale_pos
  have hd := levelSource_dens_pos h hy
  have key : mat G y (hat ℓ Φ G (fun x => rot w x (u x)) y)
      = (ℓ ^ (-(3 / 2) : ℝ) * (dens G y)⁻¹) •
        cross (chartCurl G (hat ℓ Φ G w) y) (hat ℓ Φ G u y) := by
    refine ext_inner_right ℝ fun e => ?_
    obtain ⟨v, hv⟩ := levelSource_hat_surj h hy e
    have h1 := chart_inner h (fun x => rot w x (u x)) v hy
    have h2 := chart_rot h hw u v hy
    rw [h1, hv] at h2
    have h3 : ℓ ^ (-(5 / 2) : ℝ) = ℓ⁻¹ * ℓ ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hl]
      norm_num
    rw [h3] at h2
    rw [real_inner_smul_left]
    have h4 : (ℓ⁻¹ * (dens G y)⁻¹) ≠ 0 := by positivity
    refine mul_left_cancel₀ h4 (h2.trans ?_)
    ring
  obtain ⟨T, hT⟩ := levelSource_mat_inv h hy
  rw [_root_.smul_apply, ← map_smul, ← key, ← hT, ContinuousLinearMap.inverse_equiv]
  exact (T.symm_apply_apply _).symm

/-! ### Fields of endomorphisms -/

/-- A smooth field of endomorphisms is a smooth matrix in the chart. -/
theorem levelSource_hat_endo [T2Space M] (h : IsScaledChart p ℓ 8 A Φ G)
    {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hc : SmoothEndo c) :
    ∃ a : E → E →L[ℝ] E, ContDiffOn ℝ ∞ a (ball 0 2) ∧ ∀ (u : VF M), ∀ y ∈ ball (0 : E) 2,
      hat ℓ Φ G (fun x => c x (u x)) y = a y (hat ℓ Φ G u y) := by
  let η : ContDiffBump (0 : E) := ⟨2, 3, by norm_num, by norm_num⟩
  let V : Fin 3 → E → E := fun j y => η y • Flat.ee j
  have hV : ∀ j, ContDiff ℝ ∞ (V j) := fun j => η.contDiff.smul contDiff_const
  have hVt : ∀ j, tsupport (V j) ⊆ closedBall 0 3 := fun j =>
    (tsupport_smul_subset_left _ _).trans η.tsupport_eq.subset
  have hVc : ∀ j, HasCompactSupport (V j) := fun j =>
    (isCompact_closedBall 0 3).of_isClosed_subset (isClosed_tsupport _) (hVt j)
  have h38 : closedBall (0 : E) 3 ⊆ ball 0 8 := closedBall_subset_ball (by norm_num)
  have h28 : ball (0 : E) 2 ⊆ ball 0 8 := ball_subset_ball (by norm_num)
  have hP := fun j => chart_push h (hV j) (hVc j) ((hVt j).trans h38)
  let X : Fin 3 → VF M := fun j => push ℓ 8 Φ G (V j)
  have hX : ∀ j, IsSmooth (X j) := fun j => (hP j).1
  have hXh : ∀ j, ∀ y ∈ ball (0 : E) 2, hat ℓ Φ G (X j) y = Flat.ee j := by
    intro j y hy
    have h1 : η y = 1 := η.one_of_mem_closedBall (ball_subset_closedBall hy)
    rw [(hP j).2.2.1 y (h28 hy)]
    simp only [V, h1, one_smul]
  refine ⟨fun y => ∑ j, (EuclideanSpace.proj j : E →L[ℝ] ℝ).smulRight
    (hat ℓ Φ G (fun x => c x (X j x)) y), ?_, fun u y hy => ?_⟩
  · refine ContDiffOn.sum fun j _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (EuclideanSpace.proj j : E →L[ℝ] ℝ)).contDiff
      |>.comp_contDiffOn (chart_hat_smooth h (hc _ (hX j)))).mono h28
  · have h1 : ∑ j, (hat ℓ Φ G u y) j • Flat.ee j = hat ℓ Φ G u y := by
      ext k; fin_cases k <;> simp [Flat.ee, Fin.sum_univ_three]
    have h2 : u (Φ y) = ∑ j, (hat ℓ Φ G u y) j • X j (Φ y) := by
      refine levelSource_hat_inj h (h28 hy) (v := fun x => ∑ j, (hat ℓ Φ G u y) j • X j x) ?_
      rw [levelSource_hat_sum]
      simp only [hXh _ y hy, h1]
    have h3 : ∀ r : Fin 3 → ℝ, u (Φ y) = ∑ j, r j • X j (Φ y) → hat ℓ Φ G (fun x => c x (u x)) y
        = hat ℓ Φ G (fun x => ∑ j, r j • c x (X j x)) y := by
      intro r hr
      simp only [levelSource_hat_eq, hr, map_sum, map_smul]
    rw [h3 _ h2, levelSource_hat_sum]
    simp

end ClosedNS
