-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pressure.Lift
public import ClosedNS.Pressure.Param
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# The one-form of a field that is orthogonal to the solenoidal fields

In a chart the one-form of such a field is closed, and it has a potential in every ball. The
potential is an integral over segments, so it is smooth in time and space.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

universe u

/-- A function that is smooth on an open set and zero near every point outside is smooth. -/
theorem pressure_contDiff_of {U K : Set E} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ y, y ∉ K → f y = 0) : pressure_Supp K f := by
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, h0⟩
  by_cases hy : y ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hy)
  · have h1 : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy (hKU h)] with z hz using h0 z hz
    exact contDiffAt_const.congr_of_eventuallyEq h1

theorem pressure_supp_int {K : Set E} (hK : IsCompact K) {f : E → ℝ} (hf : pressure_Supp K f) :
    Integrable f := hf.smooth.continuous.integrable_of_hasCompactSupport
  (HasCompactSupport.intro hK hf.zero)

theorem pressure_supp_mul {U K : Set E} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    {g β : E → ℝ} (hg : pressure_Supp K g) (hβ : ContDiffOn ℝ ∞ β U) :
    pressure_Supp K fun y => g y * β y :=
  pressure_contDiff_of hU hK hKU (hg.smooth.contDiffOn.mul hβ) fun y hy => by
    rw [hg.zero y hy, zero_mul]

/-- Integration by parts against a function that is smooth near the support of the other. -/
theorem pressure_parts {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {g β : E → ℝ} (hg : pressure_Supp K g) (hβ : ContDiffOn ℝ ∞ β U) (v : E) :
    ∫ y, fderiv ℝ g y v * β y = - ∫ y, g y * fderiv ℝ β y v := by
  have hw := pressure_supp_mul hU hK.isClosed hKU hg hβ
  have h1 := volume_integral_partial hw.smooth (HasCompactSupport.intro hK hw.zero) v
  have hβ' : ContDiffOn ℝ ∞ (fun y => fderiv ℝ β y v) U :=
    (hβ.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hi1 := pressure_supp_int hK
    (pressure_supp_mul hU hK.isClosed hKU (pressure_supp_fderiv hK.isClosed hg v) hβ)
  have hi2 := pressure_supp_int hK (pressure_supp_mul hU hK.isClosed hKU hg hβ')
  have h2 : ∀ y, fderiv ℝ (fun y => g y * β y) y v
      = fderiv ℝ g y v * β y + g y * fderiv ℝ β y v := by
    intro y
    by_cases hy : y ∈ U
    · have h3 : DifferentiableAt ℝ β y :=
        (hβ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      rw [fderiv_fun_mul (hg.smooth.differentiable (by simp) y) h3]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    · have hy' : y ∉ K := fun h => hy (hKU h)
      have h4 := (pressure_supp_fderiv hK.isClosed hw v).zero y hy'
      have h5 := (pressure_supp_fderiv hK.isClosed hg v).zero y hy'
      rw [h4, h5, hg.zero y hy']
      ring
  simp_rw [h2] at h1
  rw [integral_add hi1 hi2] at h1
  linarith

/-- The one-form with given components. -/
def pressure_oneform (β : Fin 3 → E → ℝ) (y : E) : E →L[ℝ] ℝ :=
  ∑ i, β i y • (EuclideanSpace.proj i : E →L[ℝ] ℝ)

theorem pressure_oneform_apply (β : Fin 3 → E → ℝ) (y v : E) :
    pressure_oneform β y v = ∑ i, β i y * v i := by
  simp [pressure_oneform]

theorem pressure_sum_v (w : E) : w = ∑ j, w j • pressure_v j := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_three]

/-- A closed one-form in a ball is the differential of its integrals over segments. -/
theorem pressure_poincare {β : Fin 3 → E → ℝ} {a : E} {R : ℝ}
    (hβ : ∀ i, ContDiffOn ℝ ∞ (β i) (ball a R))
    (hc : ∀ y ∈ ball a R, ∀ i j, fderiv ℝ (β i) y (pressure_v j) = fderiv ℝ (β j) y (pressure_v i))
    {y : E} (hy : y ∈ ball a R) :
    HasFDerivAt
      (fun y => ∫ s in Icc (0 : ℝ) 1, pressure_oneform β (AffineMap.lineMap a y s) (y - a))
      (pressure_oneform β y) y := by
  have hR : 0 < R := pos_of_mem_ball hy
  have hd : ∀ i, ∀ y ∈ ball a R, HasFDerivAt (β i) (fderiv ℝ (β i) y) y := fun i y hy =>
    (((hβ i).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have h1 := Convex.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (convex_ball a R)
    (𝕜 := ℝ) («ω» := pressure_oneform β)
    (dω := fun y => ∑ i, (fderiv ℝ (β i) y).smulRight (EuclideanSpace.proj i : E →L[ℝ] ℝ))
    (fun y hy => (HasFDerivAt.fun_sum fun i _ =>
      (hd i y hy).smul_const (EuclideanSpace.proj i : E →L[ℝ] ℝ)).hasFDerivWithinAt)
    (fun y hy u _ w _ => by
      have h2 : ∀ (i : Fin 3) (z : E), fderiv ℝ (β i) y z
          = ∑ j, z j * fderiv ℝ (β i) y (pressure_v j) := by
        intro i z
        conv_lhs => rw [pressure_sum_v z, map_sum]
        simp
      have h3 : ∀ u w : E, (∑ i, (fderiv ℝ (β i) y).smulRight
          (EuclideanSpace.proj i : E →L[ℝ] ℝ)) u w = ∑ i, fderiv ℝ (β i) y u * w i := by
        intro u w
        simp
      have h4 : ∀ u w : E, ∑ i, fderiv ℝ (β i) y u * w i
          = ∑ i, ∑ j, u j * fderiv ℝ (β i) y (pressure_v j) * w i := by
        intro u w
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h2 i u, Finset.sum_mul]
      rw [h3, h3, h4, h4, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hc y hy i j]
      ring)
    (mem_ball_self hR) hy
  refine (h1.hasFDerivAt (isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  simp only
  rw [curveIntegral_segment, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- The components of the one-form of a smooth path of fields are smooth in time and space. -/
theorem pressure_form_joint (x₀ : M) {T : ℝ} {F : ℝ → VF M} (hF : JointSmooth (Ico 0 T) F)
    (i : Fin 3) : ContDiffOn ℝ ∞ (fun z : ℝ × E => pressure_form x₀ (F z.1) i z.2)
      (Ico 0 T ×ˢ (extChartAt (𝓡 3) x₀).target) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  have h1 : joint_FunAt (Ico 0 T) (fun t x => ⟪F t x, volume_e x₀ i x⟫_ℝ) (t, volume_psi x₀ y) :=
    joint_at_inner (hF (t, volume_psi x₀ y) ⟨ht, mem_univ _⟩)
      (joint_at_const (volume_e_smoothAt x₀ i ((extChartAt (𝓡 3) x₀).map_target hy)))
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun z : ℝ × E => (z.1, volume_psi x₀ z.2)) (t, y) :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      (ContMDiffAt.comp (t, y) (volume_psi_smoothAt x₀ hy) contDiff_snd.contMDiff.contMDiffAt)
  have h3 := ContMDiffWithinAt.comp (s := Ico 0 T ×ˢ (extChartAt (𝓡 3) x₀).target)
    (f := fun z : ℝ × E => (z.1, volume_psi x₀ z.2)) (t, y) h1 h2.contMDiffWithinAt
    (fun z hz => ⟨hz.1, mem_univ _⟩)
  exact h3.contDiffWithinAt

theorem pressure_form_smooth (x₀ : M) {F : VF M} (hF : IsSmooth F) (i : Fin 3) :
    ContDiffOn ℝ ∞ (pressure_form x₀ F i) (extChartAt (𝓡 3) x₀).target := by
  intro y hy
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => ⟪F x, volume_e x₀ i x⟫_ℝ) (volume_psi x₀ y) :=
    smooth_at_inner (hF _) (volume_e_smoothAt x₀ i ((extChartAt (𝓡 3) x₀).map_target hy))
  exact (contMDiffAt_iff_contDiffAt.1 (h1.comp y (volume_psi_smoothAt x₀ hy))).contDiffWithinAt

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

theorem pressure_l2_add {F u v : VF M} (hF : IsSmooth F) (hu : IsSmooth u) (hv : IsSmooth v) :
    l2In F (u + v) = l2In F u + l2In F v := by
  rw [l2In, l2In, l2In, ← integral_add (regular_inner_int hF hu) (regular_inner_int hF hv)]
  exact integral_congr_ae (ae_of_all _ fun x => inner_add_right _ _ _)

theorem pressure_l2_smul (F : VF M) (r : ℝ) (u : VF M) : l2In F (r • u) = r * l2In F u := by
  rw [l2In, l2In, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => real_inner_smul_right _ _ _)

/-- Two smooth fields with the same divergence have the same product with a field that is
orthogonal to the solenoidal fields. -/
theorem pressure_l2_congr {F u v : VF M} (hF : IsSmooth F) (h : ∀ φ : Sol M, l2In F φ.1 = 0)
    (hu : IsSmooth u) (hv : IsSmooth v) (huv : divg u = divg v) : l2In F u = l2In F v := by
  have hv' : IsSmooth ((-1 : ℝ) • v) := ContMDiff.const_smul_section hv
  have h1 : IsSmooth (u + (-1 : ℝ) • v) := ContMDiff.add_section hu hv'
  have h2 : ∀ x, divg (u + (-1 : ℝ) • v) x = 0 := by
    intro x
    have h3 := volume_divg_smul (f := fun _ => (-1 : ℝ)) (volume_diffAt_of_smooth hv x)
      mdifferentiableAt_const
    have h4 : mvfderiv (𝓡 3) (fun _ : M => (-1 : ℝ)) x (v x) = 0 := by
      rw [mvfderiv_const]
      rfl
    rw [volume_divg_add (volume_diffAt_of_smooth hu x) (volume_diffAt_of_smooth hv' x)]
    have h5 : divg ((-1 : ℝ) • v) x
        = -1 * divg v x + mvfderiv (𝓡 3) (fun _ : M => (-1 : ℝ)) x (v x) := h3
    rw [h5, h4, huv]
    ring
  have h6 := h ⟨_, h1, h2⟩
  simp only at h6
  rw [pressure_l2_add hF hu hv', pressure_l2_smul] at h6
  linarith

/-- The one-form of a field orthogonal to the solenoidal fields is closed in every chart. -/
theorem pressure_closed (x₀ : M) {F : VF M} (hF : IsSmooth F) (h : ∀ φ : Sol M, l2In F φ.1 = 0)
    {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) (i j : Fin 3) :
    fderiv ℝ (pressure_form x₀ F i) y (pressure_v j)
      = fderiv ℝ (pressure_form x₀ F j) y (pressure_v i) := by
  set U := (extChartAt (𝓡 3) x₀).target with hUdef
  have hU : IsOpen U := volume_target_open x₀
  have hs := fun i => pressure_form_smooth x₀ hF i
  have hs' : ∀ i j, ContinuousOn (fun y => fderiv ℝ (pressure_form x₀ F i) y (pressure_v j)) U :=
    fun i j => (((hs i).fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
      contDiffOn_const).continuousOn
  have h1 : ∀ᵐ y, y ∈ U → fderiv ℝ (pressure_form x₀ F i) y (pressure_v j)
      - fderiv ℝ (pressure_form x₀ F j) y (pressure_v i) = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hs' i j).sub (hs' j i)).locallyIntegrableOn hU.measurableSet) fun g hg hgc hgU => ?_
    have hK : IsCompact (tsupport g) := hgc
    have hG : pressure_Supp (tsupport g) g := ⟨hg, fun y hy => image_eq_zero_of_notMem_tsupport hy⟩
    have hGi := pressure_supp_fderiv hK.isClosed hG (pressure_v i)
    have hGj := pressure_supp_fderiv hK.isClosed hG (pressure_v j)
    have h2 : l2In F (pressure_field x₀ (fun y => fderiv ℝ g y (pressure_v j)) i)
        = l2In F (pressure_field x₀ (fun y => fderiv ℝ g y (pressure_v i)) j) := by
      refine pressure_l2_congr hF h (pressure_field_smooth x₀ hK hgU hGj i)
        (pressure_field_smooth x₀ hK hgU hGi j) ?_
      rw [pressure_field_divg x₀ hK hgU hGj, pressure_field_divg x₀ hK hgU hGi]
      congr 1
      funext y
      have h3 : ∀ v w, fderiv ℝ (fun y => fderiv ℝ g y v) y w = fderiv ℝ (fderiv ℝ g) y w v := by
        intro v w
        have h4 : DifferentiableAt ℝ (fderiv ℝ g) y :=
          (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
        rw [fderiv_clm_apply h4 (differentiableAt_const v)]
        simp
      rw [h3, h3]
      exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
    rw [pressure_field_pair x₀ hK hgU hGj i hF, pressure_field_pair x₀ hK hgU hGi j hF,
      pressure_parts hU hK hgU hG (hs i), pressure_parts hU hK hgU hG (hs j), neg_inj] at h2
    have hd : ∀ i j, Integrable fun y => g y * fderiv ℝ (pressure_form x₀ F i) y (pressure_v j) :=
      fun i j => pressure_supp_int hK (pressure_supp_mul hU hK.isClosed hgU hG
        (((hs i).fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const))
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub (hd i j) (hd j i), h2, sub_self]
  have h5 := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E)) (U := U)
    (f := fun y => fderiv ℝ (pressure_form x₀ F i) y (pressure_v j))
    (g := fun y => fderiv ℝ (pressure_form x₀ F j) y (pressure_v i))
    ((ae_restrict_iff' hU.measurableSet).2 (h1.mono fun y hy hyU => sub_eq_zero.1 (hy hyU)))
    hU (hs' i j) (hs' j i)
  exact h5 hy

end ClosedNS
