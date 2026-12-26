-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Energy
public import ClosedNS.Sobolev

/-!
# Integrals of smooth fields on a closed manifold

The integrands of the two inner products are continuous, so that they are bilinear and
positive. A smooth field of endomorphisms is bounded.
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

section Pointwise

theorem model_inner_cont {u v : VF M} (hu : IsSmooth u) (hv : IsSmooth v) :
    Continuous fun x => ⟪u x, v x⟫_ℝ :=
  (ContMDiff.inner_bundle hu hv).continuous

theorem model_norm_cont {u : VF M} (hu : IsSmooth u) : Continuous fun x => ‖u x‖ := by
  have h := (model_inner_cont hu hu).sqrt
  refine h.congr fun x => ?_
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem model_mdiff {u : VF M} (hu : IsSmooth u) (x : M) :
    MDifferentiableAt (𝓡 3) (𝓡 3).tangent (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) x :=
  (hu x).mdifferentiableAt (by simp)

theorem model_nabla_add {u v : VF M} (hu : IsSmooth u) (hv : IsSmooth v) (x : M) :
    nabla (u + v) x = nabla u x + nabla v x :=
  (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.add
    (model_mdiff hu x) (model_mdiff hv x)

theorem model_nabla_smul (r : ℝ) {u : VF M} (hu : IsSmooth u) (x : M) :
    nabla (r • u) x = r • nabla u x :=
  (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.smul_const r
    (model_mdiff hu x)

theorem model_rot_add {u v : VF M} (hu : IsSmooth u) (hv : IsSmooth v) (x : M) :
    rot (u + v) x = rot u x + rot v x := by
  rw [rot, model_nabla_add hu hv, map_add, rot, rot]
  abel

theorem model_rot_smul (r : ℝ) {u : VF M} (hu : IsSmooth u) (x : M) :
    rot (r • u) x = r • rot u x := by
  rw [rot, model_nabla_smul r hu, rot, smul_sub]
  congr 1
  simp

theorem model_rot_skew (u : VF M) (x : M) (v w : TangentSpace (𝓡 3) x) :
    ⟪rot u x v, w⟫_ℝ = - ⟪v, rot u x w⟫_ℝ := by
  rw [rot, sub_apply, sub_apply, inner_sub_left, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

variable {x : M} (A B C : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)

theorem model_two_symm : twoInner A B = twoInner B A := by
  simp only [twoInner, real_inner_comm]

theorem model_two_add : twoInner (A + B) C = twoInner A C + twoInner B C := by
  simp only [twoInner, add_apply, inner_add_left, Finset.sum_add_distrib, mul_add]

theorem model_two_smul (r : ℝ) : twoInner (r • A) B = r * twoInner A B := by
  simp only [twoInner, smul_apply, real_inner_smul_left, ← Finset.mul_sum]
  ring

theorem model_two_nonneg : 0 ≤ twoInner A A := by
  simp only [twoInner, real_inner_self_eq_norm_sq]
  positivity

/-- The norm of an endomorphism is at most its Hilbert-Schmidt norm. -/
theorem model_two_bound (v : TangentSpace (𝓡 3) x) :
    ‖A v‖ ≤ √2 * √(twoInner A A) * ‖v‖ := by
  have h1 : A v = ∑ i, ⟪frame x i, v⟫_ℝ • A (frame x i) := by
    conv_lhs => rw [← (frame x).sum_repr v]
    simp [OrthonormalBasis.repr_apply_apply]
  have h2 : √2 * √(twoInner A A) = √(∑ i, ‖A (frame x i)‖ ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    simp only [twoInner, real_inner_self_eq_norm_sq]
    ring_nf
  have h3 : √(∑ i, |⟪frame x i, v⟫_ℝ| ^ 2) = ‖v‖ := by
    simp only [sq_abs]
    rw [(frame x).sum_sq_inner_right, Real.sqrt_sq (norm_nonneg _)]
  rw [h2]
  calc ‖A v‖ ≤ ∑ i, |⟪frame x i, v⟫_ℝ| * ‖A (frame x i)‖ := by
        rw [h1]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ √(∑ i, |⟪frame x i, v⟫_ℝ| ^ 2) * √(∑ i, ‖A (frame x i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [h3, mul_comm]

end Pointwise

section Frame

variable [CompactSpace M] [T2Space M]

/-- Near every point there are three smooth fields such that every tangent vector is a combination
of them with bounded coefficients. -/
theorem model_frame (x₀ : M) : ∃ (X : Fin 3 → VF M) (C : ℝ), (∀ i, IsSmooth (X i)) ∧ 0 < C ∧
    ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace (𝓡 3) x, ∃ a : Fin 3 → ℝ, (∀ i, |a i| ≤ C * ‖v‖) ∧
      v = ∑ i, a i • X i x := by
  set e := trivializationAt E (fun x : M => TangentSpace (𝓡 3) x) x₀ with he
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    e.open_baseSet.isClosed_compl (isClosed_singleton (x := x₀))
    (disjoint_singleton_right.2 fun h => h hx₀)
  have hsupp : tsupport χ ⊆ e.baseSet := by
    intro x hx
    by_contra hxe
    exact (notMem_tsupport_iff_eventuallyEq.2 (h0.filter_mono (nhds_le_nhdsSet hxe))) hx
  have hcont : IsContinuousRiemannianBundle E (fun x : M => TangentSpace (𝓡 3) x) := by
    obtain ⟨g, hg, hg'⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := 𝓡 3) (n := ∞)
      (F := E) (E := fun x : M => TangentSpace (𝓡 3) x)
    exact ⟨g, hg.continuous, hg'⟩
  obtain ⟨C, hC, hCe⟩ := eventually_norm_trivializationAt_lt E
    (fun x : M => TangentSpace (𝓡 3) x) x₀
  refine ⟨fun i => (χ : M → ℝ) • e.localFrame b i, C, fun i => ?_, hC, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport χ.contMDiff.contMDiffOn e.open_baseSet hsupp
      (e.contMDiffOn_localFrame_baseSet ∞ b i)
  · rw [nhdsSet_singleton] at h1
    filter_upwards [h1, hCe, e.open_baseSet.mem_nhds hx₀] with x hx1 hxC hxe v
    refine ⟨(e.basisAt b hxe).repr v, fun i => ?_, ?_⟩
    · have h2 : (e.basisAt b hxe).repr v i = (e.continuousLinearMapAt ℝ x v) i := by
        simp [Trivialization.basisAt, b, hxe]
      rw [h2, ← Real.norm_eq_abs]
      refine (PiLp.norm_apply_le _ i).trans ?_
      exact (e.continuousLinearMapAt ℝ x).le_of_opNorm_le hxC.le v
    · conv_lhs => rw [← (e.basisAt b hxe).sum_repr v]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hx1, hxe]

/-- A smooth field of endomorphisms is bounded. -/
theorem model_endo_bound {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hc : SmoothEndo c) : ∃ C : ℝ, 0 < C ∧ ∀ x v, ‖c x v‖ ≤ C * ‖v‖ := by
  have hloc : ∀ x₀ : M, ∃ C : ℝ, 0 ≤ C ∧ {x | ∀ v, ‖c x v‖ ≤ C * ‖v‖} ∈ 𝓝 x₀ := by
    intro x₀
    obtain ⟨X, C, hX, hC, hev⟩ := model_frame x₀
    have h1 : ∀ i, ∃ K, ∀ x, ‖c x (X i x)‖ ≤ K := fun i => by
      obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
        (model_norm_cont (hc _ (hX i))).continuousOn
      exact ⟨K, fun x => by simpa using hK x (mem_univ x)⟩
    choose K hK using h1
    have hK0 : ∀ i, 0 ≤ K i := fun i => (norm_nonneg _).trans (hK i x₀)
    refine ⟨∑ i, C * K i, Finset.sum_nonneg fun i _ => mul_nonneg hC.le (hK0 i), ?_⟩
    filter_upwards [hev] with x hx v
    obtain ⟨a, ha, hv⟩ := hx v
    calc ‖c x v‖ = ‖∑ i, a i • c x (X i x)‖ := by
          conv_lhs => rw [hv]
          simp
      _ ≤ ∑ i, (C * ‖v‖) * K i := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul, Real.norm_eq_abs]
          have := ha i
          have := hK i x
          have := norm_nonneg v
          gcongr
      _ = (∑ i, C * K i) * ‖v‖ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
  choose K hK0 hK using hloc
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ hK
  refine ⟨1 + ∑ x ∈ t, K x, by have := Finset.sum_nonneg fun x (_ : x ∈ t) => hK0 x; linarith,
    fun x v => ?_⟩
  have hx : x ∈ ⋃ y ∈ t, {x | ∀ v, ‖c x v‖ ≤ K y * ‖v‖} := by rw [ht]; trivial
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine (hxy v).trans ?_
  have := Finset.single_le_sum (fun x (_ : x ∈ t) => hK0 x) hy
  gcongr
  linarith

theorem model_curl_cont {V : E → E} {U : Set E} (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U) :
    ContinuousOn (Flat.curl V) U := by
  have h1 : ContinuousOn (fderiv ℝ V) U := hV.continuousOn_fderiv_of_isOpen hU (by simp)
  have h2 : ∀ (i j : Fin 3), ContinuousOn (fun y => fderiv ℝ V y (Flat.ee i) j) U := fun i j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
      (h1.clm_apply continuousOn_const)
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
  fin_cases k
  · exact (h2 1 2).sub (h2 2 1)
  · exact (h2 2 0).sub (h2 0 2)
  · exact (h2 0 1).sub (h2 1 0)

/-- The inner product of two exact two-forms is a continuous function. -/
theorem model_two_cont {u v : VF M} (hu : IsSmooth u) (hv : IsSmooth v) :
    Continuous fun x => twoInner (rot u x) (rot v x) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨r₀, A, hr₀, hA, hch⟩ := exists_scaledChart (M := M)
  obtain ⟨Φ, G, h⟩ := hch p 1 one_pos le_rfl
  set ρ := r₀ / 1
  obtain ⟨hd1, hd2⟩ := chart_dens h
  have h0 : (0 : E) ∈ ball (0 : E) ρ := mem_ball_self h.radius_pos
  have hdi : ContDiffOn ℝ ∞ (fun y => (dens G y)⁻¹) (ball 0 ρ) :=
    hd1.inv fun y hy => by have := (hd2 y hy).1; positivity
  have hmat : ContDiffOn ℝ ∞ (mat G) (ball 0 ρ) := hdi.smul h.smooth_G
  have hcurl : ∀ {w : VF M}, IsSmooth w →
      ContinuousOn (chartCurl G (hat 1 Φ G w)) (ball 0 ρ) := fun hw =>
    model_curl_cont isOpen_ball (hmat.clm_apply (chart_hat_smooth h hw))
  have hF : ContinuousOn (fun y => twoInner (rot u (Φ y)) (rot v (Φ y))) (ball 0 ρ) := by
    refine ContinuousOn.congr ?_ fun y hy => chart_twoInner h hu hv hy
    exact (continuousOn_const.mul hdi.continuousOn).mul
      ((hmat.continuousOn.clm_apply (hcurl hu)).inner (hcurl hv))
  have hF0 := hF.continuousAt (isOpen_ball.mem_nhds h0)
  intro W hW
  rw [← h.center] at hW
  have h1 := inter_mem (hF0.preimage_mem_nhds hW) (isOpen_ball.mem_nhds h0)
  obtain ⟨s, hs, hso, h0s⟩ := _root_.mem_nhds_iff.1 h1
  have h2 := h.isOpen_image s (fun y hy => (hs hy).2) hso
  rw [Filter.mem_map]
  refine mem_of_superset (h2.mem_nhds ⟨0, h0s, h.center⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (hs hy).1

end Frame

section Integrals

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

theorem model_int {f : M → ℝ} (hf : Continuous f) : Integrable f (vol M) := by
  have := vol_finite (M := M)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (.of_forall fun x => hC x (mem_univ x))

variable {u v w : VF M}

theorem model_l2_symm (u v : VF M) : l2In u v = l2In v u := by
  simp only [l2In, real_inner_comm]

theorem model_l2_add (hu : IsSmooth u) (hv : IsSmooth v) (hw : IsSmooth w) :
    l2In (u + v) w = l2In u w + l2In v w := by
  rw [l2In, l2In, l2In, ← integral_add (model_int (model_inner_cont hu hw))
    (model_int (model_inner_cont hv hw))]
  simp only [Pi.add_apply, inner_add_left]

theorem model_l2_smul (r : ℝ) (u v : VF M) : l2In (r • u) v = r * l2In u v := by
  rw [l2In, l2In, ← integral_const_mul]
  simp only [Pi.smul_apply, real_inner_smul_left]

theorem model_l2_nonneg (u : VF M) : 0 ≤ l2In u u :=
  integral_nonneg fun _ => real_inner_self_nonneg

theorem model_h1_symm (u v : VF M) : h1In u v = h1In v u := by
  rw [h1In, h1In, model_l2_symm]
  simp only [model_two_symm]

theorem model_h1_add (hu : IsSmooth u) (hv : IsSmooth v) (hw : IsSmooth w) :
    h1In (u + v) w = h1In u w + h1In v w := by
  have h1 : ∫ x, twoInner (rot (u + v) x) (rot w x) ∂(vol M)
      = ∫ x, twoInner (rot u x) (rot w x) ∂(vol M)
        + ∫ x, twoInner (rot v x) (rot w x) ∂(vol M) := by
    rw [← integral_add (model_int (model_two_cont hu hw)) (model_int (model_two_cont hv hw))]
    simp only [model_rot_add hu hv, model_two_add]
  rw [h1In, h1In, h1In, model_l2_add hu hv hw, h1]
  ring

theorem model_h1_smul (r : ℝ) (hu : IsSmooth u) (v : VF M) :
    h1In (r • u) v = r * h1In u v := by
  rw [h1In, h1In, model_l2_smul, mul_add, ← integral_const_mul]
  simp only [model_rot_smul r hu, model_two_smul]

theorem model_two_int_nonneg (u : VF M) : 0 ≤ ∫ x, twoInner (rot u x) (rot u x) ∂(vol M) :=
  integral_nonneg fun _ => model_two_nonneg _

theorem model_l2_le_h1 (u : VF M) : l2In u u ≤ h1In u u := by
  have := model_two_int_nonneg u
  rw [h1In]
  linarith

theorem model_full (hu : IsSmooth u) (hd : ∀ x, divg u x = 0) : fullEnergy u = h1In u u := by
  rw [fullEnergy, h1In, l2In, ← integral_add (model_int (model_two_cont hu hu))
    (model_int (model_inner_cont hu hu))]
  simp only [hd, real_inner_self_eq_norm_sq]
  simp

theorem model_l2Sq (hu : IsSmooth u) : (l2Sq u).toReal = l2In u u := by
  rw [l2Sq, l2In, integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => real_inner_self_nonneg)
    (model_inner_cont hu hu).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [real_inner_self_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The operator `d* d + 1` maps smooth solenoidal fields to smooth solenoidal fields. -/
theorem model_strong (u : Sol M) : ∃ g : Sol M, ∀ v : Sol M, h1In u.1 v.1 = l2In g.1 v.1 := by
  obtain ⟨hu, hd⟩ := u.2
  have h1 := rot_smooth hu
  have h2 := codiff_smooth h1
  have h3 := divg_codiff h1 (model_rot_skew u.1)
  have h4 : codiff (rot u.1) ∈ Sol M := ⟨h2, h3⟩
  refine ⟨⟨codiff (rot u.1), h4⟩ + u, fun v => ?_⟩
  change _ = l2In (codiff (rot u.1) + u.1) v.1
  rw [model_l2_add h2 hu v.2.1, h1In, ← integral_codiff h1 (model_rot_skew u.1) v.2.1]
  rfl

end Integrals

end ClosedNS
