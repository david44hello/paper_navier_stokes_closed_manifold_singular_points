-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Smooth.Curvature

/-!
# Smoothness of the operations of vector calculus

The covariant derivative of the Levi-Civita connection, the two-form of a vector field, the
codifferential, the Hodge Laplacian and the Ricci curvature send smooth fields to smooth
fields.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- A field of endomorphisms of the tangent spaces is smooth if it sends smooth vector fields to
smooth vector fields. -/
def SmoothEndo (B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) : Prop :=
  ∀ X : VF M, IsSmooth X → IsSmooth fun x => B x (X x)

/-- Near every point of a Hausdorff manifold there is an orthonormal frame of vector fields that
are smooth on the whole manifold. -/
theorem smooth_exists_global_frame [T2Space M] (x₀ : M) : ∃ e : Fin 3 → VF M,
    (∀ i, IsSmooth (e i)) ∧ ∀ᶠ y in 𝓝 x₀,
      ∃ b : OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) y), ∀ i, b i = e i y := by
  obtain ⟨e, he⟩ := smooth_exists_frame x₀
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 he
  obtain ⟨χ, hχ⟩ : ∃ χ : SmoothBumpFunction (𝓡 3) x₀, tsupport χ ⊆ U :=
    ((SmoothBumpFunction.nhds_basis_support (I := 𝓡 3) (hUo.mem_nhds hxU)).ex_mem)
  refine ⟨fun i y => χ y • e i y, fun i => ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport (V := fun x : M => TangentSpace (𝓡 3) x)
      χ.contMDiff.contMDiffOn hUo hχ
      fun y hy => ContMDiffAt.contMDiffWithinAt ((hU y hy).1 i)
  · filter_upwards [he, χ.eventuallyEq_one] with y hy hy1
    obtain ⟨b, hb⟩ := hy.2
    exact ⟨b, fun i => by simp [hb, hy1]⟩

/-- A smooth field of endomorphisms keeps smoothness at one point. -/
theorem smooth_endo_at [T2Space M]
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hB : SmoothEndo B)
    {X : VF M} {x : M} (hX : smooth_At X x) : smooth_At (fun y => B y (X y)) x := by
  obtain ⟨e, he, hb⟩ := smooth_exists_global_frame x
  refine smooth_at_congr (smooth_at_sum (s := Finset.univ)
    (u := fun i y => ⟪e i y, X y⟫_ℝ • B y (e i y)) fun i _ =>
      smooth_at_smul (smooth_at_inner (he i x) hX) (hB _ (he i) x)) ?_
  filter_upwards [hb] with y hy
  obtain ⟨b, hb⟩ := hy
  conv_lhs => rw [← b.sum_repr' (X y)]
  simp [hb]

theorem nabla_smooth [T2Space M] {u : VF M} (hu : IsSmooth u) : SmoothEndo (nabla u) := by
  exact fun X hX x => smooth_nabla_at (hu x) (hX x)

theorem rot_smooth [T2Space M] {u : VF M} (hu : IsSmooth u) : SmoothEndo (rot u) := by
  intro X hX x
  refine smooth_of_inner fun Z hZ => ?_
  have h1 := smooth_at_inner (smooth_nabla_at (hu x) (hX x)) hZ
  have h2 := smooth_at_inner (hX x) (smooth_nabla_at (hu x) hZ)
  refine ContMDiffAt.congr_of_eventuallyEq (h1.sub h2) (Eventually.of_forall fun y => ?_)
  simp only [rot, _root_.sub_apply, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left]

theorem divg_smooth [T2Space M] {u : VF M} (hu : IsSmooth u) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (divg u) := by
  intro x₀
  obtain ⟨e, he, hb⟩ := smooth_exists_global_frame x₀
  have h1 : smooth_FunAt (fun y => ∑ i, ⟪nabla u y (e i y), e i y⟫_ℝ) x₀ :=
    contMDiffAt_finsetSum fun i _ =>
      smooth_at_inner (smooth_nabla_at (hu x₀) (he i x₀)) (he i x₀)
  refine ContMDiffAt.congr_of_eventuallyEq h1 ?_
  filter_upwards [hb] with y hy
  obtain ⟨b, hb⟩ := hy
  have h2 := smooth_sum_basis (frame y) b (fun v w => ⟪nabla u y v, w⟫_ℝ)
    (fun w => ⟨(innerₛₗ ℝ w).comp (nabla u y).toLinearMap, fun v => by
      simp [real_inner_comm]⟩)
    (fun v => ⟨innerₛₗ ℝ (nabla u y v), fun _ => rfl⟩)
  simp only [hb] at h2
  exact h2

set_option linter.unusedSectionVars false in
/-- The definition of the gradient does not depend on the frame. -/
theorem inner_grad {f : M → ℝ} {x : M} (v : TangentSpace (𝓡 3) x) :
    ⟪grad f x, v⟫_ℝ = mvfderiv (𝓡 3) f x v := by
  have h : v = ∑ i, ⟪frame x i, v⟫_ℝ • frame x i := ((frame x).sum_repr' v).symm
  conv_rhs => rw [h, map_sum]
  rw [grad, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, map_smul, smul_eq_mul, mul_comm]

theorem grad_smooth {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : IsSmooth (grad f) := by
  intro x₀
  refine smooth_of_inner fun Z hZ => ?_
  refine ContMDiffAt.congr_of_eventuallyEq (smooth_funAt_deriv (hf x₀) hZ)
    (Eventually.of_forall fun y => ?_)
  exact inner_grad (Z y)

/-- The covariant derivative of a field of endomorphisms, as an operation on vector fields, sees
only the value of the field at the point. -/
theorem smooth_codiff_tensorial [T2Space M]
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hB : SmoothEndo B) {x : M}
    (v : TangentSpace (𝓡 3) x) :
    smooth_Tensorial (fun u => nabla (fun y => B y (u y)) x v - B x (nabla u x v)) x where
  smul {f u} hf hu := by
    have h1 : nabla (fun y => B y (f y • u y)) x v
        = f x • nabla (fun y => B y (u y)) x v + mvfderiv (𝓡 3) f x v • B x (u x) := by
      simp_rw [map_smul]
      exact smooth_nabla_smul hf (smooth_endo_at hB hu) v
    rw [h1, smooth_nabla_smul hf hu, map_add, map_smul, map_smul]
    module
  add {u w} hu hw := by
    have h1 : nabla (fun y => B y (u y + w y)) x
        = nabla (fun y => B y (u y)) x + nabla (fun y => B y (w y)) x := by
      simp_rw [map_add]
      exact smooth_nabla_add (smooth_endo_at hB hu) (smooth_endo_at hB hw)
    rw [h1, smooth_nabla_add hu hw, _root_.add_apply, _root_.add_apply,
      map_add]
    module

theorem codiff_smooth [T2Space M] {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hB : SmoothEndo B) : IsSmooth (codiff B) := by
  intro x₀
  obtain ⟨e, he, hb⟩ := smooth_exists_global_frame x₀
  have h1 : smooth_At (fun y => - ∑ i, (nabla (fun z => B z (e i z)) y (e i y)
      - B y (nabla (e i) y (e i y)))) x₀ :=
    smooth_at_neg (smooth_at_sum fun i _ => smooth_at_sub
      (smooth_nabla_at (hB _ (he i) x₀) (he i x₀))
      (smooth_endo_at hB (smooth_nabla_at (he i x₀) (he i x₀))))
  refine smooth_at_congr h1 ?_
  filter_upwards [hb] with y hy
  obtain ⟨b, hb⟩ := hy
  have ht := fun v => smooth_codiff_tensorial hB (x := y) v
  have h2 := smooth_sum_basis (frame y) b
    (fun v w => nabla (fun z => B z (ext w z)) y v - B y (nabla (ext w) y v))
    (fun w => ⟨(nabla (fun z => B z (ext w z)) y - (B y).comp (nabla (ext w) y)).toLinearMap,
      fun _ => rfl⟩)
    (fun v => smooth_tensorial_ext (ht v))
  rw [codiff, h2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 := smooth_tensorial_pointwise (ht (b i)) (smooth_ext_at (b i)) (he i y)
    (by rw [smooth_ext_self, hb])
  simp only [hb] at h3 ⊢
  exact h3

theorem hodgeLap_smooth [T2Space M] {u : VF M} (hu : IsSmooth u) : IsSmooth (hodgeLap u) := by
  exact fun x => smooth_at_sub (codiff_smooth (rot_smooth hu) x) (grad_smooth (divg_smooth hu) x)

/-- The Ricci curvature is a smooth field of linear maps. -/
theorem ricci_endo [T2Space M] :
    ∃ c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x, SmoothEndo c ∧
      ∀ x v, c x v = ricci x v := by
  choose L hL using smooth_ricci_linear (M := M)
  refine ⟨fun x => LinearMap.toContinuousLinearMap (L x), fun X hX x₀ => ?_,
    fun x v => (hL x v).symm⟩
  obtain ⟨e, he, hb⟩ := smooth_exists_global_frame x₀
  have h1 : smooth_At (fun y => ∑ j, (∑ i, ⟪riem (e i) X (e j) y, e i y⟫_ℝ) • e j y) x₀ :=
    smooth_at_sum fun j _ => smooth_at_smul (contMDiffAt_finsetSum fun i _ =>
      smooth_at_inner (smooth_riem_at (he i x₀) (hX x₀) (he j x₀)) (he i x₀)) (he j x₀)
  refine smooth_at_congr h1 ?_
  filter_upwards [hb] with y hy
  obtain ⟨b, hb⟩ := hy
  refine ((hL y (X y)).symm.trans (smooth_ricci_basis b (X y))).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hb]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb, ← smooth_riem_value (he i y) (hX y) (he j y)]

/-- The transport term is the two-form applied to the velocity plus a gradient. -/
theorem nabla_self [T2Space M] {u : VF M} (hu : IsSmooth u) (x : M) :
    nabla u x (u x) = rot u x (u x) + grad (fun y => ‖u y‖ ^ 2 / 2) x := by
  refine ext_inner_right ℝ fun v => ?_
  have h1 : mvfderiv (𝓡 3) (fun y => ‖u y‖ ^ 2 / 2) x v = ⟪u x, nabla u x v⟫_ℝ := by
    have h2 : (fun y => ‖u y‖ ^ 2 / 2) = fun y => (2 : ℝ)⁻¹ • ⟪u y, u y⟫_ℝ := by
      funext y
      rw [real_inner_self_eq_norm_sq, smul_eq_mul]
      ring
    have h3 := smooth_nabla_inner (hu x) (hu x) v
    rw [real_inner_comm] at h3
    rw [h2, mvfderiv_fun_const_smul, _root_.smul_apply, h3, smul_eq_mul]
    ring
  rw [inner_add_left, inner_grad, h1, rot, _root_.sub_apply, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-- The differential of an exact one-form is zero. -/
theorem rot_grad [T2Space M] {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    rot (grad f) x = 0 := by
  have key : ∀ v w : TangentSpace (𝓡 3) x, ⟪nabla (grad f) x v, w⟫_ℝ
      = mvfderiv (𝓡 3) (fun y => mvfderiv (𝓡 3) f y (ext w y)) x v
        - mvfderiv (𝓡 3) f x (nabla (ext w) x v) := by
    intro v w
    have h := smooth_nabla_inner (grad_smooth hf x) (smooth_ext_at w) v
    simp only [inner_grad, smooth_ext_self] at h
    rw [h]
    ring
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  have ht := smooth_nabla_torsion (smooth_ext_at v) (smooth_ext_at w)
  have hb := smooth_bracket_apply (hf x) (smooth_ext_at v) (smooth_ext_at w)
  rw [← ht, map_sub] at hb
  simp only [smooth_ext_self] at hb
  have h1 : ⟪rot (grad f) x v, w⟫_ℝ = ⟪nabla (grad f) x v, w⟫_ℝ - ⟪nabla (grad f) x w, v⟫_ℝ := by
    rw [rot, _root_.sub_apply, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm v]
  rw [h1, key v w, key w v, _root_.zero_apply, inner_zero_left]
  linarith

end ClosedNS
