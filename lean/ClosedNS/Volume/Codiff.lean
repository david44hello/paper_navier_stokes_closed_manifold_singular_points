-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Volume.Calc

/-!
# The codifferential and the divergence

For a skew field `B` of endomorphisms and a vector field `φ`, the divergence of `B φ` is the
inner product of `φ` with the codifferential of `B` minus the inner product of `B` with the
two-form of `φ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

/-- Linear algebra: the pairing of a skew endomorphism with a skew part. -/
theorem volume_skew_trace {V ι : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (b : OrthonormalBasis ι ℝ V) (B N : V →L[ℝ] V)
    (hB : ∀ v w, ⟪B v, w⟫_ℝ = - ⟪v, B w⟫_ℝ) :
    ∑ i, ⟪B (N (b i)), b i⟫_ℝ
      = - ((1 / 2) * ∑ i, ⟪B (b i), (N - ContinuousLinearMap.adjoint N) (b i)⟫_ℝ) := by
  classical
  have h1 : ∑ i, ⟪B (b i), N (b i)⟫_ℝ = - ∑ i, ⟪B (N (b i)), b i⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB, real_inner_comm]
  have h2 : ∑ i, ⟪B (b i), ContinuousLinearMap.adjoint N (b i)⟫_ℝ
      = ∑ i, ⟪B (N (b i)), b i⟫_ℝ := by
    have h3 := LinearMap.trace_mul_comm ℝ (N : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] V)
    rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b] at h3
    calc _ = ∑ i, ⟪b i, N (B (b i))⟫_ℝ := Finset.sum_congr rfl fun i _ => by
          rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
      _ = ∑ i, ⟪b i, B (N (b i))⟫_ℝ := h3
      _ = _ := Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib]
  rw [h1, h2]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

theorem volume_ext_diffAt {x : M} (v : TangentSpace (𝓡 3) x) : volume_DiffAt (ext v) x :=
  FiberBundle.mdifferentiableAt_extend (𝓡 3) E v

theorem volume_ext_self {x : M} (v : TangentSpace (𝓡 3) x) : ext v x = v :=
  FiberBundle.extend_apply_self E v

/-- A smooth field of endomorphisms sends the local extension of a vector to a field that is
differentiable at the point. -/
theorem volume_endo_ext [T2Space M]
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hB : SmoothEndo B)
    {x : M} (v : TangentSpace (𝓡 3) x) : volume_DiffAt (fun y => B y (ext v y)) x := by
  obtain ⟨s, hs, hsv⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 3) E v
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) x).mem_iff.1
    (interior_mem_nhds.2 hs)
  have h1 : IsSmooth fun y => f y • ext v y :=
    ContMDiffOn.smul_section_of_tsupport f.contMDiff.contMDiffOn isOpen_interior hf
      (hsv.mono interior_subset)
  have h2 := volume_diffAt_of_smooth (hB _ h1) x
  refine MDifferentiableAt.congr_of_eventuallyEq h2 ?_
  filter_upwards [f.eventuallyEq_one] with y hy
  have h3 : f y = 1 := hy
  simp [h3]

/-- The product rule for a skew field applied to a vector field, paired with a vector. -/
theorem volume_endo_leibniz [T2Space M]
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hB : SmoothEndo B)
    (hskew : ∀ x v w, ⟪B x v, w⟫_ℝ = - ⟪v, B x w⟫_ℝ) {φ : VF M} (hφ : IsSmooth φ) {x : M}
    (v w : TangentSpace (𝓡 3) x) :
    ⟪nabla (fun y => B y (φ y)) x v, w⟫_ℝ
      = - ⟪nabla (fun y => B y (ext w y)) x v - B x (nabla (ext w) x v), φ x⟫_ℝ
        + ⟪B x (nabla φ x v), w⟫_ℝ := by
  have h1 := volume_metric (volume_diffAt_of_smooth (hB φ hφ) x) (volume_ext_diffAt w) v
  have h2 := volume_metric (volume_diffAt_of_smooth hφ x) (volume_endo_ext hB w) v
  have h3 : (fun y => ⟪B y (φ y), ext w y⟫_ℝ) = -fun y => ⟪φ y, B y (ext w y)⟫_ℝ := by
    funext y
    exact hskew y _ _
  rw [h3, mvfderiv_neg, neg_apply, h2] at h1
  simp only [volume_ext_self] at h1
  rw [inner_sub_left, hskew x (nabla φ x v) w, hskew x (nabla (ext w) x v) (φ x)]
  rw [hskew x (φ x)] at h1
  rw [real_inner_comm (φ x) (nabla (fun y => B y (ext w y)) x v),
    real_inner_comm (B x (φ x)) (nabla (ext w) x v), hskew x (φ x)]
  linarith

/-- The pointwise identity behind the adjoint relation of the codifferential. -/
theorem volume_divg_endo [T2Space M]
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hB : SmoothEndo B)
    (hskew : ∀ x v w, ⟪B x v, w⟫_ℝ = - ⟪v, B x w⟫_ℝ) {φ : VF M} (hφ : IsSmooth φ) (x : M) :
    divg (fun y => B y (φ y)) x = ⟪codiff B x, φ x⟫_ℝ
      - (1 / 2) * ∑ i, ⟪B x (frame x i), rot φ x (frame x i)⟫_ℝ := by
  rw [divg, Finset.sum_congr rfl fun i _ => volume_endo_leibniz hB hskew hφ (frame x i) (frame x i),
    Finset.sum_add_distrib, volume_skew_trace (frame x) (B x) (nabla φ x) (hskew x), codiff,
    inner_neg_left, sum_inner, Finset.sum_neg_distrib]
  rfl

end ClosedNS
