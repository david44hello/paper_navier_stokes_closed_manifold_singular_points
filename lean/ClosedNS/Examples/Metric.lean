-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defs

/-!
# The metric that an immersion induces

A smooth map of a three-dimensional manifold to a Euclidean space, with injective derivative at
every point, pulls the scalar product back to a smooth Riemannian metric.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

/-- The set where an injective linear map has norm less than one is bounded. -/
theorem examples_bounded {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : V →L[ℝ] W)
    (hL : Function.Injective L) :
    Bornology.IsVonNBounded ℝ {v : V | ⟪L v, L v⟫_ℝ < 1} := by
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith L.toLinearMap
    (LinearMap.ker_eq_bot.2 hL)
  rw [NormedSpace.isVonNBounded_iff]
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := K)).subset fun v hv => ?_
  have h1 : ‖L v‖ < 1 := by
    have h2 : ⟪L v, L v⟫_ℝ < 1 := hv
    rw [real_inner_self_eq_norm_sq] at h2
    nlinarith [norm_nonneg (L v)]
  have h3 : ‖v‖ ≤ K * ‖L v‖ := by simpa using hK.le_mul_dist v 0
  rw [mem_closedBall_zero_iff]
  nlinarith [K.coe_nonneg]

/-- The pull-back of the scalar product by a linear map. -/
def examples_pull {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (L : V →L[ℝ] W) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ L) ∘L (innerSL ℝ) ∘L L

/-- The value of the pulled back scalar product. -/
@[simp] theorem examples_pull_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (L : V →L[ℝ] W) (v w : V) :
    examples_pull L v w = ⟪L v, L w⟫_ℝ := rfl

/-- The pulled back scalar product depends smoothly on the linear map. -/
theorem examples_pull_contDiff {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ContDiff ℝ ∞ fun L : V →L[ℝ] W => examples_pull L := by
  have h1 : ContDiff ℝ ∞ fun L : V →L[ℝ] W =>
      (ContinuousLinearMap.precomp ℝ L : (W →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ) := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] W)
      (F := (W →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ) (n := ∞) (ContinuousLinearMap.compL ℝ V W ℝ).flip
  have h2 : ContDiff ℝ ∞ fun L : V →L[ℝ] W => (innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ) ∘L L :=
    contDiff_const.clm_comp contDiff_id
  exact h1.clm_comp h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The derivative of a map to a vector space, as a map to this space. -/
def examples_deriv (ι : M → W) (x : M) : TangentSpace (𝓡 3) x →L[ℝ] W :=
  mfderiv (𝓡 3) 𝓘(ℝ, W) ι x

/-- The pulled back scalar product depends smoothly on the point. -/
theorem examples_pull_smooth {ι : M → W} (hι : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ ι) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) x
        (examples_pull (examples_deriv ι x))) := by
  intro x₀
  rw [contMDiffAt_section_iff]
  have h1 := ContMDiffAt.mfderiv_const (hι x₀) (m := ∞) (by simp)
  have h2 := (examples_pull_contDiff (W := W) (V := E)).contMDiff.contMDiffAt.comp x₀ h1
  refine h2.congr_of_eventuallyEq ?_
  have hmem : (trivializationAt E (fun x : M => TangentSpace (𝓡 3) x) x₀).baseSet ∈ 𝓝 x₀ :=
    (trivializationAt E (fun x : M => TangentSpace (𝓡 3) x) x₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x₀)
  filter_upwards [hmem] with x hx
  have key : ∀ v : E, inTangentCoordinates (𝓡 3) 𝓘(ℝ, W) id ι (mfderiv (𝓡 3) 𝓘(ℝ, W) ι) x₀ x v
      = examples_deriv ι x
        ((trivializationAt E (fun x : M => TangentSpace (𝓡 3) x) x₀).symm x v) := by
    intro v
    change (trivializationAt W (TangentSpace 𝓘(ℝ, W)) (ι x₀)).continuousLinearMapAt ℝ (ι x)
      (mfderiv (𝓡 3) 𝓘(ℝ, W) ι x
        ((trivializationAt E (fun x : M => TangentSpace (𝓡 3) x) x₀).symmL ℝ x v)) = _
    rw [TangentBundle.continuousLinearMapAt_model_space, Trivialization.symmL_apply]
    · rfl
    · exact hx
  ext v w
  rw [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hx hx (by simp), Function.comp_apply, examples_pull_apply,
    examples_pull_apply, key v, key w]
  simp

/-- An immersion in a Euclidean space induces a smooth Riemannian metric. -/
theorem examples_metric {ι : M → W} (hι : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ ι)
    (hinj : ∀ x, Function.Injective (examples_deriv ι x)) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x),
      ∀ (x : M) (v w : TangentSpace (𝓡 3) x),
        g.inner x v w = ⟪examples_deriv ι x v, examples_deriv ι x w⟫_ℝ := by
  refine ⟨{ inner := fun x => examples_pull (examples_deriv ι x)
            symm := fun x v w => real_inner_comm _ _
            pos := fun x v hv => ?_
            isVonNBounded := fun x => ?_
            contMDiff := examples_pull_smooth hι }, fun x v w => rfl⟩
  · refine real_inner_self_pos.2 fun h => hv ?_
    exact hinj x (h.trans (map_zero _).symm)
  · exact examples_bounded (V := E) (examples_deriv ι x) (hinj x)

end ClosedNS
