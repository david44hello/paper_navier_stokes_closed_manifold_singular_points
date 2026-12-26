-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Regular.Time

/-!
# Bounds of smooth fields of endomorphisms on a closed manifold

Global smooth fields that form a basis near a point, and the bound of a field of endomorphisms
that depends smoothly on time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

set_option linter.unusedSectionVars false

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

theorem regular_riem :
    IsContinuousRiemannianBundle E (fun x : M => TangentSpace (𝓡 3) x) := by
  obtain ⟨g, hg, hg'⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := 𝓡 3) (n := ∞)
    (F := E) (E := fun x : M => TangentSpace (𝓡 3) x)
  exact ⟨g, hg.continuous, hg'⟩

variable [T2Space M]

/-- Three smooth fields on the whole manifold that form a basis near a given point. -/
theorem regular_frame (x₀ : M) : ∃ (X : Fin 3 → VF M) (C : ℝ), 0 < C ∧ (∀ i, IsSmooth (X i)) ∧
    ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace (𝓡 3) x, ∃ a : Fin 3 → ℝ, v = ∑ i, a i • X i x ∧
      ∀ i, |a i| ≤ C * ‖v‖ := by
  have := regular_riem (M := M)
  set e := trivializationAt E (fun y : M => TangentSpace (𝓡 3) y) x₀ with he
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) x₀).mem_iff.1
    (e.open_baseSet.mem_nhds hx₀)
  obtain ⟨C, hC, hCx⟩ := eventually_norm_trivializationAt_lt E
    (fun y : M => TangentSpace (𝓡 3) y) x₀
  refine ⟨fun i => (f : M → ℝ) • e.localFrame b i, C, hC, fun i => ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport f.contMDiff.contMDiffOn e.open_baseSet hf
      (e.contMDiffOn_localFrame_baseSet ∞ b i)
  · filter_upwards [hCx, f.eventuallyEq_one, e.open_baseSet.mem_nhds hx₀] with x h1 h2 h3 v
    refine ⟨fun i => (e.basisAt b h3).repr v i, ?_, fun i => ?_⟩
    · conv_lhs => rw [← (e.basisAt b h3).sum_repr v]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [h2, h3]
    · have h4 : (e.basisAt b h3).repr v i = (e.continuousLinearMapAt ℝ x v) i := by
        simp [Trivialization.basisAt, hb, h3]
      change |(e.basisAt b h3).repr v i| ≤ C * ‖v‖
      rw [h4, ← Real.norm_eq_abs]
      have h5 := PiLp.norm_apply_le (e.continuousLinearMapAt ℝ x v) i
      refine h5.trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      gcongr

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- A field of endomorphisms that depends smoothly on time is bounded on compact time
intervals. -/
theorem regular_endo_bound {T : ℝ}
    {B : ℝ → ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hB : ∀ X : VF M, IsSmooth X → JointSmooth (Ico 0 T) fun t x => B t x (X x)) {b : ℝ}
    (hb : b < T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 b, ∀ x v, ‖B t x v‖ ≤ C * ‖v‖ := by
  have hsub : Icc 0 b ⊆ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hb⟩
  have hone : ∀ X : VF M, IsSmooth X → ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 b, ∀ x,
      ‖B t x (X x)‖ ≤ K := by
    intro X hX
    have h1 := (regular_fun_cont ((hB X hX).inner (hB X hX))).mono
      (prod_mono hsub (subset_refl (univ : Set M)))
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn h1
    refine ⟨√K, Real.sqrt_nonneg _, fun t ht x => ?_⟩
    have h2 := hK (t, x) ⟨ht, mem_univ _⟩
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq]
    exact (le_abs_self _).trans h2
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 b, ∀ x ∈ U, ∀ v,
      ‖B t x v‖ ≤ C * ‖v‖ := by
    intro x₀
    obtain ⟨X, C, hC, hX, hev⟩ := regular_frame (M := M) x₀
    choose K hK0 hK using fun i => hone (X i) (hX i)
    refine ⟨_, hev, ∑ i, C * K i, Finset.sum_nonneg fun i _ => mul_nonneg hC.le (hK0 i),
      fun t ht x hx v => ?_⟩
    obtain ⟨a, ha, ha'⟩ := hx v
    have h1 : B t x v = ∑ i, a i • B t x (X i x) := by
      conv_lhs => rw [ha]
      simp [map_sum]
    rw [h1, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |a i| * ‖B t x (X i x)‖ ≤ (C * ‖v‖) * K i :=
          mul_le_mul (ha' i) (hK i t ht x) (norm_nonneg _) (by positivity)
      _ = C * K i * ‖v‖ := by ring
  choose U hU C hC0 hC using hloc
  obtain ⟨s, hs⟩ := (isCompact_univ (X := M)).elim_nhds_subcover U fun x _ => hU x
  refine ⟨∑ y ∈ s, C y, Finset.sum_nonneg fun y _ => hC0 y, fun t ht x v => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs.2 (mem_univ x))
  refine (hC y t ht x hxy v).trans ?_
  gcongr
  exact Finset.single_le_sum (fun y _ => hC0 y) hy

end ClosedNS
