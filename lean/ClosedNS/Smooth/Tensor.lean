-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Smooth.Connection

/-!
# Operations on smooth fields that depend on the value at one point only

An operation on vector fields that is additive and linear over functions depends, at a point `x`,
only on the value of the field at `x`, and it is linear in this value. Here this is stated for
fields that are smooth at `x`, so that it can be used for the curvature. A sum over an
orthonormal basis of an expression that is linear in both places does not depend on the basis.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Module Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

/-- A sum over an orthonormal basis of a bilinear expression does not depend on the basis. -/
theorem smooth_sum_basis {V W ι κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι ℝ V)
    (b' : OrthonormalBasis κ ℝ V) (F : V → V → W)
    (h1 : ∀ w, ∃ L : V →ₗ[ℝ] W, ∀ v, F v w = L v)
    (h2 : ∀ v, ∃ L : V →ₗ[ℝ] W, ∀ w, F v w = L w) :
    ∑ i, F (b i) (b i) = ∑ j, F (b' j) (b' j) := by
  have hl : ∀ v w, F v w = ∑ j, ⟪b' j, v⟫_ℝ • F (b' j) w := by
    intro v w
    obtain ⟨L, hL⟩ := h1 w
    simp_rw [hL]
    conv_lhs => rw [← b'.sum_repr' v]
    simp
  have hr : ∀ v w, F v w = ∑ i, ⟪b i, w⟫_ℝ • F v (b i) := by
    intro v w
    obtain ⟨L, hL⟩ := h2 v
    simp_rw [hL]
    conv_lhs => rw [← b.sum_repr' w]
    simp
  calc ∑ i, F (b i) (b i) = ∑ i, ∑ j, ⟪b' j, b i⟫_ℝ • F (b' j) (b i) :=
        Finset.sum_congr rfl fun i _ => hl _ _
    _ = ∑ j, ∑ i, ⟪b' j, b i⟫_ℝ • F (b' j) (b i) := Finset.sum_comm
    _ = ∑ j, F (b' j) (b' j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hr (b' j) (b' j)]
        exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

/-- An operation on vector fields that is additive and linear over smooth functions, for fields
that are smooth at `x`. -/
structure smooth_Tensorial {A : Type*} [AddCommGroup A] [Module ℝ A] (Φ : VF M → A) (x : M) :
    Prop where
  smul : ∀ {f : M → ℝ} {u : VF M}, smooth_FunAt f x → smooth_At u x →
    Φ (fun y => f y • u y) = f x • Φ u
  add : ∀ {u v : VF M}, smooth_At u x → smooth_At v x → Φ (fun y => u y + v y) = Φ u + Φ v

variable {A : Type*} [AddCommGroup A] [Module ℝ A] {Φ : VF M → A} {x : M}

/-- Such an operation sees only the field near the point. -/
theorem smooth_tensorial_congr (hΦ : smooth_Tensorial Φ x) {u v : VF M} (hu : smooth_At u x)
    (h : ∀ᶠ y in 𝓝 x, v y = u y) : Φ v = Φ u := by
  classical
  let g : M → ℝ := fun y => if v y = u y then 1 else 0
  have hg1 : g =ᶠ[𝓝 x] fun _ => 1 := h.mono fun y hy => by simp [g, hy]
  have hg : smooth_FunAt g x := ContMDiffAt.congr_of_eventuallyEq contMDiffAt_const hg1
  have hgx : g x = 1 := hg1.self_of_nhds
  have he : (fun y => g y • v y) = fun y => g y • u y := by
    funext y
    by_cases hy : v y = u y
    · simp [g, hy]
    · simp [g, hy]
  have h1 := hΦ.smul hg (smooth_at_congr hu h)
  have h2 := hΦ.smul hg hu
  rw [hgx, one_smul] at h1 h2
  rw [← h1, ← h2, he]

theorem smooth_tensorial_zero (hΦ : smooth_Tensorial Φ x) : Φ (fun _ => 0) = 0 := by
  have h := hΦ.smul (f := fun _ => (0 : ℝ)) contMDiffAt_const
    (smooth_ext_at (0 : TangentSpace (𝓡 3) x))
  simpa using h

theorem smooth_tensorial_sum (hΦ : smooth_Tensorial Φ x) {ι : Type*} (s : Finset ι)
    (u : ι → VF M) (hu : ∀ i, smooth_At (u i) x) :
    Φ (fun y => ∑ i ∈ s, u i y) = ∑ i ∈ s, Φ (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smooth_tensorial_zero hΦ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hΦ.add (hu a) (smooth_at_sum fun i _ => hu i), ih]

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- Such an operation is a linear function of the value of the field at the point. -/
theorem smooth_tensorial_linear (hΦ : smooth_Tensorial Φ x) :
    ∃ L : TangentSpace (𝓡 3) x →ₗ[ℝ] A, ∀ u : VF M, smooth_At u x → Φ u = L (u x) := by
  obtain ⟨e, he⟩ := smooth_exists_frame x
  have hs := he.self_of_nhds.1
  refine ⟨∑ i, (innerₛₗ ℝ (e i x)).smulRight (Φ (e i)), fun u hu => ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, u y = ∑ i, ⟪e i y, u y⟫_ℝ • e i y := by
    filter_upwards [he] with y hy
    obtain ⟨b, hb⟩ := hy.2
    refine (b.sum_repr' (u y)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [hb]
  have h2 : ∀ i, smooth_At (fun y => ⟪e i y, u y⟫_ℝ • e i y) x := fun i =>
    smooth_at_smul (smooth_at_inner (hs i) hu) (hs i)
  rw [smooth_tensorial_congr hΦ (smooth_at_sum fun i _ => h2 i) h1,
    smooth_tensorial_sum hΦ _ _ h2]
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply]
  exact Finset.sum_congr rfl fun i _ => hΦ.smul (smooth_at_inner (hs i) hu) (hs i)

/-- Two fields with the same value at the point give the same result. -/
theorem smooth_tensorial_pointwise (hΦ : smooth_Tensorial Φ x) {u v : VF M} (hu : smooth_At u x)
    (hv : smooth_At v x) (h : u x = v x) : Φ u = Φ v := by
  obtain ⟨L, hL⟩ := smooth_tensorial_linear hΦ
  rw [hL u hu, hL v hv, h]

/-- The operation on the extensions of tangent vectors is linear. -/
theorem smooth_tensorial_ext (hΦ : smooth_Tensorial Φ x) :
    ∃ L : TangentSpace (𝓡 3) x →ₗ[ℝ] A, ∀ v, Φ (ext v) = L v := by
  obtain ⟨L, hL⟩ := smooth_tensorial_linear hΦ
  exact ⟨L, fun v => by rw [hL _ (smooth_ext_at v), smooth_ext_self]⟩

end ClosedNS
