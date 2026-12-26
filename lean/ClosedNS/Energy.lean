-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Volume

/-!
# The energy space of solenoidal fields

Smooth solenoidal fields on a closed manifold with two inner products, that of `L²` and that of
the form `d* d + 1`, and the two Hilbert spaces `H` and `V` obtained by completion. The heat flow
of `d* d + 1` on `V`, and the quadratic source of the equations, represented by an element of `V`
through the inner product of `V`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M]


omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- A smooth vector field is differentiable at every point. -/
private theorem sol_mdiffAt {u : VF M} (hu : IsSmooth u) (x : M) :
    MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) x :=
  (hu x).mdifferentiableAt (by simp)

omit [MeasurableSpace M] [BorelSpace M] in
private theorem sol_nabla_zero (x : M) : nabla (0 : VF M) x = 0 :=
  (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.zero

omit [MeasurableSpace M] [BorelSpace M] in
private theorem sol_nabla_add {u v : VF M} (hu : IsSmooth u) (hv : IsSmooth v) (x : M) :
    nabla (u + v) x = nabla u x + nabla v x :=
  (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.add
    (sol_mdiffAt hu x) (sol_mdiffAt hv x)

omit [MeasurableSpace M] [BorelSpace M] in
private theorem sol_nabla_smul (r : ℝ) {u : VF M} (hu : IsSmooth u) (x : M) :
    nabla (r • u) x = r • nabla u x :=
  (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.smul_const r
    (sol_mdiffAt hu x)

theorem sol_zero : IsSmooth (0 : VF M) ∧ ∀ x : M, divg (0 : VF M) x = 0 := by
  refine ⟨Bundle.contMDiff_zeroSection ℝ (fun x : M => TangentSpace (𝓡 3) x), fun x => ?_⟩
  simp [divg, sol_nabla_zero]

theorem sol_add {u v : VF M} (hu : IsSmooth u ∧ ∀ x, divg u x = 0)
    (hv : IsSmooth v ∧ ∀ x, divg v x = 0) : IsSmooth (u + v) ∧ ∀ x, divg (u + v) x = 0 := by
  refine ⟨ContMDiff.add_section hu.1 hv.1, fun x => ?_⟩
  have h1 := hu.2 x
  have h2 := hv.2 x
  simp only [divg] at h1 h2 ⊢
  have key : ∀ w, nabla (u + v) x w = nabla u x w + nabla v x w := fun w => by
    rw [sol_nabla_add hu.1 hv.1]; rfl
  simp only [key, inner_add_left, Finset.sum_add_distrib, h1, h2, add_zero]

theorem sol_smul (r : ℝ) {u : VF M} (hu : IsSmooth u ∧ ∀ x, divg u x = 0) :
    IsSmooth (r • u) ∧ ∀ x, divg (r • u) x = 0 := by
  refine ⟨ContMDiff.const_smul_section hu.1, fun x => ?_⟩
  have h1 := hu.2 x
  simp only [divg] at h1 ⊢
  have key : ∀ w, nabla (r • u) x w = r • nabla u x w := fun w => by
    rw [sol_nabla_smul r hu.1]; rfl
  simp only [key, real_inner_smul_left, ← Finset.mul_sum, h1, mul_zero]

variable (M) in
/-- The smooth solenoidal vector fields. -/
def Sol : Submodule ℝ (VF M) where
  carrier := {u | IsSmooth u ∧ ∀ x, divg u x = 0}
  zero_mem' := sol_zero
  add_mem' := sol_add
  smul_mem' := fun r _ hu => sol_smul r hu

theorem mem_Sol {u : VF M} : u ∈ Sol M ↔ IsSmooth u ∧ ∀ x, divg u x = 0 := Iff.rfl

/-- The inner product of `L²`. -/
def l2In (u v : VF M) : ℝ := ∫ x, ⟪u x, v x⟫_ℝ ∂(vol M)

/-- The inner product of the form `d* d + 1`. -/
def h1In (u v : VF M) : ℝ := ∫ x, twoInner (rot u x) (rot v x) ∂(vol M) + l2In u v

variable (M) in
/-- The completions `H` and `V` of the smooth solenoidal fields in the two norms, with the
inclusion `j` of `V` in `H`. -/
structure EnergyModel where
  /-- the completion in the norm of `L²` -/
  H : Type u
  /-- the completion in the norm of the form `d* d + 1` -/
  V : Type u
  [normedH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℝ H]
  [completeH : CompleteSpace H]
  [normedV : NormedAddCommGroup V]
  [innerV : InnerProductSpace ℝ V]
  [completeV : CompleteSpace V]
  /-- smooth fields as elements of `H` -/
  toH : Sol M →ₗ[ℝ] H
  /-- smooth fields as elements of `V` -/
  toV : Sol M →ₗ[ℝ] V
  /-- the inclusion of `V` in `H` -/
  j : V →L[ℝ] H
  inner_toH : ∀ u v : Sol M, ⟪toH u, toH v⟫_ℝ = l2In u.1 v.1
  inner_toV : ∀ u v : Sol M, ⟪toV u, toV v⟫_ℝ = h1In u.1 v.1
  dense_toH : DenseRange toH
  dense_toV : DenseRange toV
  j_toV : ∀ u : Sol M, j (toV u) = toH u
  j_injective : Function.Injective j
  /-- the operator `d* d + 1` maps smooth solenoidal fields to elements of `H` -/
  strong : ∀ u : Sol M, ∃ h : H, ∀ v : V, ⟪toV u, v⟫_ℝ = ⟪h, j v⟫_ℝ

attribute [instance] EnergyModel.normedH EnergyModel.innerH EnergyModel.completeH
  EnergyModel.normedV EnergyModel.innerV EnergyModel.completeV

/-- The heat flow `S t = e^{-tL}` of `L = d* d + 1` on `V`, and `D t = L e^{-tL}`. A functional on
`V` is represented by an element `q` of `V`, and `D t q` is the response at time `t`. -/
structure IsHeat (𝓜 : EnergyModel M) (S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V) : Prop where
  S_zero : S 0 = 1
  S_add : ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) = S s ∘L S t
  S_norm : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1
  S_cont : ∀ x, ContinuousOn (fun t => S t x) (Ici 0)
  S_symm : ∀ t, 0 ≤ t → ∀ x y, ⟪S t x, y⟫_ℝ = ⟪x, S t y⟫_ℝ
  D_norm : ∀ t, 0 < t → ‖D t‖ ≤ t⁻¹
  jD_norm : ∀ t, 0 < t → ‖𝓜.j ∘L D t‖ ≤ t ^ (-(1 / 2) : ℝ)
  D_symm : ∀ t, 0 < t → ∀ x y, ⟪D t x, y⟫_ℝ = ⟪x, D t y⟫_ℝ
  D_add : ∀ s t, 0 ≤ s → 0 < t → D (s + t) = S s ∘L D t
  D_cont : ∀ x, ContinuousOn (fun t => D t x) (Ioi 0)
  /-- the weak form of `∂ₜ u + L u = r`, tested with smooth solenoidal fields, is equivalent to
  the integral equation, tested in `V` -/
  weak_iff : ∀ (b : ℝ) (u : ℝ → 𝓜.V) (r : ℝ → 𝓜.V →L[ℝ] ℝ), 0 ≤ b → ContinuousOn u (Icc 0 b) →
    ContinuousOn r (Icc 0 b) →
    ((∀ φ : Sol M, ∀ t ∈ Icc 0 b, ⟪𝓜.j (u t), 𝓜.toH φ⟫_ℝ - ⟪𝓜.j (u 0), 𝓜.toH φ⟫_ℝ
        = ∫ s in (0 : ℝ)..t, (r s (𝓜.toV φ) - ⟪u s, 𝓜.toV φ⟫_ℝ)) ↔
      ∀ ψ : Sol M, ∀ t ∈ Icc 0 b, ⟪u t, 𝓜.toV ψ⟫_ℝ = ⟪S t (u 0), 𝓜.toV ψ⟫_ℝ
        + ∫ s in (0 : ℝ)..t, r s (D (t - s) (𝓜.toV ψ)))

/-- `Q v w` represents the source `- (d w)(v, ·)`. Up to a gradient this is minus the transport term
`∇_v w`, symmetrized, and for `w = v` it is `- ∇_v v` up to a gradient. -/
def IsSource (𝓜 : EnergyModel M) (Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V) : Prop :=
  ∀ u w φ : Sol M, ⟪Q (𝓜.toV u) (𝓜.toV w), 𝓜.toV φ⟫_ℝ
    = - ∫ x, ⟪rot w.1 x (u.1 x), φ.1 x⟫_ℝ ∂(vol M)

/-- `Z v` represents the term `c v` of order zero, where `c` is a field of endomorphisms. -/
def IsZeroOrder (𝓜 : EnergyModel M)
    (c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
    (Z : 𝓜.V →L[ℝ] 𝓜.V) : Prop :=
  ∀ u φ : Sol M, ⟪Z (𝓜.toV u), 𝓜.toV φ⟫_ℝ = ∫ x, ⟪c x (u.1 x), φ.1 x⟫_ℝ ∂(vol M)

open scoped Classical in
/-- A vector field as an element of `V`, zero if it is not smooth and solenoidal. -/
def EnergyModel.ofField (𝓜 : EnergyModel M) (u : VF M) : 𝓜.V :=
  if h : u ∈ Sol M then 𝓜.toV ⟨u, h⟩ else 0

/-- The elements of `V` that are limits of smooth solenoidal fields which vanish outside `s`. -/
def EnergyModel.suppIn (𝓜 : EnergyModel M) (s : Set M) : Set 𝓜.V :=
  closure {v | ∃ u : Sol M, (∀ x, x ∉ s → u.1 x = 0) ∧ 𝓜.toV u = v}

end ClosedNS
