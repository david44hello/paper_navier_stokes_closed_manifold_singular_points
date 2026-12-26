-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Model
public import ClosedNS.Elliptic

/-!
# Smooth solenoidal fields and the powers of the inverse square root

For a smooth solenoidal field `u` the operator `d* d + 1` gives a smooth solenoidal field, and
the square of `J` is the inverse of this operator.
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

variable [CompactSpace M] [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
theorem levelChart_rot_skew (u : VF M) (x : M) (v w : TangentSpace (𝓡 3) x) :
    ⟪rot u x v, w⟫_ℝ = - ⟪v, rot u x w⟫_ℝ := by
  simp only [rot, _root_.sub_apply, inner_sub_left, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- The operator `d* d + 1` on smooth solenoidal fields. -/
def levelChart_op (u : Sol M) : Sol M :=
  ⟨codiff (rot u.1) + u.1, sol_add
    ⟨codiff_smooth (rot_smooth u.2.1),
      divg_codiff (rot_smooth u.2.1) (levelChart_rot_skew u.1)⟩ u.2⟩

theorem levelChart_op_apply (u : Sol M) (x : M) :
    (levelChart_op u).1 x = codiff (rot u.1) x + u.1 x := rfl

theorem levelChart_op_surjective (f : Sol M) : ∃ u : Sol M, levelChart_op u = f := by
  obtain ⟨u, hu⟩ := resolvent_strong f
  exact ⟨u, Subtype.ext (funext hu)⟩

theorem levelChart_l2In_op (u φ : Sol M) : l2In (levelChart_op u).1 φ.1 = h1In u.1 φ.1 := by
  have h1 := integral_codiff (rot_smooth u.2.1) (levelChart_rot_skew u.1) φ.2.1
  have hc1 : Continuous fun x => ⟪codiff (rot u.1) x, φ.1 x⟫_ℝ :=
    (ContMDiff.inner_bundle (E := fun x : M => TangentSpace (𝓡 3) x)
      (codiff_smooth (rot_smooth u.2.1)) φ.2.1).continuous
  have hc2 : Continuous fun x => ⟪u.1 x, φ.1 x⟫_ℝ :=
    (ContMDiff.inner_bundle (E := fun x : M => TangentSpace (𝓡 3) x) u.2.1 φ.2.1).continuous
  rw [h1In, ← h1, l2In, l2In, ← integral_add (volume_integrable hc1) (volume_integrable hc2)]
  simp_rw [levelChart_op_apply, inner_add_left]

variable {𝓜 : EnergyModel M} {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V}
    {J : 𝓜.H →L[ℝ] 𝓜.H} {T N D' : ℝ → 𝓜.H →L[ℝ] 𝓜.H} {U : 𝓜.V ≃ₗᵢ[ℝ] 𝓜.H}

theorem levelChart_J_op (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) (u : Sol M) :
    J (𝓜.toH (levelChart_op u)) = U (𝓜.toV u) := by
  have key : ∀ v : 𝓜.V, ⟪𝓜.toH (levelChart_op u), 𝓜.j v⟫_ℝ = ⟪𝓜.toV u, v⟫_ℝ := by
    intro v
    refine 𝓜.dense_toV.induction_on (p := fun v =>
      ⟪𝓜.toH (levelChart_op u), 𝓜.j v⟫_ℝ = ⟪𝓜.toV u, v⟫_ℝ) v ?_ fun φ => ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [𝓜.j_toV, 𝓜.inner_toH, 𝓜.inner_toV, levelChart_l2In_op]
  refine ext_inner_right ℝ fun w => ?_
  obtain ⟨v, rfl⟩ := U.surjective w
  rw [hF.J_symm, ← hU, key, LinearIsometryEquiv.inner_map_map]

theorem levelChart_J_J_op (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) (u : Sol M) :
    𝓜.toH u = J (J (𝓜.toH (levelChart_op u))) := by
  rw [levelChart_J_op hF hU, ← hU, 𝓜.j_toV]

theorem levelChart_pow_injective (hF : IsRootFlow J T N D') (m : ℕ) :
    Function.Injective (J ^ m) := by
  induction m with
  | zero => exact fun x y h => h
  | succ m ih =>
    intro x y h
    rw [pow_succ] at h
    exact hF.J_injective (ih h)

theorem levelChart_pow_norm (hF : IsRootFlow J T N D') (m : ℕ) (x : 𝓜.H) :
    ‖(J ^ m) x‖ ≤ ‖x‖ := by
  induction m generalizing x with
  | zero => exact le_rfl
  | succ m ih =>
    rw [pow_succ]
    refine (ih (J x)).trans ((J.le_opNorm x).trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) hF.J_norm

theorem levelChart_pow_add (a b : ℕ) (x : 𝓜.H) : (J ^ (a + b)) x = (J ^ a) ((J ^ b) x) := by
  rw [pow_add]; rfl

/-- One step down by two powers. -/
theorem levelChart_op_level (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) {u : Sol M}
    {x : 𝓜.H} {m : ℕ} (h : 𝓜.toH u = (J ^ (m + 2)) x) :
    𝓜.toH (levelChart_op u) = (J ^ m) x := by
  refine levelChart_pow_injective hF 2 ?_
  rw [← levelChart_pow_add, add_comm, ← h, levelChart_J_J_op hF hU u]
  rfl

theorem levelChart_mem_range (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) (m : ℕ) :
    ∀ u : Sol M, ∃ x, 𝓜.toH u = (J ^ m) x := by
  induction m using Nat.twoStepInduction with
  | zero => exact fun u => ⟨_, rfl⟩
  | one => exact fun u => ⟨U (𝓜.toV u), by rw [pow_one, ← hU, 𝓜.j_toV]⟩
  | more m ih _ =>
    intro u
    obtain ⟨x, hx⟩ := ih (levelChart_op u)
    refine ⟨x, ?_⟩
    rw [levelChart_J_J_op hF hU u, hx, add_comm, levelChart_pow_add]
    rfl

theorem levelChart_dense (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) (m : ℕ) :
    Dense {x : 𝓜.H | ∃ u : Sol M, 𝓜.toH u = (J ^ m) x} := by
  induction m using Nat.twoStepInduction with
  | zero =>
    refine 𝓜.dense_toH.mono ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  | one =>
    have h1 : DenseRange fun u : Sol M => U (𝓜.toV u) :=
      U.surjective.denseRange.comp 𝓜.dense_toV U.continuous
    refine h1.mono ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨u, by rw [pow_one, ← hU, 𝓜.j_toV]⟩
  | more m ih _ =>
    refine ih.mono ?_
    rintro x ⟨f, hf⟩
    obtain ⟨u, rfl⟩ := levelChart_op_surjective f
    refine ⟨u, ?_⟩
    rw [levelChart_J_J_op hF hU u, hf, add_comm, levelChart_pow_add]
    rfl

theorem levelChart_norm_zero (u : Sol M) : ‖𝓜.toH u‖ ^ 2 = l2In u.1 u.1 := by
  rw [← real_inner_self_eq_norm_sq, 𝓜.inner_toH]

theorem levelChart_norm_one (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) {u : Sol M}
    {x : 𝓜.H} (h : 𝓜.toH u = J x) : ‖x‖ ^ 2 = h1In u.1 u.1 := by
  have h1 : x = U (𝓜.toV u) := hF.J_injective (by rw [← h, ← hU, 𝓜.j_toV])
  rw [h1, LinearIsometryEquiv.norm_map, ← real_inner_self_eq_norm_sq, 𝓜.inner_toV]

end ClosedNS
