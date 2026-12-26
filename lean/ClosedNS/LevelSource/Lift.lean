-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelChart
public import ClosedNS.LevelSource.Strong

/-!
# The projection of a smooth field and the powers of the inverse operator

The projection of a smooth field `F` on the solenoidal fields is an element of `H`. It is in the
range of every power of `J`, and its preimage is bounded by the integrals of `L^k F`, where
`L = d* d + 1` acts on all smooth fields.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-! ### The two quadratic forms on smooth fields -/

/-- A symmetric bilinear form on smooth fields that is not negative. -/
structure levelSource_Form (q : VF M → VF M → ℝ) : Prop where
  comm : ∀ F K, q F K = q K F
  add : ∀ F K K', IsSmooth F → IsSmooth K → IsSmooth K' →
    q F (fun x => K x + K' x) = q F K + q F K'
  smul : ∀ (r : ℝ) (F K), IsSmooth F → IsSmooth K → q F (fun x => r • K x) = r * q F K
  nonneg : ∀ F, 0 ≤ q F F

theorem levelSource_smooth_add {F K : VF M} (hF : IsSmooth F) (hK : IsSmooth K) :
    IsSmooth fun x => F x + K x := fun x => smooth_at_add (hF x) (hK x)

theorem levelSource_smooth_smul (r : ℝ) {F : VF M} (hF : IsSmooth F) :
    IsSmooth fun x => r • F x := fun x => smooth_at_smul contMDiffAt_const (hF x)

/-- The inequality of Cauchy and Schwarz. -/
theorem levelSource_Form.abs_le {q : VF M → VF M → ℝ} (hq : levelSource_Form q) {F K : VF M}
    (hF : IsSmooth F) (hK : IsSmooth K) : |q F K| ≤ √(q F F) * √(q K K) := by
  have h1 : ∀ t : ℝ, 0 ≤ q K K * (t * t) + 2 * q F K * t + q F F := by
    intro t
    have htK := levelSource_smooth_smul t hK
    have h2 := hq.nonneg fun x => F x + t • K x
    rw [hq.add _ F _ (levelSource_smooth_add hF htK) hF htK,
      hq.smul t _ K (levelSource_smooth_add hF htK) hK, hq.comm _ F, hq.comm _ K,
      hq.add F F _ hF hF htK, hq.add K F _ hK hF htK, hq.smul t F K hF hK, hq.smul t K K hK hK,
      hq.comm K F] at h2
    linarith
  have h3 := discrim_le_zero h1
  rw [discrim] at h3
  rw [← Real.sqrt_mul (hq.nonneg F)]
  exact Real.abs_le_sqrt (by nlinarith)

theorem levelSource_l2_form : levelSource_Form (M := M) l2In where
  comm F K := integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
  add F K K' hF hK hK' := by
    simp only [l2In, inner_add_right]
    exact integral_add (volume_integrable (levelSource_inner_continuous hF hK))
      (volume_integrable (levelSource_inner_continuous hF hK'))
  smul r F K hF hK := by
    simp only [l2In, real_inner_smul_right]
    exact integral_const_mul _ _
  nonneg F := integral_nonneg fun x => real_inner_self_nonneg

theorem levelSource_twoInner_comm {x : M} (B C : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) :
    twoInner B C = twoInner C B := by
  simp only [twoInner, real_inner_comm]

theorem levelSource_twoInner_nonneg {x : M} (B : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) :
    0 ≤ twoInner B B :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)

theorem levelSource_rot_add {F K : VF M} (hF : IsSmooth F) (hK : IsSmooth K) (x : M) :
    rot (fun y => F y + K y) x = rot F x + rot K x := by
  rw [rot, rot, rot, smooth_nabla_add (hF x) (hK x), map_add]
  abel

theorem levelSource_rot_smul (r : ℝ) {F : VF M} (hF : IsSmooth F) (x : M) :
    rot (fun y => r • F y) x = r • rot F x := by
  have h : nabla (fun y => r • F y) x = r • nabla F x :=
    (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.smul_const r
      (smooth_at_mdiff (hF x))
  rw [rot, rot, h, map_smulₛₗ, smul_sub]
  rfl

theorem levelSource_h1_form : levelSource_Form (M := M) h1In where
  comm F K := by
    simp only [h1In, levelSource_twoInner_comm (rot F _), levelSource_l2_form.comm F K]
  add F K K' hF hK hK' := by
    have h1 : ∀ x, twoInner (rot F x) (rot (fun y => K y + K' y) x)
        = twoInner (rot F x) (rot K x) + twoInner (rot F x) (rot K' x) := by
      intro x
      rw [levelSource_rot_add hK hK']
      simp only [twoInner, _root_.add_apply, inner_add_right, Finset.sum_add_distrib]
      ring
    simp only [h1In, h1, levelSource_l2_form.add F K K' hF hK hK']
    rw [integral_add (volume_integrable (levelSource_twoInner_continuous hF hK))
      (volume_integrable (levelSource_twoInner_continuous hF hK'))]
    ring
  smul r F K hF hK := by
    have h1 : ∀ x, twoInner (rot F x) (rot (fun y => r • K y) x)
        = r * twoInner (rot F x) (rot K x) := by
      intro x
      rw [levelSource_rot_smul r hK]
      simp only [twoInner, _root_.smul_apply, real_inner_smul_right, ← Finset.mul_sum]
      ring
    simp only [h1In, h1, levelSource_l2_form.smul r F K hF hK]
    rw [integral_const_mul]
    ring
  nonneg F := add_nonneg (integral_nonneg fun x => levelSource_twoInner_nonneg _)
    (levelSource_l2_form.nonneg F)

/-! ### The operator on all smooth fields -/

/-- The operator `d* d + 1`. -/
def levelSource_op (F : VF M) : VF M := fun x => codiff (rot F) x + F x

theorem levelSource_op_smooth {F : VF M} (hF : IsSmooth F) : IsSmooth (levelSource_op F) :=
  levelSource_smooth_add (codiff_smooth (rot_smooth hF)) hF

theorem levelSource_op_iter {F : VF M} (hF : IsSmooth F) (k : ℕ) :
    IsSmooth (levelSource_op^[k] F) := by
  induction k with
  | zero => exact hF
  | succ k ih => rw [Function.iterate_succ_apply']; exact levelSource_op_smooth ih

theorem levelSource_op_inner {F K : VF M} (hF : IsSmooth F) (hK : IsSmooth K) :
    l2In (levelSource_op F) K = h1In F K := by
  simp only [l2In, h1In, levelSource_op, inner_add_left]
  rw [integral_add (volume_integrable
      (levelSource_inner_continuous (codiff_smooth (rot_smooth hF)) hK))
      (volume_integrable (levelSource_inner_continuous hF hK)),
    integral_codiff (rot_smooth hF) (levelSource_rot_skew F) hK]

theorem levelSource_op_symm {F K : VF M} (hF : IsSmooth F) (hK : IsSmooth K) :
    l2In (levelSource_op F) K = l2In F (levelSource_op K) := by
  rw [levelSource_op_inner hF hK, levelSource_h1_form.comm, ← levelSource_op_inner hK hF,
    levelSource_l2_form.comm]

/-! ### Representation of functionals -/

/-- A functional on a dense set that is bounded in the norm of `H` is given by an element of
`H`. -/
theorem levelSource_riesz {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {e : S →ₗ[ℝ] H} (he : DenseRange e) (f : S →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ s, |f s| ≤ C * ‖e s‖) :
    ∃ z : H, ‖z‖ ≤ C ∧ ∀ s, ⟪z, e s⟫_ℝ = f s := by
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (f.extendOfNorm e), ?_, fun s => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le he hC hf
  · rw [InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq he ⟨C, hf⟩ s

variable {𝓜 : EnergyModel M}

/-- The element `z` of `H` is the projection of the field `F`. -/
def levelSource_Rep (𝓜 : EnergyModel M) (F : VF M) (z : 𝓜.H) : Prop :=
  ∀ φ : Sol M, ⟪z, 𝓜.toH φ⟫_ℝ = l2In F φ.1

theorem levelSource_Rep.unique {F : VF M} {z z' : 𝓜.H} (h : levelSource_Rep 𝓜 F z)
    (h' : levelSource_Rep 𝓜 F z') : z = z' := by
  refine 𝓜.dense_toH.eq_of_inner_left ℝ ?_
  intro φ
  exact (h φ).trans (h' φ).symm

theorem levelSource_Rep.sol (u : Sol M) : levelSource_Rep 𝓜 u.1 (𝓜.toH u) := fun φ =>
  𝓜.inner_toH u φ

/-- A form gives a functional on the solenoidal fields. -/
def levelSource_Form.functional {q : VF M → VF M → ℝ} (hq : levelSource_Form q) {F : VF M}
    (hF : IsSmooth F) : Sol M →ₗ[ℝ] ℝ where
  toFun φ := q F φ.1
  map_add' φ ψ := hq.add F φ.1 ψ.1 hF φ.2.1 ψ.2.1
  map_smul' r φ := hq.smul r F φ.1 hF φ.2.1

theorem levelSource_exists_rep (𝓜 : EnergyModel M) {F : VF M} (hF : IsSmooth F) :
    ∃ z : 𝓜.H, levelSource_Rep 𝓜 F z ∧ ‖z‖ ≤ √(l2In F F) := by
  obtain ⟨z, h1, h2⟩ := levelSource_riesz 𝓜.dense_toH (levelSource_l2_form.functional hF)
    (Real.sqrt_nonneg (l2In F F)) fun φ => by
      have h := levelSource_l2_form.abs_le hF φ.2.1
      rwa [← 𝓜.inner_toH φ φ, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] at h
  exact ⟨z, h2, h1⟩

variable {J : 𝓜.H →L[ℝ] 𝓜.H} {T N D' : ℝ → 𝓜.H →L[ℝ] 𝓜.H} {U : 𝓜.V ≃ₗᵢ[ℝ] 𝓜.H}

theorem levelSource_op_sol (u : Sol M) : ∃ w : Sol M, w.1 = levelSource_op u.1 := by
  refine ⟨⟨levelSource_op u.1, levelSource_op_smooth u.2.1, fun x => ?_⟩, rfl⟩
  have h1 := volume_divg_add (volume_diffAt_of_smooth (codiff_smooth (rot_smooth u.2.1)) x)
    (volume_diffAt_of_smooth u.2.1 x)
  rw [divg_codiff (rot_smooth u.2.1) (levelSource_rot_skew u.1), u.2.2, add_zero] at h1
  exact h1

/-- The operator `J` sends `L u` to the image of `u` in `V`. -/
theorem levelSource_J_op (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) {u w : Sol M}
    (h : w.1 = levelSource_op u.1) : U (𝓜.toV u) = J (𝓜.toH w) := by
  have hd : DenseRange fun φ : Sol M => U (𝓜.toV φ) :=
    U.surjective.denseRange.comp 𝓜.dense_toV U.continuous
  refine hd.eq_of_inner_left ℝ ?_
  intro φ
  rw [U.inner_map_map, 𝓜.inner_toV, hF.J_symm, ← hU, 𝓜.j_toV, 𝓜.inner_toH, h,
    levelSource_op_inner u.2.1 φ.2.1]

theorem levelSource_J_J_op (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) {u w : Sol M}
    (h : w.1 = levelSource_op u.1) : 𝓜.toH u = J (J (𝓜.toH w)) := by
  rw [← levelSource_J_op hF hU h, ← hU, 𝓜.j_toV]

/-- One step of the lift: two powers of `J` for one power of the operator. -/
theorem levelSource_step (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) {F : VF M}
    (hFs : IsSmooth F) {z : 𝓜.H} (hz : levelSource_Rep 𝓜 (levelSource_op F) z) :
    levelSource_Rep 𝓜 F (J (J z)) := by
  intro φ
  obtain ⟨ψ, hψ⟩ := resolvent_strong φ
  have h1 : φ.1 = levelSource_op ψ.1 := funext fun x => (hψ x).symm
  rw [hF.J_symm, hF.J_symm, ← levelSource_J_J_op hF hU h1, hz ψ, levelSource_op_symm hFs ψ.2.1, h1]

theorem levelSource_steps (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) (k : ℕ) :
    ∀ {F : VF M}, IsSmooth F → ∀ {z : 𝓜.H}, levelSource_Rep 𝓜 (levelSource_op^[k] F) z →
      levelSource_Rep 𝓜 F ((J ^ (2 * k)) z) := by
  induction k with
  | zero => intro F _ z hz; simpa using hz
  | succ k ih =>
    intro F hFs z hz
    rw [Function.iterate_succ_apply] at hz
    have h1 := levelSource_step hF hU hFs (ih (levelSource_op_smooth hFs) hz)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ', pow_succ']
    exact h1

/-- The half step of the lift. -/
theorem levelSource_half (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) {F : VF M}
    (hFs : IsSmooth F) : ∃ z : 𝓜.H, levelSource_Rep 𝓜 F (J z) ∧ ‖z‖ ≤ √(h1In F F) := by
  obtain ⟨v, h1, h2⟩ := levelSource_riesz 𝓜.dense_toV (levelSource_h1_form.functional hFs)
    (Real.sqrt_nonneg (h1In F F)) fun φ => by
      have h := levelSource_h1_form.abs_le hFs φ.2.1
      rwa [← 𝓜.inner_toV φ φ, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] at h
  refine ⟨U v, fun φ => ?_, by rwa [U.norm_map]⟩
  obtain ⟨ψ, hψ⟩ := resolvent_strong φ
  have h3 : φ.1 = levelSource_op ψ.1 := funext fun x => (hψ x).symm
  have h4 : ⟪v, 𝓜.toV ψ⟫_ℝ = h1In F ψ.1 := h2 ψ
  rw [hF.J_symm, ← levelSource_J_op hF hU h3, U.inner_map_map, h4, h3,
    ← levelSource_op_inner hFs ψ.2.1, levelSource_op_symm hFs ψ.2.1]

/-- The projection of a smooth field is in the range of every power of `J`. -/
theorem levelSource_lift (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) (k : ℕ)
    {F : VF M} (hFs : IsSmooth F) :
    (∃ z : 𝓜.H, levelSource_Rep 𝓜 F ((J ^ (2 * k)) z) ∧
      ‖z‖ ≤ √(l2In (levelSource_op^[k] F) (levelSource_op^[k] F))) ∧
    ∃ z : 𝓜.H, levelSource_Rep 𝓜 F ((J ^ (2 * k + 1)) z) ∧
      ‖z‖ ≤ √(h1In (levelSource_op^[k] F) (levelSource_op^[k] F)) := by
  constructor
  · obtain ⟨z, h1, h2⟩ := levelSource_exists_rep 𝓜 (levelSource_op_iter hFs k)
    exact ⟨z, levelSource_steps hF hU k hFs h1, h2⟩
  · obtain ⟨z, h1, h2⟩ := levelSource_half hF hU (levelSource_op_iter hFs k)
    refine ⟨z, ?_, h2⟩
    rw [pow_succ]
    exact levelSource_steps hF hU k hFs h1

end ClosedNS
