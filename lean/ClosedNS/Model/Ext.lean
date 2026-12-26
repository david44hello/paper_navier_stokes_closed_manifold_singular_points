-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Model.Weak

/-!
# Completions, extensions by density and the polar decomposition

A vector space with a semidefinite inner product has a completion. Bounded linear and bilinear
maps on a dense subspace extend. A bounded injective map `j` of dense range between Hilbert spaces
is `J U` with an isometry `U` and the square root `J` of `j j*`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

open Flat

universe u

theorem model_completion_aux (A : Type u) [SeminormedAddCommGroup A] [InnerProductSpace ℝ A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (e : A →ₗ[ℝ] H), (∀ a b, ⟪e a, e b⟫_ℝ = ⟪a, b⟫_ℝ) ∧ DenseRange e :=
  ⟨UniformSpace.Completion A, inferInstance, inferInstance, inferInstance,
    (UniformSpace.Completion.toComplL : A →L[ℝ] UniformSpace.Completion A).toLinearMap,
    fun a b => UniformSpace.Completion.inner_coe a b, UniformSpace.Completion.denseRange_coe⟩

/-- The completion of a real vector space with a semidefinite inner product. -/
theorem model_completion {A : Type u} [AddCommGroup A] [Module ℝ A] (B : A → A → ℝ)
    (symm : ∀ a b, B a b = B b a) (add : ∀ a b c, B (a + b) c = B a c + B b c)
    (smul : ∀ (r : ℝ) a b, B (r • a) b = r * B a b) (nonneg : ∀ a, 0 ≤ B a a) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (e : A →ₗ[ℝ] H), (∀ a b, ⟪e a, e b⟫_ℝ = B a b) ∧ DenseRange e := by
  let core : PreInnerProductSpace.Core ℝ A :=
    { inner := B
      conj_inner_symm := fun x y => by simp [symm x y]
      re_inner_nonneg := fun x => by simpa using nonneg x
      add_left := add
      smul_left := fun x y r => by simp [smul] }
  let _ : PreInnerProductSpace.Core ℝ A := core
  let _ : SeminormedAddCommGroup A := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ A := InnerProductSpace.ofCore core
  exact model_completion_aux A

section Extension

variable {A V F : Type*} [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A bounded linear form on a dense subspace is represented by a vector. -/
theorem model_riesz [CompleteSpace V] {e : A →ₗ[ℝ] V} (he : DenseRange e) (f : A →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ a, |f a| ≤ C * ‖e a‖) :
    ∃ q : V, ‖q‖ ≤ C ∧ ∀ a, ⟪q, e a⟫_ℝ = f a := by
  refine ⟨(InnerProductSpace.toDual ℝ V).symm (f.extendOfNorm e), ?_, fun a => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le he hC hf
  · rw [InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq he ⟨C, hf⟩ a

/-- A bounded bilinear map on a dense subspace extends. -/
theorem model_bilin {e : A →ₗ[ℝ] V} (he : DenseRange e) (B : A →ₗ[ℝ] A →ₗ[ℝ] F)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ a b, ‖B a b‖ ≤ C * ‖e a‖ * ‖e b‖) :
    ∃ B' : V →L[ℝ] V →L[ℝ] F, ∀ a b, B' (e a) (e b) = B a b := by
  have h1 : ∀ a b, (B a).extendOfNorm e (e b) = B a b := fun a b =>
    LinearMap.extendOfNorm_eq he ⟨C * ‖e a‖, hB a⟩ b
  have hext : ∀ f g : V →L[ℝ] F, (∀ b, f (e b) = g (e b)) → f = g := fun f g h =>
    DFunLike.coe_injective (he.equalizer f.continuous g.continuous (funext h))
  let B₁ : A →ₗ[ℝ] V →L[ℝ] F :=
    { toFun := fun a => (B a).extendOfNorm e
      map_add' := fun a a' => hext _ _ fun b => by
        rw [h1, add_apply, h1, h1, map_add, LinearMap.add_apply]
      map_smul' := fun r a => hext _ _ fun b => by
        rw [h1, RingHom.id_apply, smul_apply, h1, map_smul, LinearMap.smul_apply] }
  have h2 : ∀ a, ‖B₁ a‖ ≤ C * ‖e a‖ := fun a =>
    LinearMap.opNorm_extendOfNorm_le he (by positivity) (hB a)
  refine ⟨B₁.extendOfNorm e, fun a b => ?_⟩
  rw [LinearMap.extendOfNorm_eq he ⟨C, h2⟩]
  exact h1 a b

end Extension

section Polar

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded map has a dense range if nothing is orthogonal to its range. -/
theorem model_dense (B : V →L[ℝ] H) (h : ∀ y, (∀ x, ⟪B x, y⟫_ℝ = 0) → y = 0) : DenseRange B := by
  have h1 : (LinearMap.range B.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    exact h y fun x => (Submodule.mem_orthogonal _ _).mp hy _ ⟨x, rfl⟩
  have h2 := Submodule.dense_iff_topologicalClosure_eq_top.mpr
    ((Submodule.topologicalClosure_eq_top_iff).mpr h1)
  exact h2

/-- The polar decomposition `j = J U`, with the flows of the two sides. -/
theorem model_polar {j : V →L[ℝ] H} (hn : ∀ v, ‖j v‖ ≤ ‖v‖) (hj : Function.Injective j)
    (hd : DenseRange j) : ∃ U : V ≃ₗᵢ[ℝ] H, (∀ v, j v = model_J (formFlow_R j) (U v)) ∧
      (∀ t, 0 ≤ t → ∀ v, U (model_S (model_P j) t v) = model_S (formFlow_R j) t (U v)) ∧
      ∀ t v, U (model_D (model_P j) t v) = model_D (formFlow_R j) t (U v) := by
  have hP := model_P_isRes hn
  have hK := model_K_isRes hn
  have hPk := model_P_ker hj
  have hKk := model_K_ker hd
  set J := model_J (formFlow_R j) with hJ
  have hJi : Function.Injective J := model_J_injective hK hKk
  have hda : DenseRange (formFlow_adj j) := model_dense _ fun v hv => by
    have h1 : j v = 0 := by
      have := hv (j v)
      rw [formFlow_adj_left, real_inner_self_eq_norm_sq] at this
      simpa using this
    exact hj (h1.trans (map_zero j).symm)
  have hdJ : DenseRange J := model_dense _ fun h hh => by
    have h1 : J h = 0 := by
      have := hh (J h)
      rw [model_J_symm hK, real_inner_self_eq_norm_sq] at this
      simpa using this
    exact hJi (h1.trans (map_zero J).symm)
  have hnorm : ∀ h, ‖J.toLinearMap h‖ = ‖(formFlow_adj j).toLinearMap h‖ := fun h => by
    change ‖J h‖ = ‖formFlow_adj j h‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, model_J_symm hK, model_J_J hK, formFlow_adj_left]
    rfl
  let W : V →ₗᵢ[ℝ] H :=
    J.toLinearMap.extendOfIsometry (e := (formFlow_adj j).toLinearMap) hda hnorm
  have hW : ∀ h, W (formFlow_adj j h) = J h := fun h =>
    LinearMap.extendOfIsometry_eq (f := J.toLinearMap) (e := (formFlow_adj j).toLinearMap)
      hda hnorm h
  have hWs : Function.Surjective W := by
    have h1 : IsClosed (range W) := W.isometry.isClosedEmbedding.isClosed_range
    have h2 : range J ⊆ range W := by
      rintro _ ⟨h, rfl⟩
      exact ⟨_, hW h⟩
    intro y
    have h3 : y ∈ closure (range J) := hdJ y
    exact h1.closure_subset_iff.mpr h2 h3
  have hjW : ∀ v, j v = J (W v) := by
    intro v
    refine congrFun (hda.equalizer j.continuous (J.continuous.comp W.continuous)
      (funext fun h => ?_)) v
    change j (formFlow_adj j h) = J (W (formFlow_adj j h))
    rw [hW, model_J_J hK]
    rfl
  let U : V ≃ₗᵢ[ℝ] H := LinearIsometryEquiv.ofSurjective W hWs
  have hU : ∀ v, U v = W v := fun v => rfl
  let U' : V →L[ℝ] H := W.toContinuousLinearMap
  have hUP : U' ∘L model_P j = formFlow_R j ∘L U' := by
    ext v
    refine hJi ?_
    have h1 : J (J (W v)) = formFlow_R j (W v) := model_J_J hK (W v)
    have h2 : J (J (J (W v))) = formFlow_R j (J (W v)) := model_J_J hK (J (W v))
    change J (W (model_P j v)) = J (formFlow_R j (W v))
    rw [← hjW, ← h1, h2, ← hjW]
    rfl
  exact ⟨U, hjW, fun t ht v => model_S_comm hP hK hPk hKk U' hUP ht v,
    fun t v => model_D_comm hP hK U' hUP t v⟩

end Polar

end ClosedNS
