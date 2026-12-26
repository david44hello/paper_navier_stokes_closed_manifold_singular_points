-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelSource
public import ClosedNS.Regular.Weak

/-!
# The solution lies in the range of every power of the inverse operator

A solution of the integral equation in `V` is moved to `H`, where the abstract regularity theorem
applies.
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

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {𝓜 : EnergyModel M} {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V} {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V}
  {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {Z : 𝓜.V →L[ℝ] 𝓜.V}
  {T : ℝ} {v : ℝ → 𝓜.V}

theorem regular_levels (hQ : IsSource 𝓜 Q) (hc : SmoothEndo c) (hZ : IsZeroOrder 𝓜 c Z)
    (hv : ContinuousOn v (Ico 0 T)) {u₀ : Sol M} (h₀ : v 0 = 𝓜.toV u₀)
    (hw : ∀ φ : Sol M, ∀ t ∈ Ico 0 T, ⟪𝓜.j (v t), 𝓜.toH φ⟫_ℝ - ⟪𝓜.j (v 0), 𝓜.toH φ⟫_ℝ
      = ∫ s in (0 : ℝ)..t, (⟪Q (v s) (v s) + Z (v s), 𝓜.toV φ⟫_ℝ - ⟪v s, 𝓜.toV φ⟫_ℝ)) :
    ∃ (S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V) (J : 𝓜.H →L[ℝ] 𝓜.H) (F N D' : ℝ → 𝓜.H →L[ℝ] 𝓜.H)
      (U : 𝓜.V ≃ₗᵢ[ℝ] 𝓜.H), IsHeat 𝓜 S D ∧ IsRootFlow J F N D' ∧ (∀ v, 𝓜.j v = J (U v)) ∧
      ∀ m : ℕ, ∃ y : ℝ → 𝓜.H, ContDiffOn ℝ ∞ y (Ico 0 T) ∧
        ∀ t ∈ Ico 0 T, 𝓜.j (v t) = (J ^ m) (y t) := by
  obtain ⟨S, D, J, F, N, D', U, hS, hF, hU, hUS, hUD⟩ := exists_heat 𝓜
  refine ⟨S, D, J, F, N, D', U, hS, hF, hU, ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := regular_source_bound hS hQ
  obtain ⟨Z₀, -, -, hZ₀, -⟩ := regular_zero_bound hS hc hZ
  obtain ⟨B, B', Z', C₂, hC₂, hB, hBn, hB', hZ'⟩ := exists_level_maps hS hF hU hQ hc hZ hZ₀
  have hUZ : ∀ w, U (Z w) = J (Z₀ w) := by
    intro w
    refine ext_inner_right ℝ fun y => ?_
    obtain ⟨y, rfl⟩ := U.surjective y
    rw [U.inner_map_map, hZ₀, hU, hF.J_symm]
  set Ul : 𝓜.V →L[ℝ] 𝓜.H := (U.toContinuousLinearEquiv : 𝓜.V →L[ℝ] 𝓜.H) with hUl
  set Us : 𝓜.H →L[ℝ] 𝓜.V := (U.symm.toContinuousLinearEquiv : 𝓜.H →L[ℝ] 𝓜.V) with hUs
  have eUl : ∀ w, Ul w = U w := fun _ => rfl
  have eUs : ∀ w, Us w = U.symm w := fun _ => rfl
  set Q₁ : 𝓜.H →L[ℝ] 𝓜.H →L[ℝ] 𝓜.H :=
    (ContinuousLinearMap.compL ℝ 𝓜.H 𝓜.V 𝓜.H Ul) ∘L (Q.bilinearComp Us Us) with hQ₁
  have eQ : ∀ x y, Q₁ x y = U (Q (U.symm x) (U.symm y)) := fun _ _ => rfl
  have hmild := (regular_mild_iff hS hQ hc hZ hv).2 hw
  have h1 := level_regularity (b := T) (C := max C₁ C₂) hF Q₁ B B' (Z₀ ∘L Us) Z'
    (fun t ht x y => ?_) (fun x y => ?_) (fun x y => ?_) hB' (fun m hm x => hZ' m hm x)
    (x := fun t => U (v t)) (U.continuous.comp_continuousOn hv) (fun m => ?_) (fun t ht => ?_)
  · intro m
    rcases m with _ | m
    · obtain ⟨y, hy, hy'⟩ := h1 0
      refine ⟨fun t => J (y t), J.contDiff.comp_contDiffOn hy, fun t ht => ?_⟩
      have := hy' t ht
      rw [pow_zero] at this ⊢
      rw [hU, this]
      rfl
    · obtain ⟨y, hy, hy'⟩ := h1 m
      refine ⟨y, hy, fun t ht => ?_⟩
      have := hy' t ht
      rw [hU, this, pow_succ']
      rfl
  · rw [eQ, ← hUD t ht, U.norm_map]
    refine (hb₁ t ht _ _).trans ?_
    rw [U.symm.norm_map, U.symm.norm_map]
    gcongr
    exact le_max_left _ _
  · rw [eQ, hB]
  · refine (hBn x y).trans ?_
    gcongr
    exact le_max_right _ _
  · obtain ⟨y, hy⟩ := sol_mem_range hS hF hU u₀ (m + 1)
    refine ⟨y, hF.J_injective ?_⟩
    rw [h₀, ← hU, 𝓜.j_toV, hy, pow_succ']
    rfl
  · have hint := regular_integrand hS hQ hc hZ hv ht
    change U (v t) = _
    rw [hmild t ht, map_add, hUS t ht.1]
    congr 1
    have h2 := Ul.intervalIntegral_comp_comm hint
    rw [eUl] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [regular_ae_ne t] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    have hpos : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hst.2 hs)
    have h3 : N (t - s) ((Z₀ ∘L Us) (U (v s))) = D' (t - s) (J (Z₀ (v s))) := by
      rw [← hF.D_right _ hpos]
      change D' (t - s) (J (Z₀ (U.symm (U (v s))))) = _
      rw [U.symm_apply_apply]
    rw [eUl, hUD _ hpos, map_add, map_add, eQ, U.symm_apply_apply, hUZ, h3]

end ClosedNS
