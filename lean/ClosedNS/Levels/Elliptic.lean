-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Equations with the square of a positive operator

Let `J` be a bounded symmetric injective operator on a Hilbert space. This file solves
`y + μ J² y = f + S y` for large `μ` when `S` is bounded by `|J y|^(1/2) |y|^(1/2)`, and it shows
that the image of a ball under `J²` is closed.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace NNReal

noncomputable section

namespace ClosedNS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : H →L[ℝ] H}

/-- The interpolation inequality between `1`, `J` and `J²`. -/
theorem levels_interp (hJ : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ) (k : H) :
    ‖J k‖ ^ 2 ≤ ‖J (J k)‖ * ‖k‖ := by
  rw [← real_inner_self_eq_norm_sq, ← hJ (J k) k]
  exact real_inner_le_norm _ _

/-- A perturbation of half order does not change the size of a solution much. -/
theorem levels_absorb {c : ℝ} {S : H →L[ℝ] H}
    (hS : ∀ y, ‖S y‖ ≤ c * (‖J y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ))) {y e : H}
    (hy : y = e + S y) : ‖y‖ ≤ 2 * ‖e‖ + c ^ 2 * ‖J y‖ := by
  have h1 : ‖y‖ ≤ ‖e‖ + ‖S y‖ := by
    nth_rewrite 1 [hy]
    exact norm_add_le _ _
  have h2 := hS y
  have ha : (‖J y‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖J y‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hb : (‖y‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖y‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  nlinarith [sq_nonneg (c * ‖J y‖ ^ (1 / 2 : ℝ) - ‖y‖ ^ (1 / 2 : ℝ))]

variable [CompleteSpace H]

/-- The resolvent of `J²`, with the bound for `J R`. -/
theorem levels_resolvent (hJ : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ R : H →L[ℝ] H, ∀ f, R f + μ • J (J (R f)) = f ∧ ‖R f‖ ≤ ‖f‖ ∧
      μ * ‖J (R f)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  set S : H →L[ℝ] H := 1 + μ • (J ∘L J) with hS
  have hSa : ∀ y, S y = y + μ • J (J y) := fun y => rfl
  have hin : ∀ y, ⟪S y, y⟫_ℝ = ‖y‖ ^ 2 + μ * ‖J y‖ ^ 2 := by
    intro y
    rw [hSa, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left, hJ (J y) y,
      real_inner_self_eq_norm_sq]
  have hu : IsUnit S := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map S (c := 1) one_pos fun y => ?_
    rw [hin, Real.norm_of_nonneg (by positivity)]
    simp only [NNReal.coe_one, mul_one]
    nlinarith [sq_nonneg ‖J y‖]
  obtain ⟨u, hu⟩ := hu
  refine ⟨(↑u⁻¹ : H →L[ℝ] H), fun f => ?_⟩
  set y := (↑u⁻¹ : H →L[ℝ] H) f with hy
  have h1 : S y = f := by
    have h2 : ((u : H →L[ℝ] H) * (↑u⁻¹ : H →L[ℝ] H)) f = f := by
      rw [Units.mul_inv]
      rfl
    rw [← hu]
    exact h2
  have h2 : ‖y‖ ^ 2 + μ * ‖J y‖ ^ 2 ≤ ‖f‖ * ‖y‖ := by
    rw [← hin, h1]
    exact real_inner_le_norm _ _
  have h3 : 0 ≤ μ * ‖J y‖ ^ 2 := by positivity
  have h4 : ‖y‖ ≤ ‖f‖ := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg f, norm_nonneg y]
  refine ⟨by rw [← hSa, h1], h4, ?_⟩
  nlinarith [norm_nonneg f, norm_nonneg y, sq_nonneg ‖y‖]

/-- For large `μ` the equation `y + μ J² y = f + S y` has a solution. -/
theorem levels_perturbed (hJ : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ) {c : ℝ} {S : H →L[ℝ] H}
    (hS : ∀ y, ‖S y‖ ≤ c * (‖J y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ))) :
    ∃ μ₀ : ℝ, ∀ μ, μ₀ ≤ μ → ∀ f, ∃ y, y + μ • J (J y) = f + S y := by
  refine ⟨(4 * c ^ 2 + 1) ^ 2, fun μ hμ f => ?_⟩
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  obtain ⟨R, hR⟩ := levels_resolvent hJ hμ0
  have hν : 4 * c ^ 2 + 1 ≤ √μ := Real.le_sqrt_of_sq_le hμ
  have hν2 : √μ ^ 2 = μ := Real.sq_sqrt hμ0.le
  have hSR : ‖S ∘L R‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun k => ?_
    obtain ⟨-, h1, h2⟩ := hR k
    have h3 := hS (R k)
    set a := ‖J (R k)‖
    set b := ‖R k‖
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _
    have ha : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]
      norm_num
    have hb : (b ^ (1 / 2 : ℝ)) ^ 2 = b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb0]
      norm_num
    have h4 : √μ * a ≤ ‖k‖ := by
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [mul_pow, hν2]
      exact h2
    have h5 : 4 * c ^ 2 * a ≤ ‖k‖ := by nlinarith
    have h6 : ‖S (R k)‖ ^ 2 ≤ (1 / 2 * ‖k‖) ^ 2 := by
      calc ‖S (R k)‖ ^ 2 ≤ (c * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = c ^ 2 * a * b := by rw [mul_pow, mul_pow, ha, hb]; ring
        _ ≤ c ^ 2 * a * ‖k‖ := by gcongr
        _ ≤ (1 / 2 * ‖k‖) ^ 2 := by nlinarith [norm_nonneg k]
    exact (abs_le_of_sq_le_sq' h6 (by positivity)).2
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one (hSR.trans_lt (by norm_num))
  set k := (↑u⁻¹ : H →L[ℝ] H) f with hk
  have h1 : k - S (R k) = f := by
    have h2 : ((u : H →L[ℝ] H) * (↑u⁻¹ : H →L[ℝ] H)) f = f := by
      rw [Units.mul_inv]
      rfl
    rw [hu] at h2
    exact h2
  exact ⟨R k, by rw [(hR k).1, ← h1, sub_add_cancel]⟩

/-- The image of a ball under `J²` is closed. -/
theorem levels_closed (hJ : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ) (hinj : Function.Injective J)
    {M : ℝ} (hM : 0 ≤ M) {ι : Type*} {F : Filter ι} [F.NeBot] {G : ι → H} {p : H}
    (hG : ∀ᶠ i in F, ‖G i‖ ≤ M) (hlim : Tendsto (fun i => J (J (G i))) F (𝓝 p)) :
    ∃ g, J (J g) = p ∧ ‖g‖ ≤ M := by
  set e : H →ₗ[ℝ] H := (J ∘L J).toLinearMap with he
  have hea : ∀ z, e z = J (J z) := fun z => rfl
  have hdense : DenseRange e := by
    have h1 : (LinearMap.range e).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro z hz
      have h2 : ⟪J (J (J (J z))), z⟫_ℝ = 0 := hz _ ⟨J (J z), rfl⟩
      rw [hJ, hJ, real_inner_self_eq_norm_sq] at h2
      have h3 : J (J z) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
      exact hinj (by rw [hinj (h3.trans (map_zero J).symm), map_zero])
    have h2 := Submodule.dense_iff_topologicalClosure_eq_top.2 h1
    rwa [LinearMap.coe_range] at h2
  set f : H →ₗ[ℝ] ℝ := (innerSL ℝ p).toLinearMap with hf
  have hfa : ∀ z, f z = ⟪p, z⟫_ℝ := fun z => rfl
  have hbound : ∀ z, ‖f z‖ ≤ M * ‖e z‖ := by
    intro z
    have h1 : Tendsto (fun i => ‖⟪J (J (G i)), z⟫_ℝ‖) F (𝓝 ‖⟪p, z⟫_ℝ‖) :=
      (hlim.inner tendsto_const_nhds).norm
    refine le_of_tendsto h1 ?_
    filter_upwards [hG] with i hi
    rw [hJ, hJ, hea]
    exact (norm_inner_le_norm _ _).trans (by gcongr)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (f.extendOfNorm e), ?_, ?_⟩
  · refine ext_inner_right ℝ fun z => ?_
    rw [hJ, hJ, InnerProductSpace.toDual_symm_apply, ← hea,
      LinearMap.extendOfNorm_eq hdense ⟨M, hbound⟩ z, hfa]
  · rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hdense hM hbound

end ClosedNS
