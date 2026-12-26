-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Energy
public import ClosedNS.Sobolev
public import ClosedNS.Model.Geo

/-!
# Norms of smooth fields

The function `nablaSq u` is continuous for a smooth field, and it satisfies the inequality of
the triangle up to a factor. The norm of the energy space controls the gradient, the field and
the norm of `L⁶`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

theorem rates_enorm_sq {F : Type*} [SeminormedAddCommGroup F] (v : F) (n : ℕ) :
    ‖v‖ₑ ^ n = ENNReal.ofReal (‖v‖ ^ n) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem rates_enorm_add_sq {F : Type*} [SeminormedAddCommGroup F] (v w : F) :
    ‖v + w‖ₑ ^ 2 ≤ 2 * ‖v‖ₑ ^ 2 + 2 * ‖w‖ₑ ^ 2 := by
  have h1 : ‖v + w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2
    nlinarith [sq_nonneg (‖v‖ - ‖w‖)]
  simp only [rates_enorm_sq]
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

theorem rates_enorm_add_six {F : Type*} [SeminormedAddCommGroup F] (v w : F) :
    ‖v + w‖ₑ ^ 6 ≤ 32 * ‖v‖ₑ ^ 6 + 32 * ‖w‖ₑ ^ 6 := by
  have h1 : ‖v + w‖ ^ 6 ≤ 32 * ‖v‖ ^ 6 + 32 * ‖w‖ ^ 6 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 6
    have h3 := add_pow_le (norm_nonneg v) (norm_nonneg w) 6
    norm_num at h3
    linarith
  simp only [rates_enorm_sq]
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

section Local

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

theorem rates_nablaSq_inner (u : VF M) (x : M) : nablaSq u x
    = ENNReal.ofReal (∑ i, ⟪nabla u x (frame x i), nabla u x (frame x i)⟫_ℝ) := by
  rw [chartCalc_nablaSq_eq]
  simp only [real_inner_self_eq_norm_sq]

/-- The square of the norm of the covariant derivative is continuous. -/
theorem rates_nablaSq_continuous [T2Space M] {u : VF M} (hu : IsSmooth u) :
    Continuous (nablaSq u) := by
  have h0 : nablaSq u = fun x =>
      ENNReal.ofReal (∑ i, ⟪nabla u x (frame x i), nabla u x (frame x i)⟫_ℝ) :=
    funext (rates_nablaSq_inner u)
  rw [h0]
  refine ENNReal.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun x₀ => ?_)
  obtain ⟨e, he, hb⟩ := smooth_exists_global_frame x₀
  have h1 : smooth_FunAt (fun y => ∑ i, ⟪nabla u y (e i y), nabla u y (e i y)⟫_ℝ) x₀ :=
    contMDiffAt_finsetSum fun i _ => smooth_at_inner (smooth_nabla_at (hu x₀) (he i x₀))
      (smooth_nabla_at (hu x₀) (he i x₀))
  refine h1.continuousAt.congr ?_
  filter_upwards [hb] with y hy
  obtain ⟨b, hb⟩ := hy
  have h2 := smooth_sum_basis (frame y) b (fun v w => ⟪nabla u y v, nabla u y w⟫_ℝ)
    (fun w => ⟨(innerₛₗ ℝ (nabla u y w)).comp (nabla u y).toLinearMap, fun v => by
      simp [real_inner_comm]⟩)
    (fun v => ⟨(innerₛₗ ℝ (nabla u y v)).comp (nabla u y).toLinearMap, fun _ => rfl⟩)
  simp only [hb] at h2
  exact h2.symm

theorem rates_nablaSq_add {u v : VF M} (hu : IsSmooth u) (hv : IsSmooth v) (x : M) :
    nablaSq (u + v) x ≤ 2 * nablaSq u x + 2 * nablaSq v x := by
  simp only [nablaSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : nabla (u + v) x (frame x i) = nabla u x (frame x i) + nabla v x (frame x i) := by
    rw [model_nabla_add hu hv]
    rfl
  rw [h1]
  exact rates_enorm_add_sq _ _

/-- Where a smooth field vanishes on an open set, its covariant derivative vanishes. -/
theorem rates_nablaSq_zero {u : VF M} (hu : IsSmooth u) {x : M} (h : ∀ᶠ y in 𝓝 x, u y = 0) :
    nablaSq u x = 0 := by
  have h1 : nabla u x = 0 := (smooth_nabla_congr (v := (0 : VF M)) (hu x) h).trans
    (volume_nabla_zero x)
  simp [nablaSq, h1]

theorem rates_enorm_continuous {u : VF M} (hu : IsSmooth u) : Continuous fun x => ‖u x‖ₑ := by
  have h1 : (fun x => ‖u x‖ₑ) = fun x => ENNReal.ofReal ‖u x‖ := funext fun x => (ofReal_norm _).symm
  rw [h1]
  exact ENNReal.continuous_ofReal.comp (model_norm_cont hu)

end Local

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M]

variable [CompactSpace M] [T2Space M]

variable (𝓜 : EnergyModel M)

theorem rates_full_norm (u : Sol M) : fullEnergy u.1 = ‖𝓜.toV u‖ ^ 2 := by
  rw [model_full u.2.1 u.2.2, ← 𝓜.inner_toV, real_inner_self_eq_norm_sq]

theorem rates_l2Sq_eq {u : VF M} (hu : IsSmooth u) : l2Sq u = ENNReal.ofReal (l2In u u) := by
  have h1 : Integrable (fun x => ⟪u x, u x⟫_ℝ) (vol M) := model_int (model_inner_cont hu hu)
  rw [l2In, ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => real_inner_self_nonneg)]
  simp only [l2Sq, rates_enorm_sq, real_inner_self_eq_norm_sq]

/-- The norm of the energy space controls the gradient, the field and the norm of `L⁶`. -/
theorem rates_energy_control : ∃ C : ℝ, 0 < C ∧ ∀ u : Sol M,
    gradSq u.1 + l2Sq u.1 ≤ ENNReal.ofReal (C * ‖𝓜.toV u‖ ^ 2) ∧
    ∫⁻ x, ‖u.1 x‖ₑ ^ 6 ∂(vol M) ≤ ENNReal.ofReal (C * ‖𝓜.toV u‖ ^ 6) := by
  obtain ⟨C₁, hC₁, h₁⟩ := gaffney (M := M)
  obtain ⟨C₂, hC₂, h₂⟩ := sobolev_six (M := M)
  refine ⟨C₁ + 1 + C₂ ^ 6, by positivity, fun u => ⟨?_, ?_⟩⟩
  · have h3 := h₁ u.1 u.2.1
    rw [rates_full_norm 𝓜] at h3
    have h4 : l2Sq u.1 ≤ ENNReal.ofReal (‖𝓜.toV u‖ ^ 2) := by
      rw [rates_l2Sq_eq u.2.1, ← real_inner_self_eq_norm_sq, 𝓜.inner_toV]
      exact ENNReal.ofReal_le_ofReal (model_l2_le_h1 u.1)
    refine (add_le_add h3 h4).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg ‖𝓜.toV u‖, pow_pos hC₂ 6]
  · have h3 := h₂ u.1 u.2.1
    rw [rates_full_norm 𝓜, Real.sqrt_sq (norm_nonneg _), lqNorm] at h3
    have h4 := ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 6)
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one] at h4
    have h5 : ∀ t : ℝ≥0∞, t ^ (6 : ℝ) = t ^ 6 := fun t => by
      rw [← ENNReal.rpow_natCast]
      norm_num
    simp only [h5] at h4
    refine h4.trans ?_
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith

omit [CompactSpace M] [T2Space M] in
/-- The map of the smooth solenoidal fields to the energy space. -/
theorem rates_ofField {u : VF M} (hu : u ∈ Sol M) : 𝓜.ofField u = 𝓜.toV ⟨u, hu⟩ := by
  classical
  exact dite_eq_left hu

omit [CompactSpace M] [T2Space M] in
theorem rates_ofField_sum {ι : Type*} (t : Finset ι) {u : ι → VF M} (hu : ∀ i, u i ∈ Sol M) :
    𝓜.ofField (∑ i ∈ t, u i) = ∑ i ∈ t, 𝓜.ofField (u i) := by
  have h1 : (∑ i ∈ t, (⟨u i, hu i⟩ : Sol M)).1 = ∑ i ∈ t, u i :=
    AddSubmonoidClass.coe_finsetSum _ _
  have h2 : (⟨∑ i ∈ t, u i, Submodule.sum_mem _ fun i _ => hu i⟩ : Sol M)
      = ∑ i ∈ t, ⟨u i, hu i⟩ := Subtype.ext h1.symm
  rw [rates_ofField 𝓜 (Submodule.sum_mem _ fun i _ => hu i), h2, map_sum]
  exact Finset.sum_congr rfl fun i _ => (rates_ofField 𝓜 (hu i)).symm

end ClosedNS
