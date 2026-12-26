-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defs

/-!
# Integrals that depend on a parameter in a convex set

An integral over a compact set of a function that is smooth up to the boundary of a convex set of
parameters is smooth in the parameter, up to the boundary.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace ClosedNS

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

section Deriv

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set X} {V K : Set Z}
  {G : X × Z → F}

/-- The derivative in the parameter. -/
def pressure_dx (S : Set X) (V : Set Z) (G : X × Z → F) (w : X × Z) : X →L[ℝ] F :=
  (fderivWithin ℝ G (S ×ˢ V) w).comp (ContinuousLinearMap.inl ℝ X Z)

theorem pressure_dx_smooth (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hG : ContDiffOn ℝ ∞ G (S ×ˢ V)) : ContDiffOn ℝ ∞ (pressure_dx S V G) (S ×ˢ V) :=
  (hG.fderivWithin (hS.prod hV) (m := ∞) (by simp)).clm_comp contDiffOn_const

theorem pressure_dx_hasFDeriv (hG : ContDiffOn ℝ ∞ G (S ×ˢ V)) {x : X} (hx : x ∈ S) {z : Z}
    (hz : z ∈ V) : HasFDerivWithinAt (fun x => G (x, z)) (pressure_dx S V G (x, z)) S x := by
  have h1 : HasFDerivWithinAt G (fderivWithin ℝ G (S ×ˢ V) (x, z)) (S ×ˢ V) (x, z) :=
    (hG.differentiableOn (by simp) (x, z) ⟨hx, hz⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun x : X => (x, z)) (ContinuousLinearMap.inl ℝ X Z) S x :=
    (hasFDerivAt_prodMk_left x z).hasFDerivWithinAt
  exact h1.comp x h2 fun y (hy : y ∈ S) => (⟨hy, hz⟩ : (y, z) ∈ S ×ˢ V)

variable [CompleteSpace F] [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z}
  [IsFiniteMeasureOnCompacts μ]

omit [NormedSpace ℝ X] [NormedSpace ℝ Z] in
theorem pressure_param_int {H : Type*} [NormedAddCommGroup H]
    {G : X × Z → H} (hK : IsCompact K) (hKV : K ⊆ V)
    (hG : ContinuousOn G (S ×ˢ V)) {x : X} (hx : x ∈ S) :
    IntegrableOn (fun z => G (x, z)) K μ :=
  (hG.comp (f := fun z : Z => (x, z)) (by fun_prop)
    fun z hz => ⟨hx, hKV hz⟩).integrableOn_compact hK

omit [CompleteSpace F] in
/-- Differentiation under the integral, up to the boundary of a convex set. -/
theorem pressure_param_deriv (hS : Convex ℝ S) (hSu : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hK : IsCompact K) (hKV : K ⊆ V) (hG : ContDiffOn ℝ ∞ G (S ×ˢ V)) {x₀ : X} (hx₀ : x₀ ∈ S) :
    HasFDerivWithinAt (fun x => ∫ z in K, G (x, z) ∂μ)
      (∫ z in K, pressure_dx S V G (x₀, z) ∂μ) S x₀ := by
  have hdc := (pressure_dx_smooth hSu hV hG).continuousOn
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set m : ℝ := μ.real K + 1 with hm
  have hm0 : 0 < m := by positivity
  obtain ⟨w, hw, hw'⟩ := IsCompact.mem_uniformity_of_prod hK
    (f := fun x z => pressure_dx S V G (x, z)) (s := S)
    (hdc.mono (prod_mono_right hKV)) hx₀
    (Metric.dist_mem_uniformity (ε := ε / m) (by positivity))
  obtain ⟨δ, hδ, hδw⟩ := Metric.mem_nhdsWithin_iff.1 hw
  have hball : ball x₀ δ ∩ S ∈ 𝓝[S] x₀ :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₀ hδ)) self_mem_nhdsWithin
  filter_upwards [hball] with x hx
  have hconv : Convex ℝ (ball x₀ δ ∩ S) := (convex_ball x₀ δ).inter hS
  have hpt : ∀ z ∈ K, ‖G (x, z) - G (x₀, z) - pressure_dx S V G (x₀, z) (x - x₀)‖
      ≤ ε / m * ‖x - x₀‖ := by
    intro z hz
    refine hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun x => G (x, z))
      (f' := fun x => pressure_dx S V G (x, z))
      (fun y (hy : y ∈ ball x₀ δ ∩ S) =>
        (pressure_dx_hasFDeriv hG hy.2 (hKV hz)).mono inter_subset_right)
      (fun y (hy : y ∈ ball x₀ δ ∩ S) => ?_) ⟨mem_ball_self hδ, hx₀⟩ hx
    rw [← dist_eq_norm]
    exact le_of_lt (hw' y (hδw hy) z hz)
  have hi1 := pressure_param_int (μ := μ) hK hKV hG.continuousOn hx.2
  have hi2 := pressure_param_int (μ := μ) hK hKV hG.continuousOn hx₀
  have hi3 := pressure_param_int (μ := μ) hK hKV hdc hx₀
  have he : (∫ z in K, G (x, z) ∂μ) - (∫ z in K, G (x₀, z) ∂μ)
      - (∫ z in K, pressure_dx S V G (x₀, z) ∂μ) (x - x₀)
      = ∫ z in K, (G (x, z) - G (x₀, z) - pressure_dx S V G (x₀, z) (x - x₀)) ∂μ := by
    have h1 : IntegrableOn (fun z => G (x, z) - G (x₀, z)) K μ := hi1.sub hi2
    have h2 : IntegrableOn (fun z => pressure_dx S V G (x₀, z) (x - x₀)) K μ :=
      hi3.apply_continuousLinearMap _
    rw [integral_sub h1 h2, integral_sub hi1 hi2, ContinuousLinearMap.integral_apply hi3]
  rw [he]
  refine (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hpt).trans ?_
  have h1 : ε / m * ‖x - x₀‖ * μ.real K ≤ ε / m * ‖x - x₀‖ * m := by
    gcongr
    linarith
  refine h1.trans (le_of_eq ?_)
  field_simp

end Deriv

variable {S : Set X} {V K : Set Z} [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z}
  [IsFiniteMeasureOnCompacts μ]

theorem pressure_param_nat (hS : Convex ℝ S) (hSu : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hK : IsCompact K) (hKV : K ⊆ V) (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {G : X × Z → F}, ContDiffOn ℝ ∞ G (S ×ˢ V) →
    ContDiffOn ℝ n (fun x => ∫ z in K, G (x, z) ∂μ) S := by
  induction n with
  | zero =>
    intro F _ _ _ G hG
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (pressure_param_deriv hS hSu hV hK hKV hG hx).continuousWithinAt
  | succ n ih =>
    intro F _ _ _ G hG
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderivWithin
      (fun x hx => (pressure_param_deriv hS hSu hV hK hKV hG hx).differentiableWithinAt)
      (fun h => absurd h (by simp)) ?_
    refine (ih (pressure_dx_smooth hSu hV hG)).congr fun x hx => ?_
    exact (pressure_param_deriv hS hSu hV hK hKV hG hx).fderivWithin (hSu x hx)

/-- An integral over a compact set is smooth in a parameter from a convex set, up to the
boundary. -/
theorem pressure_param {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hS : Convex ℝ S) (hSu : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hK : IsCompact K) (hKV : K ⊆ V) {G : X × Z → F} (hG : ContDiffOn ℝ ∞ G (S ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun x => ∫ z in K, G (x, z) ∂μ) S :=
  contDiffOn_infty.2 fun n => pressure_param_nat hS hSu hV hK hKV n hG

end ClosedNS
