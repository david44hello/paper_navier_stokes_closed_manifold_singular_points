-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.Pulse

/-!
# Extension from smooth sources to all of `L^{3/2}`

A linear map on the smooth fields in a ball that is bounded in the norm of `L^{3/2}` extends to all
classes and sees only the restriction to the ball. The target is a Banach space in any universe.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS

/-- Every class agrees on the ball with a class that vanishes off the ball. -/
theorem pulse_restrict (R : ℝ) (f : Flat.L32) : ∃ f' : Flat.L32,
    Flat.VanishesOff (ball 0 R) f' ∧
      Flat.pulse_res (3 / 2) (ball (0 : Flat.E) R) f' = Flat.pulse_res (3 / 2) (ball (0 : Flat.E) R) f := by
  have hB : MeasurableSet (ball (0 : Flat.E) R) := measurableSet_ball
  have h1 : MemLp ((ball (0 : Flat.E) R).indicator f) (3 / 2) (volume : Measure Flat.E) :=
    (Lp.memLp f).indicator hB.nullMeasurableSet
  refine ⟨h1.toLp _, ?_, ?_⟩
  · filter_upwards [h1.coeFn_toLp] with x hx hxB
    rw [hx, indicator_of_notMem hxB]
  · rw [Flat.pulse_res_eq hB]
    filter_upwards [h1.coeFn_toLp] with x hx hxB
    rw [hx, indicator_of_mem hxB]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Extension of a bounded linear map on the smooth fields in the ball. -/
theorem pulse_ext [CompleteSpace X] {R : ℝ} (hR : 0 < R) (T : Flat.pulse_F 0 R →ₗ[ℝ] X) {K : ℝ}
    (hK : 0 ≤ K) (hT : ∀ φ, ‖T φ‖ ≤ K * ‖Flat.pulse_toLp 0 R φ‖) :
    ∃ V : Flat.L32 →L[ℝ] X, (∀ φ, V (Flat.pulse_toLp 0 R φ) = T φ) ∧ ‖V‖ ≤ K ∧
      ∀ f f' : Flat.L32, Flat.pulse_res (3 / 2) (ball (0 : Flat.E) R) f'
        = Flat.pulse_res (3 / 2) (ball (0 : Flat.E) R) f → V f' = V f := by
  set B := ball (0 : Flat.E) R
  let e : Flat.pulse_F 0 R →ₗ[ℝ] Lp Flat.E (3 / 2) ((volume : Measure Flat.E).restrict B) :=
    (Flat.pulse_res (3 / 2) B).toLinearMap ∘ₗ Flat.pulse_toLp 0 R
  have hnorm : ∀ φ, ‖e φ‖ = ‖Flat.pulse_toLp 0 R φ‖ := by
    intro φ
    have h1 := Flat.pulse_toLp_coe 0 R φ
    have h2 : ⇑(e φ) =ᵐ[volume.restrict B] Flat.pulse_toLp 0 R φ :=
      LpToLpRestrictCLM_coeFn (𝕜 := ℝ) B _
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h2, eLpNorm_congr_ae h1,
      eLpNorm_congr_ae (ae_restrict_of_ae h1),
      eLpNorm_restrict_eq_of_support_subset φ.2.1.continuous.aestronglyMeasurable
        ((subset_tsupport _).trans φ.2.2.2)]
  have hrange : ∀ g : Lp Flat.E (3 / 2) ((volume : Measure Flat.E).restrict B), ∃ f : Flat.L32,
      Flat.VanishesOff B f ∧ Flat.pulse_res (3 / 2) B f = g := by
    intro g
    have h1 : MemLp (B.indicator g) (3 / 2) (volume : Measure Flat.E) :=
      (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 (Lp.memLp g)
    refine ⟨h1.toLp _, ?_, ?_⟩
    · filter_upwards [h1.coeFn_toLp] with x hx hxB
      rw [hx, indicator_of_notMem hxB]
    · refine Lp.ext ?_
      refine (LpToLpRestrictCLM_coeFn (𝕜 := ℝ) B _).trans ?_
      have h2 : ⇑(h1.toLp (B.indicator g)) =ᵐ[volume.restrict B] B.indicator g :=
        ae_restrict_of_ae h1.coeFn_toLp
      exact h2.trans (indicator_ae_eq_restrict measurableSet_ball.nullMeasurableSet)
  have hdense : DenseRange e := by
    intro g
    obtain ⟨f, hf, rfl⟩ := hrange g
    have h1 := image_closure_subset_closure_image
      (Flat.pulse_res (F := Flat.E) (3 / 2) B).continuous
      (mem_image_of_mem _ (Flat.pulse_dense hR hf))
    rwa [← range_comp] at h1
  have hbound : ∀ φ, ‖T φ‖ ≤ K * ‖e φ‖ := fun φ => by rw [hnorm]; exact hT φ
  refine ⟨T.extendOfNorm e ∘L Flat.pulse_res (3 / 2) B, fun φ => ?_, ?_, fun f f' hff => ?_⟩
  · exact LinearMap.extendOfNorm_eq hdense ⟨K, hbound⟩ φ
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := LinearMap.opNorm_extendOfNorm_le hdense hK hbound
    have h2 : ‖Flat.pulse_res (F := Flat.E) (3 / 2) B‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
      rw [one_mul]
      exact norm_Lp_toLp_restrict_le B f
    calc _ ≤ K * 1 := by gcongr
      _ = K := mul_one K
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hff]

/-- Continuity in time passes from smooth fields to all classes that vanish off the ball. -/
theorem pulse_ext_cont {R : ℝ} (hR : 0 < R) {V : ℝ → Flat.L32 →L[ℝ] X} {m : ℝ → ℝ}
    (hm : ∀ t ∈ Ioc (0 : ℝ) 1, ‖V t‖ ≤ m t) (hmono : ∀ s t, 0 < s → s ≤ t → m t ≤ m s)
    (hc : ∀ φ, ContinuousOn (fun t => V t (Flat.pulse_toLp 0 R φ)) (Ioc 0 1)) {f : Flat.L32}
    (hf : Flat.VanishesOff (ball 0 R) f) : ContinuousOn (fun t => V t f) (Ioc 0 1) := by
  intro t₀ ht₀
  refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt ht₀ fun U hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  have hm0 : 0 ≤ m (t₀ / 2) :=
    ((norm_nonneg _).trans (hm t₀ ht₀)).trans (hmono _ _ (half_pos ht₀.1) (by linarith [ht₀.1]))
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.1 (Flat.pulse_dense hR hf)
    (ε / (m (t₀ / 2) + 1)) (by positivity)
  refine ⟨Ioc 0 1 ∩ Ioi (t₀ / 2), inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith [ht₀.1]))),
    fun t => V t (Flat.pulse_toLp 0 R φ), hc φ t₀ ht₀, fun t ht => hεU ?_⟩
  rw [dist_eq_norm] at hφ ⊢
  rw [← map_sub]
  have h1 : ‖V t‖ ≤ m (t₀ / 2) := (hm t ht.1).trans (hmono _ _ (half_pos ht₀.1) (le_of_lt ht.2))
  calc _ ≤ ‖V t‖ * ‖f - Flat.pulse_toLp 0 R φ‖ := (V t).le_opNorm _
    _ ≤ m (t₀ / 2) * ‖f - Flat.pulse_toLp 0 R φ‖ := by gcongr
    _ ≤ (m (t₀ / 2) + 1) * ‖f - Flat.pulse_toLp 0 R φ‖ := by gcongr; linarith
    _ < (m (t₀ / 2) + 1) * (ε / (m (t₀ / 2) + 1)) := by gcongr
    _ = ε := by field_simp

/-- A map that respects `c • φ + ψ` is linear. -/
theorem pulse_linear {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (T : Y → X)
    (h : ∀ (c : ℝ) (φ ψ : Y), T (c • φ + ψ) = c • T φ + T ψ) :
    ∃ L : Y →ₗ[ℝ] X, ∀ φ, L φ = T φ := by
  have h0 : T 0 = 0 := by
    have := h 1 0 0
    simpa using this
  refine ⟨{ toFun := T, map_add' := fun φ ψ => by simpa using h 1 φ ψ, map_smul' := fun c φ => ?_ },
    fun _ => rfl⟩
  simpa [h0] using h c φ 0

end ClosedNS
