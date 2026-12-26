-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.Cutoff

/-!
# Averages of a field over affine images of the point

Operators `u ↦ ∫ k(ζ) u(α(ζ) x + β(ζ)) dζ` over a compact set of parameters. They commute with
derivatives in space and in time, up to a change of the weight `k`, and the derivatives of the
result are bounded by averages of the derivatives of `u`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

section Operator

variable {Ω : Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsLocallyFiniteMeasure μ]
  {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- The weighted average of `u` over the points `α ζ • x + β ζ` with `ζ` in `K`. -/
def profileCut_op (μ : Measure Ω) (K : Set Ω) (k : Ω → F →L[ℝ] F') (α : Ω → ℝ) (β : Ω → E)
    (u : E → F) (x : E) : F' :=
  ∫ ζ in K, k ζ (u (α ζ • x + β ζ)) ∂μ

variable {K : Set Ω} {k : Ω → F →L[ℝ] F'} {α : Ω → ℝ} {β : Ω → E}

/-- An average of a field that is smooth in time and space is smooth in time and space. -/
theorem profileCut_op_contDiffOn (hK : IsCompact K) (hk : ContDiff ℝ ∞ k) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) {U : ℝ → E → F}
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × E => U z.1 z.2) (Iio 1 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => profileCut_op μ K k α β (U z.1) z.2) (Iio 1 ×ˢ univ) := by
  have hF : ContDiffOn ℝ ∞ (Function.uncurry
      fun (z : ℝ × E) (ζ : Ω) => k ζ (U z.1 (α ζ • z.2 + β ζ))) ((Iio 1 ×ˢ univ) ×ˢ K) := by
    have h1 : ContDiffOn ℝ ∞ (fun w : (ℝ × E) × Ω => U w.1.1 (α w.2 • w.1.2 + β w.2))
        ((Iio 1 ×ˢ univ) ×ˢ K) := by
      have hg : ContDiff ℝ ∞ (fun w : (ℝ × E) × Ω => (w.1.1, α w.2 • w.1.2 + β w.2)) := by
        fun_prop
      exact hU.comp hg.contDiffOn fun w hw => ⟨hw.1.1, mem_univ _⟩
    exact (hk.comp contDiff_snd).contDiffOn.clm_apply h1
  exact hF.parametric_integral (n := ⊤) (isOpen_Iio.prod isOpen_univ) hK Subset.rfl
    hK.measure_lt_top.ne

theorem profileCut_op_contDiff (hK : IsCompact K) (hk : ContDiff ℝ ∞ k) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) {u : E → F} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (profileCut_op μ K k α β u) := by
  have hF : ContDiff ℝ ∞ (Function.uncurry
      fun (x : E) (ζ : Ω) => k ζ (u (α ζ • x + β ζ))) := by
    unfold Function.uncurry
    fun_prop
  exact hF.parametric_integral (n := ⊤) hK Subset.rfl hK.measure_lt_top.ne

/-- The weight after one derivative. -/
def profileCut_weight (k : Ω → F →L[ℝ] F') (α : Ω → ℝ) (ζ : Ω) : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F') :=
  ContinuousLinearMap.compL ℝ E F F' (α ζ • k ζ)

omit [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] in
theorem profileCut_weight_apply (ζ : Ω) (L : E →L[ℝ] F) (v : E) :
    profileCut_weight k α ζ L v = α ζ • k ζ (L v) := by
  simp [profileCut_weight]

omit [FiniteDimensional ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem profileCut_weight_contDiff (hk : ContDiff ℝ ∞ k) (hα : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ (profileCut_weight k α) :=
  ContDiff.clm_apply contDiff_const (hα.smul hk)

omit [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] in
theorem profileCut_weight_norm {ζ : Ω} {κ : ℝ} (h : ‖k ζ‖ ≤ κ) (hα : |α ζ| ≤ 1) :
    ‖profileCut_weight k α ζ‖ ≤ κ := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans h
  refine ContinuousLinearMap.opNorm_le_bound _ hκ fun L => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [profileCut_weight_apply, norm_smul, Real.norm_eq_abs]
  calc |α ζ| * ‖k ζ (L v)‖ ≤ 1 * (κ * (‖L‖ * ‖v‖)) := by
        gcongr
        exact ((k ζ).le_opNorm _).trans (by gcongr; exact L.le_opNorm v)
    _ = κ * ‖L‖ * ‖v‖ := by ring

/-- The derivative of an average is the average of the derivative. -/
theorem profileCut_op_fderiv (hK : IsCompact K) (hk : ContDiff ℝ ∞ k) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) {u : E → F} (hu : ContDiff ℝ ∞ u) :
    fderiv ℝ (profileCut_op μ K k α β u)
      = profileCut_op μ K (profileCut_weight k α) α β (fderiv ℝ u) := by
  funext x
  have hF : ContDiff ℝ ∞ (Function.uncurry
      fun (x : E) (ζ : Ω) => k ζ (u (α ζ • x + β ζ))) := by
    unfold Function.uncurry
    fun_prop
  have h := hasFDerivAt_integral_of_contDiffOn (μ := μ) (𝕜 := ℝ) (x₀ := x) (u := univ)
    univ_mem hK hK.measure_lt_top.ne Subset.rfl (hF.of_le (by simp)).contDiffOn
  have h2 := h.fderiv
  change fderiv ℝ (profileCut_op μ K k α β u) x = _ at h2
  rw [h2]
  refine setIntegral_congr_fun hK.measurableSet fun ζ _ => ?_
  have h3 : HasFDerivAt (fun y : E => α ζ • y + β ζ) (α ζ • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).const_smul (α ζ)).add_const _
  have h4 : HasFDerivAt (fun y : E => k ζ (u (α ζ • y + β ζ))) _ x :=
    (k ζ).hasFDerivAt.comp x
      ((hu.differentiable (by simp) (α ζ • x + β ζ)).hasFDerivAt.comp x h3)
  show fderiv ℝ (fun y : E => k ζ (u (α ζ • y + β ζ))) x = _
  rw [h4.fderiv]
  ext v : 1
  simp [profileCut_weight_apply]

theorem profileCut_op_integrable (hK : IsCompact K) (hk : Continuous k) (hα : Continuous α)
    (hβ : Continuous β) {u : E → F} (hu : Continuous u) (x : E) :
    IntegrableOn (fun ζ => k ζ (u (α ζ • x + β ζ))) K μ :=
  (Continuous.continuousOn (by fun_prop)).integrableOn_compact hK

/-- The directional derivative of an average. -/
theorem profileCut_op_fderiv_apply [CompleteSpace F'] (hK : IsCompact K) (hk : ContDiff ℝ ∞ k)
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) {u : E → F} (hu : ContDiff ℝ ∞ u) (x v : E) :
    fderiv ℝ (profileCut_op μ K k α β u) x v
      = ∫ ζ in K, α ζ • k ζ (fderiv ℝ u (α ζ • x + β ζ) v) ∂μ := by
  rw [profileCut_op_fderiv hK hk hα hβ hu, profileCut_op,
    ContinuousLinearMap.integral_apply]
  · exact setIntegral_congr_fun hK.measurableSet fun ζ _ => profileCut_weight_apply _ _ _
  · exact profileCut_op_integrable hK (profileCut_weight_contDiff hk hα).continuous hα.continuous
      hβ.continuous (hu.continuous_fderiv (by simp)) x

/-- The time derivative of an average. -/
theorem profileCut_op_deriv [CompleteSpace F'] (hK : IsCompact K) (hk : ContDiff ℝ ∞ k)
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) {U : ℝ → E → F}
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × E => U z.1 z.2) (Iio 1 ×ˢ univ)) {t : ℝ} (ht : t < 1)
    (x : E) : HasDerivAt (fun s => profileCut_op μ K k α β (U s) x)
      (profileCut_op μ K k α β (fun y => deriv (fun s => U s y) t) x) t := by
  have hF : ContDiffOn ℝ ∞ (Function.uncurry
      fun (s : ℝ) (ζ : Ω) => k ζ (U s (α ζ • x + β ζ))) (Iio 1 ×ˢ K) := by
    have h1 : ContDiffOn ℝ ∞ (fun w : ℝ × Ω => U w.1 (α w.2 • x + β w.2)) (Iio 1 ×ˢ K) := by
      have hg : ContDiff ℝ ∞ (fun w : ℝ × Ω => (w.1, α w.2 • x + β w.2)) := by
        fun_prop
      exact hU.comp hg.contDiffOn fun w hw => ⟨hw.1, mem_univ _⟩
    exact (hk.comp contDiff_snd).contDiffOn.clm_apply h1
  have h := hasFDerivAt_integral_of_contDiffOn (μ := μ) (𝕜 := ℝ) (x₀ := t) (u := Iio 1)
    (isOpen_Iio.mem_nhds ht) hK hK.measure_lt_top.ne Subset.rfl (hF.of_le (by simp))
  have h2 := h.hasDerivAt
  refine h2.congr_deriv ?_
  rw [ContinuousLinearMap.integral_apply]
  · refine setIntegral_congr_fun hK.measurableSet fun ζ _ => ?_
    have h3 : DifferentiableAt ℝ (fun s => U s (α ζ • x + β ζ)) t := by
      have h4 := (hU.contDiffAt ((isOpen_Iio.prod isOpen_univ).mem_nhds
        (show (t, α ζ • x + β ζ) ∈ Iio (1 : ℝ) ×ˢ univ from ⟨ht, mem_univ _⟩))).differentiableAt
          (by simp)
      exact h4.comp (f := fun s : ℝ => (s, α ζ • x + β ζ)) t (by fun_prop)
    show fderiv ℝ (fun s => k ζ (U s (α ζ • x + β ζ))) t 1 = _
    rw [fderiv_apply_one_eq_deriv]
    exact ((k ζ).hasFDerivAt.comp_hasDerivAt t h3.hasDerivAt).deriv
  · have h5 := (hF.of_le (n := ∞) (m := 1) (by simp)).fderiv_left isOpen_Iio (n := 0)
    have h6 : ContinuousOn (fun ζ => fderiv ℝ (fun s => k ζ (U s (α ζ • x + β ζ))) t) K :=
      h5.continuousOn.comp (f := fun ζ => (t, ζ)) (by fun_prop) fun ζ hζ => ⟨ht, hζ⟩
    exact h6.integrableOn_compact hK

/-- An average is bounded by the average of the norm. -/
theorem profileCut_op_norm_le (hK : IsCompact K) (hα : Continuous α)
    (hβ : Continuous β) {κ : ℝ} (hκ : ∀ ζ ∈ K, ‖k ζ‖ ≤ κ) {u : E → F} (hu : Continuous u) (x : E) :
    ‖profileCut_op μ K k α β u x‖ ≤ κ * ∫ ζ in K, ‖u (α ζ • x + β ζ)‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ ?_
  · exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact hK
  · refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun ζ hζ => ?_)
    exact ((k ζ).le_opNorm _).trans (by gcongr; exact hκ ζ hζ)

end Operator

end ClosedNS.Flat
