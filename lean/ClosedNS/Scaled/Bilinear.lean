-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.AbstractGlue

/-!
# Time integrals of a bilinear response

Continuity of the integral of a bilinear map with a kernel that is singular at time zero.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- The powers of the scale cancel in the response to the quadratic source. -/
theorem scaled_rpow_B {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    ℓ ^ (3 / 2 : ℝ) * (ℓ ^ 2 * t) ^ (-(3 / 4) : ℝ) = t ^ (-(3 / 4) : ℝ) := by
  rw [Real.mul_rpow (sq_nonneg ℓ) ht.le, ← mul_assoc, ← Real.rpow_two ℓ, ← Real.rpow_mul hℓ.le,
    ← Real.rpow_add hℓ]
  have hexp : (3 / 2 : ℝ) + 2 * -(3 / 4) = 0 := by norm_num
  rw [hexp, Real.rpow_zero, one_mul]

/-- One power of the scale is left in the response to the term of order zero. -/
theorem scaled_rpow_L {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    ℓ ^ 2 * (ℓ ^ 2 * t) ^ (-(1 / 2) : ℝ) = ℓ * t ^ (-(1 / 2) : ℝ) := by
  rw [Real.mul_rpow (sq_nonneg ℓ) ht.le, ← mul_assoc, ← Real.rpow_two ℓ, ← Real.rpow_mul hℓ.le,
    ← Real.rpow_add hℓ]
  have hexp : (2 : ℝ) + 2 * -(1 / 2) = 1 := by norm_num
  rw [hexp, Real.rpow_one]

/-- The powers of the scale in the linearized source. -/
theorem scaled_rpow_tau {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ (3 / 2 : ℝ) * ℓ ^ (1 / 2 : ℝ) = ℓ ^ 2 := by
  rw [← Real.rpow_add hℓ]
  have hexp : (3 / 2 : ℝ) + 1 / 2 = 2 := by norm_num
  rw [hexp, Real.rpow_two]

section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : ℝ} {B : ℝ → Y →L[ℝ] Y →L[ℝ] Y}

/-- A bilinear kernel, applied to two continuous paths, is continuous away from time zero. -/
theorem scaled_bilinear_apply_continuousOn
    (hBn : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y y', ‖B t y y'‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖)
    (hBc : ∀ y y', ContinuousOn (fun t => B t y y') (Ioc 0 1))
    {S : Set ℝ} (hS : S ⊆ Ioc 0 1) {u w : ℝ → Y}
    (hu : ContinuousOn u S) (hw : ContinuousOn w S) :
    ContinuousOn (fun r => B r (u r) (w r)) S := by
  intro r₀ hr₀
  have hr₀' := hS hr₀
  have h1 : Tendsto (fun r => B r (u r₀) (w r₀)) (𝓝[S] r₀) (𝓝 (B r₀ (u r₀) (w r₀))) :=
    ((hBc (u r₀) (w r₀)) r₀ hr₀').mono_left (nhdsWithin_mono _ hS)
  have hrp : Tendsto (fun r : ℝ => C * r ^ (-(3 / 4) : ℝ)) (𝓝[S] r₀)
      (𝓝 (C * r₀ ^ (-(3 / 4) : ℝ))) :=
    ((Real.continuousAt_rpow_const r₀ _ (Or.inl hr₀'.1.ne')).tendsto.mono_left
      nhdsWithin_le_nhds).const_mul C
  have hu' : Tendsto (fun r => ‖u r - u r₀‖) (𝓝[S] r₀) (𝓝 0) := by
    simpa using ((hu r₀ hr₀).tendsto.sub_const (u r₀)).norm
  have hw' : Tendsto (fun r => ‖w r - w r₀‖) (𝓝[S] r₀) (𝓝 0) := by
    simpa using ((hw r₀ hr₀).tendsto.sub_const (w r₀)).norm
  have h2 : Tendsto (fun r => B r (u r - u r₀) (w r)) (𝓝[S] r₀) (𝓝 0) := by
    have h := (hrp.mul hu').mul (hw r₀ hr₀).tendsto.norm
    rw [mul_zero, zero_mul] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [self_mem_nhdsWithin] with r hr using hBn r (hS hr) _ _
  have h3 : Tendsto (fun r => B r (u r₀) (w r - w r₀)) (𝓝[S] r₀) (𝓝 0) := by
    have h := (hrp.mul_const ‖u r₀‖).mul hw'
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [self_mem_nhdsWithin] with r hr using hBn r (hS hr) _ _
  have h4 := (h2.add h3).add h1
  rw [zero_add, zero_add] at h4
  refine h4.congr fun r => ?_
  rw [map_sub, map_sub, sub_apply]
  abel

/-- The bound of the kernel on two bounded paths. -/
theorem scaled_bilinear_bound (hC : 0 ≤ C)
    (hBn : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y y', ‖B t y y'‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖)
    {y y' : Y} {Mu Mw r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hy : ‖y‖ ≤ Mu) (hy' : ‖y'‖ ≤ Mw) :
    ‖B r y y'‖ ≤ C * r ^ (-(3 / 4) : ℝ) * (Mu * Mw) := by
  have h1 : 0 ≤ C * r ^ (-(3 / 4) : ℝ) := mul_nonneg hC (Real.rpow_nonneg hr.1.le _)
  calc _ ≤ C * r ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖ := hBn r hr y y'
    _ = C * r ^ (-(3 / 4) : ℝ) * (‖y‖ * ‖y'‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hy hy' (norm_nonneg _) ((norm_nonneg _).trans hy)) h1

/-- The bound of the kernel is integrable. -/
theorem scaled_bilinear_dom (C M t : ℝ) :
    IntegrableOn (fun r : ℝ => C * r ^ (-(3 / 4) : ℝ) * M) (Ioc 0 t) :=
  (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := -(3 / 4))
    (by norm_num)).const_mul C).mul_const M).1

/-- The integrand of the bilinear response is integrable. -/
theorem scaled_bilinear_intervalIntegrable (hC : 0 ≤ C)
    (hBn : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y y', ‖B t y y'‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖)
    (hBc : ∀ y y', ContinuousOn (fun t => B t y y') (Ioc 0 1))
    {u w : ℝ → Y} (hu : ContinuousOn u (Ico 0 1)) (hw : ContinuousOn w (Ico 0 1))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    IntervalIntegrable (fun s => B (t - s) (u s) (w s)) volume 0 t := by
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ht.2.le
  have hm : ∀ r ∈ Icc (0 : ℝ) t, t - r ∈ Ico (0 : ℝ) 1 := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩
  have hu' : ContinuousOn (fun r => u (t - r)) (Icc 0 t) := hu.comp (by fun_prop) hm
  have hw' : ContinuousOn (fun r => w (t - r)) (Icc 0 t) := hw.comp (by fun_prop) hm
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw'
  have key : IntervalIntegrable (fun r => B r (u (t - r)) (w (t - r))) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    refine Integrable.mono' (scaled_bilinear_dom C (Mu * Mw) t) ?_ ?_
    · exact (scaled_bilinear_apply_continuousOn hBn hBc hsub (hu'.mono Ioc_subset_Icc_self)
        (hw'.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_)
      exact scaled_bilinear_bound hC hBn (hsub hr) (hMu r ⟨hr.1.le, hr.2⟩) (hMw r ⟨hr.1.le, hr.2⟩)
  have := (key.comp_sub_left t).symm
  simpa using this

/-- The bilinear response is continuous in time. -/
theorem scaled_bilinear_convolution_continuousOn [CompleteSpace Y] (hC : 0 ≤ C)
    (hBn : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y y', ‖B t y y'‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖)
    (hBc : ∀ y y', ContinuousOn (fun t => B t y y') (Ioc 0 1))
    {u w : ℝ → Y} (hu : ContinuousOn u (Ico 0 1)) (hw : ContinuousOn w (Ico 0 1)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, B (t - s) (u s) (w s)) (Ico 0 1) := by
  intro t₀ ht₀
  obtain ⟨b, hb0, hb1⟩ := exists_between ht₀.2
  have hb : 0 ≤ b := ht₀.1.trans hb0.le
  -- the paths, frozen outside `[0, b]`
  set cl : ℝ → ℝ := fun s => max 0 (min s b) with hcl
  have hmaps : ∀ s, cl s ∈ Icc 0 b := fun s => ⟨le_max_left _ _, max_le hb (min_le_right _ _)⟩
  have hclc : Continuous cl := by fun_prop
  have hsub : Icc (0 : ℝ) b ⊆ Ico 0 1 := fun s hs => ⟨hs.1, hs.2.trans_lt hb1⟩
  have huc : Continuous fun s => u (cl s) := (hu.mono hsub).comp_continuous hclc hmaps
  have hwc : Continuous fun s => w (cl s) := (hw.mono hsub).comp_continuous hclc hmaps
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.mono hsub)
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.mono hsub)
  set F : ℝ → ℝ → Y := fun t =>
    (Iic t).indicator fun r => B r (u (cl (t - r))) (w (cl (t - r))) with hF
  have hcont : ContinuousAt (fun t => ∫ r in Ioc (0 : ℝ) 1, F t r) t₀ := by
    refine continuousAt_of_dominated
      (bound := fun r : ℝ => C * r ^ (-(3 / 4) : ℝ) * (Mu * Mw)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun t => ?_
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Iic
      exact (scaled_bilinear_apply_continuousOn hBn hBc subset_rfl
        (huc.comp (by fun_prop : Continuous fun r : ℝ => t - r)).continuousOn
        (hwc.comp (by fun_prop : Continuous fun r : ℝ => t - r)).continuousOn).aestronglyMeasurable
          measurableSet_Ioc
    · refine Eventually.of_forall fun t => ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_)
      refine (norm_indicator_le_norm_self _ _).trans ?_
      exact scaled_bilinear_bound hC hBn hr (hMu _ (hmaps _)) (hMw _ (hmaps _))
    · exact scaled_bilinear_dom C (Mu * Mw) 1
    · have hne : ∀ᵐ r : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), r ≠ t₀ :=
        ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
      filter_upwards [hne] with r hr
      rcases lt_or_gt_of_ne hr with h | h
      · have hc : ContinuousAt (fun t => B r (u (cl (t - r))) (w (cl (t - r)))) t₀ :=
          (((B r).continuous.comp (huc.comp (by fun_prop : Continuous fun t : ℝ => t - r))).clm_apply
            (hwc.comp (by fun_prop : Continuous fun t : ℝ => t - r))).continuousAt
        refine hc.congr ?_
        filter_upwards [lt_mem_nhds h] with t ht
        simp only [hF]
        rw [indicator_of_mem (mem_Iic.2 (le_of_lt ht))]
      · refine (continuousAt_const (y := (0 : Y))).congr ?_
        filter_upwards [gt_mem_nhds h] with t ht
        simp only [hF]
        rw [indicator_of_notMem (by simpa using ht)]
  have heq : ∀ t ∈ Icc 0 b,
      ∫ r in Ioc (0 : ℝ) 1, F t r = ∫ s in (0 : ℝ)..t, B (t - s) (u s) (w s) := by
    intro t ht
    have h1 : ∫ s in (0 : ℝ)..t, B (t - s) (u s) (w s)
        = ∫ r in (0 : ℝ)..t, B r (u (t - r)) (w (t - r)) := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (fun r => B r (u (t - r)) (w (t - r))) t
      simpa using this
    have h2 : Ioc (0 : ℝ) 1 ∩ Iic t = Ioc 0 t := by
      rw [Ioc_inter_Iic, min_eq_right (ht.2.trans hb1.le)]
    simp only [hF]
    rw [h1, setIntegral_indicator measurableSet_Iic, h2, intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have h3 : cl (t - r) = t - r := by
      simp only [hcl]
      rw [min_eq_left (by linarith [hr.1, ht.2]), max_eq_right (by linarith [hr.2])]
    simp only [h3]
  refine (hcont.continuousWithinAt (s := Ico 0 1)).congr_of_eventuallyEq ?_
    (heq t₀ ⟨ht₀.1, hb0.le⟩).symm
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hb0)] with t ht htb
  exact (heq t ⟨ht.1, le_of_lt htb⟩).symm

end

end ClosedNS
