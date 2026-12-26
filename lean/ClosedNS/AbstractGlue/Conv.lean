-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.Evolution
public import ClosedNS.Flat.Glue.Path

/-!
# Weighted time integrals in Banach spaces, with constants that do not depend on the spaces

The integral `∫₀ᵗ K(t-s) F(s) ds` for a strongly continuous kernel of size `t^(-3/4)` and a
continuous source of size `(1-s)^(-1/2+κ)`, and the same for an integrand that is not linear.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- `A` is the constant of the integral of the kernel `t^(-3/4)` against the weight of sources. -/
def abstractGlue_IsConst (κ A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ δ : ℝ, 0 < δ →
    IntegrableOn (fun r : ℝ => r ^ (-(3 / 4) : ℝ) * (δ + r) ^ (-(1 / 2) + κ)) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), r ^ (-(3 / 4) : ℝ) * (δ + r) ^ (-(1 / 2) + κ) = A * δ ^ (κ - 1 / 4)

theorem abstractGlue_exists_const {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 4) :
    ∃ A, abstractGlue_IsConst κ A := by
  obtain ⟨A, hA, h⟩ := Flat.evolution_kernel (p := 3 / 4) (q := 1 / 2 - κ) (by norm_num)
    (by linarith) (by linarith)
  refine ⟨A, hA, fun δ hδ => ?_⟩
  have h1 := h δ hδ
  rw [show -(1 / 2 - κ) = -(1 / 2) + κ by ring,
    show (1 : ℝ) - 3 / 4 - (1 / 2 - κ) = κ - 1 / 4 by ring] at h1
  exact h1

section Bound

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The weighted bound of a time integral. -/
theorem abstractGlue_integral_le [CompleteSpace X] {κ A : ℝ} (hA : abstractGlue_IsConst κ A)
    {f : ℝ → X} {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (h : ∀ s ∈ Ico (0 : ℝ) t,
      ‖f s‖ ≤ M * (t - s) ^ (-(3 / 4) : ℝ) * (1 - s) ^ (-(1 / 2) + κ)) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ A * M * (1 - t) ^ (κ - 1 / 4) := by
  have hδ : 0 < 1 - t := by linarith [ht.2]
  obtain ⟨hint, hval⟩ := hA.2 (1 - t) hδ
  refine (Flat.evolution_norm_integral_le ht.1 (hint.const_mul M) ?_ ?_).trans ?_
  · intro r hr
    positivity
  · intro s hs
    refine (h s hs).trans_eq ?_
    rw [show (1 - t) + (t - s) = 1 - s by ring]
    ring
  · rw [integral_const_mul, hval]
    exact le_of_eq (by ring)

/-- A strongly continuous kernel of size `C t^(-3/4)`. -/
structure abstractGlue_IsKernel (C : ℝ) (K : ℝ → Z →L[ℝ] X) : Prop where
  norm : ∀ t ∈ Ioc (0 : ℝ) 1, ‖K t‖ ≤ C * t ^ (-(3 / 4) : ℝ)
  cont : ∀ z, ContinuousOn (fun t => K t z) (Ioc 0 1)

/-- A continuous source of size `M (1-s)^(-1/2+κ)`. -/
structure abstractGlue_IsSource (κ M : ℝ) (F : ℝ → Z) : Prop where
  cont : ContinuousOn F (Ico 0 1)
  norm : ∀ s ∈ Ico (0 : ℝ) 1, ‖F s‖ ≤ M * (1 - s) ^ (-(1 / 2) + κ)

/-- The integral of a source against a kernel. -/
def abstractGlue_conv (K : ℝ → Z →L[ℝ] X) (F : ℝ → Z) (t : ℝ) : X :=
  ∫ s in (0 : ℝ)..t, K (t - s) (F s)

theorem abstractGlue_conv_norm [CompleteSpace X] {κ A : ℝ} (hA : abstractGlue_IsConst κ A)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) {K : ℝ → Z →L[ℝ] X} {F : ℝ → Z}
    (hK : ∀ t ∈ Ioc (0 : ℝ) 1, ‖K t‖ ≤ C * t ^ (-(3 / 4) : ℝ))
    (hF : ∀ s ∈ Ico (0 : ℝ) 1, ‖F s‖ ≤ M * (1 - s) ^ (-(1 / 2) + κ)) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    ‖abstractGlue_conv K F t‖ ≤ A * (C * M) * (1 - t) ^ (κ - 1 / 4) := by
  refine abstractGlue_integral_le hA (mul_nonneg hC hM) ht fun s hs => ?_
  have h1 := hK (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have h2 := hF s ⟨hs.1, hs.2.trans ht.2⟩
  refine ((K (t - s)).le_of_opNorm_le_of_le h1 h2).trans_eq ?_
  ring

theorem abstractGlue_conv_integrable {C : ℝ} {K : ℝ → Z →L[ℝ] X}
    (hK : abstractGlue_IsKernel C K) {F : ℝ → Z} (hF : ContinuousOn F (Ico 0 1)) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : IntervalIntegrable (fun s => K (t - s) (F s)) volume 0 t :=
  Flat.evolution_intervalIntegrable (by norm_num) hK.norm hK.cont ht.1 ht.2.le
    (hF.mono fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩)

theorem abstractGlue_conv_continuousOn [CompleteSpace X] [CompleteSpace Z] {C : ℝ}
    {K : ℝ → Z →L[ℝ] X} (hK : abstractGlue_IsKernel C K) {F : ℝ → Z}
    (hF : ContinuousOn F (Ico 0 1)) : ContinuousOn (abstractGlue_conv K F) (Ico 0 1) :=
  (Flat.convolution_continuousOn (by norm_num) (by norm_num) hK.norm hK.cont hF).2

theorem abstractGlue_conv_lin {C : ℝ} {K : ℝ → Z →L[ℝ] X} (hK : abstractGlue_IsKernel C K)
    {F F' : ℝ → Z} (hF : ContinuousOn F (Ico 0 1)) (hF' : ContinuousOn F' (Ico 0 1)) (c : ℝ)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    abstractGlue_conv K (fun s => c • F s + F' s) t
      = c • abstractGlue_conv K F t + abstractGlue_conv K F' t := by
  unfold abstractGlue_conv
  simp only [map_add, map_smul]
  refine (intervalIntegral.integral_add ((abstractGlue_conv_integrable hK hF ht).smul c)
    (abstractGlue_conv_integrable hK hF' ht)).trans ?_
  exact congrArg (· + _) (intervalIntegral.integral_smul c _)

theorem abstractGlue_conv_sub {C : ℝ} {K : ℝ → Z →L[ℝ] X} (hK : abstractGlue_IsKernel C K)
    {F F' : ℝ → Z} (hF : ContinuousOn F (Ico 0 1)) (hF' : ContinuousOn F' (Ico 0 1))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    abstractGlue_conv K (fun s => F s - F' s) t
      = abstractGlue_conv K F t - abstractGlue_conv K F' t := by
  unfold abstractGlue_conv
  simp only [map_sub]
  exact intervalIntegral.integral_sub (abstractGlue_conv_integrable hK hF ht)
    (abstractGlue_conv_integrable hK hF' ht)

/-- A strongly continuous family of size `C (1-s)^(-1/4)` maps continuous paths on `[0,1)` to
continuous paths. -/
theorem abstractGlue_apply_continuousOn {C : ℝ} {Θ : ℝ → X →L[ℝ] Z}
    (hΘc : ∀ x, ContinuousOn (fun s => Θ s x) (Ico 0 1))
    (hΘ : ∀ s ∈ Ico (0 : ℝ) 1, ‖Θ s‖ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ))
    {x : ℝ → X} (hx : ContinuousOn x (Ico 0 1)) : ContinuousOn (fun s => Θ s (x s)) (Ico 0 1) := by
  have hmap : MapsTo (fun r : ℝ => 1 - r) (Ioc 0 1) (Ico 0 1) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hmap' : MapsTo (fun r : ℝ => 1 - r) (Ico 0 1) (Ioc 0 1) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h := Flat.evolution_apply_continuousOn (a := 1 / 4) (C := C) (K := fun r => Θ (1 - r))
    (z := fun r => x (1 - r)) (S := Ioc 0 1)
    (fun t ht => by simpa using hΘ (1 - t) (hmap ht))
    (fun z => (hΘc z).comp (by fun_prop) hmap) subset_rfl (hx.comp (by fun_prop) hmap)
  have hc : ContinuousOn (fun r : ℝ => 1 - r) (Ico 0 1) := by fun_prop
  have h2 := h.comp hc hmap'
  refine h2.congr fun s _ => ?_
  simp

/-- A path under a family of size `C (1-s)^(-1/4)` is a source. -/
theorem abstractGlue_isSource {κ C : ℝ} {Θ : ℝ → X →L[ℝ] Z}
    (hΘc : ∀ x, ContinuousOn (fun s => Θ s x) (Ico 0 1))
    (hΘ : ∀ s ∈ Ico (0 : ℝ) 1, ‖Θ s‖ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ))
    {x : ℝ → X} (hx : ContinuousOn x (Ico 0 1)) {M : ℝ}
    (hxM : ∀ s ∈ Ico (0 : ℝ) 1, ‖x s‖ ≤ M * (1 - s) ^ (κ - 1 / 4)) :
    abstractGlue_IsSource κ (C * M) (fun s => Θ s (x s)) := by
  refine ⟨abstractGlue_apply_continuousOn hΘc hΘ hx, fun s hs => ?_⟩
  refine ((Θ s).le_of_opNorm_le_of_le (hΘ s hs) (hxM s hs)).trans_eq ?_
  rw [show -(1 / 2) + κ = -(1 / 4) + (κ - 1 / 4) by ring, ← Flat.glue_weight_mul hs]
  ring

end Bound

section Joint

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
theorem abstractGlue_joint_integrable {G : ℝ → ℝ → X}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Ioc 0 1 ×ˢ Ico 0 1))
    (hGb : ∀ b < (1 : ℝ), ∃ M : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc 0 b,
      ‖G r s‖ ≤ M * r ^ (-(3 / 4) : ℝ)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    IntervalIntegrable (fun s => G (t - s) s) volume 0 t := by
  obtain ⟨M, hM⟩ := hGb t ht.2
  have key : IntervalIntegrable (fun r => G r (t - r)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    have hi : IntegrableOn (fun r : ℝ => M * r ^ (-(3 / 4) : ℝ)) (Ioc 0 t) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := -(3 / 4))
        (by norm_num)).const_mul M).1
    have hsub : ∀ r ∈ Ioc 0 t, r ∈ Ioc (0 : ℝ) 1 ∧ t - r ∈ Icc 0 t := fun r hr =>
      ⟨⟨hr.1, hr.2.trans ht.2.le⟩, by linarith [hr.2], by linarith [hr.1]⟩
    refine Integrable.mono' hi ?_ ?_
    · have hc : ContinuousOn (fun r => G r (t - r)) (Ioc 0 t) :=
        hG.comp (f := fun r : ℝ => (r, t - r)) (by fun_prop) fun r hr =>
          ⟨(hsub r hr).1, (hsub r hr).2.1, (hsub r hr).2.2.trans_lt ht.2⟩
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr =>
        hM r (hsub r hr).1 _ (hsub r hr).2)
  have := (key.comp_sub_left t).symm
  simpa using this

/-- The time integral of a jointly continuous integrand with a singular bound is continuous. -/
theorem abstractGlue_joint_continuousOn {G : ℝ → ℝ → X}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Ioc 0 1 ×ˢ Ico 0 1))
    (hGb : ∀ b < (1 : ℝ), ∃ M : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc 0 b,
      ‖G r s‖ ≤ M * r ^ (-(3 / 4) : ℝ)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, G (t - s) s) (Ico 0 1) := by
  intro t₀ ht₀
  obtain ⟨b, hb0, hb1⟩ := exists_between ht₀.2
  have hb : 0 ≤ b := ht₀.1.trans hb0.le
  obtain ⟨M, hM⟩ := hGb b hb1
  -- the second variable, frozen outside `[0, b]`
  set p : ℝ → ℝ := fun s => max 0 (min s b) with hp
  have hpc : Continuous p := by fun_prop
  have hmaps : ∀ s, p s ∈ Icc 0 b := fun s =>
    ⟨le_max_left _ _, max_le hb (min_le_right _ _)⟩
  have hmaps' : ∀ s, p s ∈ Ico (0 : ℝ) 1 := fun s => ⟨(hmaps s).1, (hmaps s).2.trans_lt hb1⟩
  set Φ : ℝ → ℝ → X := fun t => (Iic t).indicator fun r => G r (p (t - r)) with hΦ
  have hcont : ContinuousAt (fun t => ∫ r in Ioc (0 : ℝ) 1, Φ t r) t₀ := by
    refine continuousAt_of_dominated (bound := fun r : ℝ => M * r ^ (-(3 / 4) : ℝ)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun t => ?_
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Iic
      have hc : ContinuousOn (fun r => G r (p (t - r))) (Ioc 0 1) :=
        hG.comp (f := fun r : ℝ => (r, p (t - r)))
          (continuous_id.prodMk (hpc.comp (by fun_prop))).continuousOn
          fun r hr => ⟨hr, hmaps' _⟩
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · refine Eventually.of_forall fun t => ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_)
      exact (norm_indicator_le_norm_self _ _).trans (hM r hr _ (hmaps _))
    · exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(3 / 4))
        (by norm_num)).const_mul M).1
    · have hne : ∀ᵐ r : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), r ≠ t₀ :=
        ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with r hr hr1
      rcases lt_or_gt_of_ne hr with h | h
      · have hc : Continuous (fun t => G r (p (t - r))) :=
          hG.comp_continuous (f := fun t : ℝ => (r, p (t - r)))
            (continuous_const.prodMk (hpc.comp (by fun_prop))) fun t => ⟨hr1, hmaps' _⟩
        refine hc.continuousAt.congr ?_
        filter_upwards [lt_mem_nhds h] with t ht
        simp only [hΦ]
        rw [indicator_of_mem (mem_Iic.2 (le_of_lt ht))]
      · refine (continuousAt_const (y := (0 : X))).congr ?_
        filter_upwards [gt_mem_nhds h] with t ht
        simp only [hΦ]
        rw [indicator_of_notMem (by simpa using ht)]
  have heq : ∀ t ∈ Icc 0 b,
      ∫ r in Ioc (0 : ℝ) 1, Φ t r = ∫ s in (0 : ℝ)..t, G (t - s) s := by
    intro t ht
    have h1 : ∫ s in (0 : ℝ)..t, G (t - s) s = ∫ r in (0 : ℝ)..t, G r (t - r) := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (fun r => G r (t - r)) t
      simpa using this
    have h2 : Ioc (0 : ℝ) 1 ∩ Iic t = Ioc 0 t := by
      rw [Ioc_inter_Iic, min_eq_right (ht.2.trans hb1.le)]
    simp only [hΦ]
    rw [h1, setIntegral_indicator measurableSet_Iic, h2, intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have h3 : p (t - r) = t - r := by
      simp only [hp]
      rw [min_eq_left (by linarith [hr.1, ht.2]), max_eq_right (by linarith [hr.2])]
    simp only [h3]
  refine (hcont.continuousWithinAt (s := Ico 0 1)).congr_of_eventuallyEq ?_
    (heq t₀ ⟨ht₀.1, hb0.le⟩).symm
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hb0)] with t ht htb
  exact (heq t ⟨ht.1, le_of_lt htb⟩).symm

/-- A strongly continuous family of bilinear maps with a singular bound, along a continuous path,
is jointly continuous. -/
theorem abstractGlue_bilin_continuousOn {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : ℝ} {B : ℝ → Y →L[ℝ] Y →L[ℝ] X}
    (hBc : ∀ y y', ContinuousOn (fun t => B t y y') (Ioc 0 1))
    (hB : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y y', ‖B t y y'‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖)
    {v : ℝ → Y} (hv : ContinuousOn v (Ico 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ => B p.1 (v p.2) (v p.2)) (Ioc 0 1 ×ˢ Ico 0 1) := by
  rintro ⟨r₀, s₀⟩ ⟨hr₀, hs₀⟩
  set l := 𝓝[Ioc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1] (r₀, s₀) with hl
  have hf : Tendsto (fun p : ℝ × ℝ => p.1) l (𝓝[Ioc 0 1] r₀) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with p hp using hp.1⟩
  have hg : Tendsto (fun p : ℝ × ℝ => p.2) l (𝓝[Ico 0 1] s₀) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with p hp using hp.2⟩
  have hv' : Tendsto (fun p : ℝ × ℝ => v p.2) l (𝓝 (v s₀)) := (hv s₀ hs₀).tendsto.comp hg
  have h1 : Tendsto (fun p : ℝ × ℝ => B p.1 (v s₀) (v s₀)) l (𝓝 (B r₀ (v s₀) (v s₀))) :=
    ((hBc (v s₀) (v s₀)) r₀ hr₀).tendsto.comp hf
  have hw : Tendsto (fun p : ℝ × ℝ => C * p.1 ^ (-(3 / 4) : ℝ)) l
      (𝓝 (C * r₀ ^ (-(3 / 4) : ℝ))) :=
    (((Real.continuousAt_rpow_const r₀ (-(3 / 4)) (Or.inl hr₀.1.ne')).tendsto.mono_left
      nhdsWithin_le_nhds).comp hf).const_mul C
  have hd : Tendsto (fun p : ℝ × ℝ => ‖v p.2 - v s₀‖) l (𝓝 0) := by
    simpa using (hv'.sub_const (v s₀)).norm
  have h2 : Tendsto (fun p : ℝ × ℝ => B p.1 (v p.2) (v p.2) - B p.1 (v s₀) (v s₀)) l
      (𝓝 0) := by
    have hb : Tendsto (fun p : ℝ × ℝ => C * p.1 ^ (-(3 / 4) : ℝ) * ‖v p.2 - v s₀‖ * ‖v p.2‖
        + C * p.1 ^ (-(3 / 4) : ℝ) * ‖v s₀‖ * ‖v p.2 - v s₀‖) l (𝓝 0) := by
      have := ((hw.mul hd).mul hv'.norm).add ((hw.mul_const ‖v s₀‖).mul hd)
      simpa using this
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [self_mem_nhdsWithin] with p hp
    have e : B p.1 (v p.2) (v p.2) - B p.1 (v s₀) (v s₀)
        = B p.1 (v p.2 - v s₀) (v p.2) + B p.1 (v s₀) (v p.2 - v s₀) := by
      rw [map_sub (B p.1), map_sub (B p.1 (v s₀)), sub_apply]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hB _ hp.1 _ _) (hB _ hp.1 _ _))
  have h3 := h2.add h1
  simpa [ContinuousWithinAt] using h3

end Joint

end ClosedNS
