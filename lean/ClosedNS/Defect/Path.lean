-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Energy
public import ClosedNS.Defect.Time
public import ClosedNS.Defect.Weak

/-!
# The path in the energy space

A smooth family of solenoidal fields in a chart gives a continuous path in `V`, and its time
derivative in `H` is given by the time derivative of the family.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- A function on `I × ball` that vanishes off a smaller closed ball is continuous on `I × E`. -/
theorem defect_cont_extend {F : Type*} [NormedAddCommGroup F] {f : ℝ × E → F} {I : Set ℝ}
    {r ρ : ℝ} (hr : r < ρ) (hf : ContinuousOn f (I ×ˢ ball (0 : E) ρ))
    (h0 : ∀ z ∈ I ×ˢ (univ : Set E), z.2 ∉ closedBall (0 : E) r → f z = 0) :
    ContinuousOn f (I ×ˢ (univ : Set E)) := by
  intro z hz
  by_cases hz2 : z.2 ∈ closedBall (0 : E) r
  · have hzb : z.2 ∈ ball (0 : E) ρ := closedBall_subset_ball hr hz2
    refine (hf z ⟨hz.1, hzb⟩).mono_of_mem_nhdsWithin ?_
    have h1 : (univ : Set ℝ) ×ˢ ball (0 : E) ρ ∈ 𝓝 z :=
      (isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, hzb⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with x hx hx'
      using ⟨hx'.1, hx.2⟩
  · have h1 : {x : ℝ × E | x.2 ∉ closedBall (0 : E) r} ∈ 𝓝 z :=
      (isClosed_closedBall.isOpen_compl.preimage continuous_snd).mem_nhds hz2
    refine (continuousWithinAt_const (b := (0 : F))).congr_of_eventuallyEq ?_ (h0 z hz hz2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with x hx hx'
      using h0 x hx' hx

/-- The derivative in space of a function that is jointly smooth on an open set. -/
theorem defect_cont_partial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F}
    {ρ : ℝ} (hf : ContDiffOn ℝ ∞ (fun z : ℝ × E => f z.1 z.2) (Iio 1 ×ˢ ball (0 : E) ρ)) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ (f z.1) z.2) (Iio 1 ×ˢ ball (0 : E) ρ) := by
  have ho : IsOpen (Iio (1 : ℝ) ×ˢ ball (0 : E) ρ) := isOpen_Iio.prod isOpen_ball
  have h1 := (hf.fderiv_of_isOpen (m := ∞) ho (by simp)).continuousOn
  have h2 : ContinuousOn (fun z : ℝ × E => (fderiv ℝ (fun z : ℝ × E => f z.1 z.2) z).comp
      (ContinuousLinearMap.inr ℝ ℝ E)) (Iio 1 ×ˢ ball (0 : E) ρ) := h1.clm_comp continuousOn_const
  refine h2.congr fun z hz => ?_
  have h3 : HasFDerivAt (fun z : ℝ × E => f z.1 z.2)
      (fderiv ℝ (fun z : ℝ × E => f z.1 z.2) z) (z.1, z.2) :=
    ((hf.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  exact (h3.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv

variable {r ρ κ : ℝ} {a : ℝ → E → E} {W : E → E →L[ℝ] E} {m : E → ℝ}

/-- The integral of a function that vanishes off a smaller ball depends continuously on time. -/
theorem defect_cont_integral {I : Set ℝ} (hr : r < ρ) {f : ℝ → E → ℝ}
    (hf : ContinuousOn (fun z : ℝ × E => f z.1 z.2) (I ×ˢ ball (0 : E) ρ))
    (h0 : ∀ s ∈ I, ∀ y ∉ closedBall (0 : E) r, f s y = 0) :
    ContinuousOn (fun s => ∫ y in ball (0 : E) ρ, f s y) I := by
  have h1 := defect_cont_extend hr hf fun z hz hz2 => h0 z.1 hz.1 z.2 hz2
  have h2 := continuousOn_integral_of_compact_support (μ := (volume : Measure E))
    (isCompact_closedBall (0 : E) r) h1 fun s y hs hy => h0 s hs y hy
  refine h2.congr fun s hs => ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
    h0 s hs y fun hy' => hy (closedBall_subset_ball hr hy')

theorem defect_joint_mat (hW : defect_Metric ρ κ W m) (ha : defect_Family r a) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => W z.2 (a z.1 z.2)) (Iio 1 ×ˢ ball (0 : E) ρ) :=
  (hW.smooth_W.comp (s := Iio (1 : ℝ) ×ˢ ball (0 : E) ρ) contDiff_snd.contDiffOn
    fun _ hz => hz.2).clm_apply
    (ha.smooth.mono (prod_mono Subset.rfl (subset_univ _)))

/-- The energy of the difference of the field at two times tends to zero. -/
theorem defect_energy_cont (hW : defect_Metric ρ κ W m) (hr : r < ρ) (ha : defect_Family r a)
    (lam : ℝ) {s₀ : ℝ} (hs₀ : s₀ < 1) : ContinuousOn (fun s =>
      (∫ y in ball (0 : E) ρ, ⟪W y (Flat.curl (fun x => W x (a s x - a s₀ x)) y),
          Flat.curl (fun x => W x (a s x - a s₀ x)) y⟫_ℝ)
        + lam * ∫ y in ball (0 : E) ρ, ⟪W y (a s y - a s₀ y), a s y - a s₀ y⟫_ℝ) (Iio 1) := by
  have hb : ContDiffOn ℝ ∞ (fun z : ℝ × E => a z.1 z.2 - a s₀ z.2) (Iio 1 ×ˢ univ) :=
    ha.smooth.sub ((ha.slice hs₀).comp contDiff_snd).contDiffOn
  have hb' := hb.mono (prod_mono (Subset.refl (Iio (1 : ℝ))) (subset_univ (ball (0 : E) ρ)))
  have hW1 : ContDiffOn ℝ ∞ (fun z : ℝ × E => W z.2) (Iio 1 ×ˢ ball (0 : E) ρ) :=
    hW.smooth_W.comp contDiff_snd.contDiffOn fun _ hz => hz.2
  have hY : ContinuousOn (fun z : ℝ × E => Flat.curl (fun x => W x (a z.1 x - a s₀ x)) z.2)
      (Iio 1 ×ˢ ball (0 : E) ρ) :=
    Flat.pulse_curlL.continuous.comp_continuousOn
      (defect_cont_partial (f := fun s x => W x (a s x - a s₀ x)) (hW1.clm_apply hb'))
  have hzero : ∀ s ∈ Iio (1 : ℝ), ∀ y ∉ closedBall (0 : E) r, a s y - a s₀ y = 0 :=
    fun s hs y hy => by rw [ha.off s hs y hy, ha.off s₀ hs₀ y hy, sub_zero]
  refine ContinuousOn.add ?_ (continuousOn_const.mul ?_)
  · refine defect_cont_integral hr (ContinuousOn.inner (𝕜 := ℝ)
      (hW1.continuousOn.clm_apply hY) hY) fun s hs y hy => ?_
    have : Flat.curl (fun x => W x (a s x - a s₀ x)) y = 0 := defect_curl_zero fun hy' =>
      hy (defect_tsupport_le (f := fun x => W x (a s x - a s₀ x)) isClosed_closedBall
        (fun z hz => by simp only [hzero s hs z hz, map_zero]) hy')
    rw [this, inner_zero_right]
  · refine defect_cont_integral hr (ContinuousOn.inner (𝕜 := ℝ)
      (hW1.continuousOn.clm_apply hb'.continuousOn) hb'.continuousOn) fun s hs y hy => ?_
    rw [hzero s hs y hy, inner_zero_right]

/-- The fundamental theorem of calculus for the pairing with a field in the ball. -/
theorem defect_pairing_deriv (hW : defect_Metric ρ κ W m) (hr : r < ρ) (ha : defect_Family r a)
    {ph : E → E} (hph : ContinuousOn ph (ball 0 ρ)) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (∫ y in ball (0 : E) ρ, ⟪W y (a s y), ph y⟫_ℝ) - ∫ y in ball (0 : E) ρ, ⟪W y (a 0 y), ph y⟫_ℝ
      = ∫ σ in (0 : ℝ)..s, ∫ y in ball (0 : E) ρ,
          ⟪W y (deriv (fun t => a t y) σ), ph y⟫_ℝ := by
  have hsub : Icc 0 s ⊆ Iio (1 : ℝ) := fun x hx => hx.2.trans_lt hs.2
  set K : Set E := closedBall 0 r with hK
  have hKρ : K ⊆ ball 0 ρ := closedBall_subset_ball hr
  have hKc : IsCompact K := isCompact_closedBall _ _
  -- the integrals run over the compact set `K`
  have hred : ∀ f : E → E, (∀ y ∉ K, f y = 0) → ∫ y in ball (0 : E) ρ, ⟪W y (f y), ph y⟫_ℝ
      = ∫ y in K, ⟪W y (f y), ph y⟫_ℝ := fun f hf =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hKρ fun y hy => by
      rw [hf y hy.2, map_zero, inner_zero_left]
  have hda : ContinuousOn (fun z : ℝ × E => deriv (fun t => a t z.2) z.1) (Iio 1 ×ˢ univ) :=
    ha.deriv_smooth.continuousOn
  have hWK : ContinuousOn W K := hW.smooth_W.continuousOn.mono hKρ
  have hphK : ContinuousOn ph K := hph.mono hKρ
  have hjoint : ContinuousOn (fun z : ℝ × E => ⟪W z.2 (deriv (fun t => a t z.2) z.1), ph z.2⟫_ℝ)
      (Icc 0 s ×ˢ K) :=
    ContinuousOn.inner (𝕜 := ℝ)
      ((hWK.comp (s := Icc 0 s ×ˢ K) continuousOn_snd fun _ hz => hz.2).clm_apply
        (hda.mono (prod_mono hsub (subset_univ _))))
      (hphK.comp (s := Icc 0 s ×ˢ K) continuousOn_snd fun _ hz => hz.2)
  have hint : Integrable (Function.uncurry fun (σ : ℝ) (y : E) =>
      ⟪W y (deriv (fun t => a t y) σ), ph y⟫_ℝ)
      ((volume.restrict (uIoc 0 s)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine IntegrableOn.mono_set (hjoint.integrableOn_compact (isCompact_Icc.prod hKc))
      (prod_mono ?_ Subset.rfl)
    rw [uIoc_of_le hs.1]
    exact Ioc_subset_Icc_self
  have hslice : ∀ t < 1, IntegrableOn (fun y => ⟪W y (a t y), ph y⟫_ℝ) K := fun t ht =>
    (ContinuousOn.inner (𝕜 := ℝ) (hWK.clm_apply (ha.slice ht).continuous.continuousOn)
      hphK).integrableOn_compact hKc
  have h01 : (0 : ℝ) < 1 := one_pos
  rw [hred _ (ha.off s hs.2), hred _ (ha.off 0 h01), ← integral_sub (hslice s hs.2) (hslice 0 h01)]
  have hr2 : ∀ σ ∈ uIcc 0 s, ∫ y in ball (0 : E) ρ, ⟪W y (deriv (fun t => a t y) σ), ph y⟫_ℝ
      = ∫ y in K, ⟪W y (deriv (fun t => a t y) σ), ph y⟫_ℝ := fun σ hσ => by
    rw [uIcc_of_le hs.1] at hσ
    exact hred _ fun y hy => ha.deriv_off (hsub hσ) hy
  rw [intervalIntegral.integral_congr hr2, intervalIntegral_integral_swap hint]
  refine setIntegral_congr_fun hKc.measurableSet fun y hy => ?_
  -- the fundamental theorem of calculus at one point
  have hd : ∀ σ ∈ uIcc 0 s, HasDerivAt (fun t => ⟪W y (a t y), ph y⟫_ℝ)
      ⟪W y (deriv (fun t => a t y) σ), ph y⟫_ℝ σ := fun σ hσ => by
    rw [uIcc_of_le hs.1] at hσ
    have h1 := (W y).hasFDerivAt.comp_hasDerivAt σ (ha.hasDerivAt (hsub hσ) y)
    have h2 := h1.inner ℝ (hasDerivAt_const σ (ph y))
    simpa using h2
  have hc : IntervalIntegrable (fun σ => ⟪W y (deriv (fun t => a t y) σ), ph y⟫_ℝ)
      volume 0 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs.1]
    exact hjoint.comp (f := fun σ : ℝ => (σ, y)) (by fun_prop) fun σ hσ => ⟨hσ, hy⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc).symm

end ClosedNS
