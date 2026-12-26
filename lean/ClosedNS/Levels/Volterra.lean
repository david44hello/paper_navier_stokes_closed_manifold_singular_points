-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.Evolution

/-!
# Linear integral equations with a singular kernel

A Gronwall bound for the kernel `t^(-3/4)`, continuity of time integrals on `[0,b)` and the
solution of a linear integral equation in the space of continuous paths.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace ClosedNS

open Flat

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

omit [CompleteSpace X] in
/-- Gronwall's inequality for the kernel `t^(-3/4)`. The constant depends only on the size of the
kernel and on the length of the time interval. -/
theorem levels_gronwall (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (M β : ℝ)
    (hM : 0 ≤ M) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (τ c : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → X), τ ≤ β → 0 ≤ c →
      ContinuousOn φ (Icc 0 τ) → (∀ t ∈ Icc 0 τ, 0 ≤ φ t) →
      (∀ t ∈ Icc 0 τ, φ t ≤ c + ‖∫ s in (0 : ℝ)..t, f t s‖) →
      (∀ t ∈ Icc 0 τ, ∀ s ∈ Ico 0 t, ‖f t s‖ ≤ M * (t - s) ^ (-(3 / 4) : ℝ) * φ s) →
      ∀ t ∈ Icc 0 τ, φ t ≤ A * c := by
  obtain ⟨l, hl, hsmall⟩ := evolution_exists_rate (2 * M)
  set I : ℝ := ∫ r in Ioi (0 : ℝ), r ^ (-(3 / 4) : ℝ) * Real.exp (-(l * r)) with hI
  refine ⟨2 * Real.exp (l * β), by positivity, ?_⟩
  intro τ c φ f hτβ hc hφ hφ0 hle hf t ht
  have hτ : 0 ≤ τ := ht.1.trans ht.2
  have hwc : ContinuousOn (fun t => Real.exp (-(l * t)) * φ t) (Icc 0 τ) :=
    ContinuousOn.mul (by fun_prop) hφ
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hτ⟩⟩ hwc
  have hmax' : ∀ s ∈ Icc 0 τ, φ s ≤ Real.exp (-(l * (t₀ - s))) * φ t₀ := by
    intro s hs
    have h1 : Real.exp (-(l * s)) * φ s ≤ Real.exp (-(l * t₀)) * φ t₀ := hmax hs
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (l * s)).le
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add] at h2
    simpa [show l * s + -(l * t₀) = -(l * (t₀ - s)) by ring] using h2
  have hφt := hφ0 t₀ ht₀
  have hint := evolution_gamma_integrable hl
  have hbound : ‖∫ s in (0 : ℝ)..t₀, f t₀ s‖ ≤ M * φ t₀ * I := by
    rw [hI, ← integral_const_mul]
    refine evolution_norm_integral_le ht₀.1 (hint.const_mul _) (fun r hr => by positivity) ?_
    intro s hs
    have hsT : s ∈ Icc 0 τ := ⟨hs.1, hs.2.le.trans ht₀.2⟩
    have hts : 0 < t₀ - s := by linarith [hs.2]
    refine (hf t₀ ht₀ s hs).trans ?_
    refine (mul_le_mul_of_nonneg_left (hmax' s hsT) (by positivity)).trans_eq ?_
    ring
  have h2c : φ t₀ ≤ 2 * c := by
    have h1 := hle t₀ ht₀
    nlinarith
  calc φ t ≤ Real.exp (-(l * (t₀ - t))) * φ t₀ := hmax' t ht
    _ ≤ Real.exp (l * β) * (2 * c) := by
        refine mul_le_mul ?_ h2c hφt (Real.exp_pos _).le
        refine Real.exp_le_exp.2 ?_
        nlinarith [ht.2, ht₀.1, mul_nonneg hl.le ht₀.1]
    _ = _ := by ring

/-- The time integral is well defined and continuous on `[0,b)`. -/
theorem levels_convolution {a C b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 < b)
    {K : ℝ → Z →L[ℝ] X} (hK : ∀ t ∈ Ioc 0 b, ‖K t‖ ≤ C * t ^ (-a))
    (hKc : ∀ z, ContinuousOn (fun t => K t z) (Ioc 0 b)) {F : ℝ → Z}
    (hF : ContinuousOn F (Ico 0 b)) :
    (∀ t ∈ Ico 0 b, IntervalIntegrable (fun s => K (t - s) (F s)) volume 0 t) ∧
      ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, K (t - s) (F s)) (Ico 0 b) := by
  have hmaps : MapsTo (fun r : ℝ => b * r) (Ioc 0 1) (Ioc 0 b) := fun r hr =>
    ⟨mul_pos hb hr.1, by nlinarith [hr.2]⟩
  have hmaps' : MapsTo (fun r : ℝ => b * r) (Ico 0 1) (Ico 0 b) := fun r hr =>
    ⟨mul_nonneg hb.le hr.1, by nlinarith [hr.2]⟩
  obtain ⟨h1, h2⟩ := convolution_continuousOn (a := a) (C := C * b ^ (-a)) ha ha1
    (K := fun r => K (b * r)) (F := fun s => F (b * s))
    (fun r hr => by
      refine (hK _ (hmaps hr)).trans_eq ?_
      rw [Real.mul_rpow hb.le hr.1.le]
      ring)
    (fun z => (hKc z).comp (by fun_prop) hmaps) (hF.comp (by fun_prop) hmaps')
  have hdiv : MapsTo (fun t : ℝ => t / b) (Ico 0 b) (Ico 0 1) := fun t ht =>
    ⟨div_nonneg ht.1 hb.le, (div_lt_one hb).2 ht.2⟩
  have hform : ∀ t s : ℝ, b * (t / b - s) = t - b * s := fun t s => by field_simp
  constructor
  · intro t ht
    have h3 := h1 _ (hdiv ht)
    simp only [hform] at h3
    have h4 := (IntervalIntegrable.comp_mul_left_iff (f := fun s => K (t - s) (F s))
      (a := 0) (b := t) (c := b) hb.ne').1 (by simpa using h3)
    exact h4
  · refine ((h2.comp (by fun_prop) hdiv).const_smul b).congr fun t ht => ?_
    simp only [Function.comp, Pi.smul_apply, hform]
    rw [intervalIntegral.integral_comp_mul_left (fun s => K (t - s) (F s)) hb.ne', smul_smul,
      mul_inv_cancel₀ hb.ne', one_smul, mul_zero, mul_div_cancel₀ _ hb.ne']

/-- A linear integral equation with a singular kernel has a continuous solution. -/
theorem levels_volterra {C b b' : ℝ} (hC : 0 ≤ C) (hb' : 0 ≤ b') (hbb : b' < b)
    {K : ℝ → Z →L[ℝ] X} (hK : ∀ t ∈ Ioc 0 b, ‖K t‖ ≤ C * t ^ (-(3 / 4) : ℝ))
    (hKc : ∀ z, ContinuousOn (fun t => K t z) (Ioc 0 b)) {g : ℝ → X} {A : ℝ → X →L[ℝ] Z}
    (hg : ContinuousOn g (Ico 0 b)) (hA : ContinuousOn A (Ico 0 b)) :
    ∃ w : ℝ → X, ContinuousOn w (Icc 0 b') ∧ ∀ t ∈ Icc 0 b',
      w t = g t + ∫ s in (0 : ℝ)..t, K (t - s) (A s (w s)) := by
  have hb : 0 < b := hb'.trans_lt hbb
  have hsub : Icc 0 b' ⊆ Ico 0 b := fun s hs => ⟨hs.1, hs.2.trans_lt hbb⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono hsub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hb'⟩)
  obtain ⟨l, hl, hsmall⟩ := evolution_exists_rate (C * M)
  set I : ℝ := ∫ r in Ioi (0 : ℝ), r ^ (-(3 / 4) : ℝ) * Real.exp (-(l * r)) with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun r hr => by
    have : (0 : ℝ) < r := hr
    positivity
  let F : C(Icc 0 b', X) → ℝ → Z := fun ω s => A s (Real.exp (l * s) • ω (projIcc 0 b' hb' s))
  have hF : ∀ ω, ContinuousOn (F ω) (Ico 0 b) := fun ω =>
    hA.clm_apply (Continuous.continuousOn
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (l * s)).smul
        (ω.continuous.comp continuous_projIcc)))
  have hconv := fun ω => levels_convolution (by norm_num) (by norm_num) hb hK hKc (hF ω)
  let Φ : C(Icc 0 b', X) → C(Icc 0 b', X) := fun ω =>
    ⟨fun t => Real.exp (-(l * t)) • (g t + ∫ s in (0 : ℝ)..t, K (t - s) (F ω s)), by
      have h1 : ContinuousOn (fun t : ℝ => Real.exp (-(l * t)) •
          (g t + ∫ s in (0 : ℝ)..t, K (t - s) (F ω s))) (Icc 0 b') :=
        ContinuousOn.smul (by fun_prop) ((hg.add (hconv ω).2).mono hsub)
      exact h1.comp_continuous continuous_subtypeVal fun t => t.2⟩
  have hΦ : ∀ ω t, Φ ω t = Real.exp (-(l * (t : ℝ))) •
      (g t + ∫ s in (0 : ℝ)..t, K (t - s) (F ω s)) := fun _ _ => rfl
  have hk0 : 0 ≤ C * M * I := mul_nonneg (mul_nonneg hC hM0) hI0
  have hcontr : ContractingWith (C * M * I).toNNReal Φ := by
    refine ⟨by rwa [Real.toNNReal_lt_one], LipschitzWith.of_dist_le_mul fun ω η => ?_⟩
    rw [Real.coe_toNNReal _ hk0]
    rw [ContinuousMap.dist_le (mul_nonneg hk0 dist_nonneg)]
    intro t
    have ht := t.2
    have e : Φ ω t - Φ η t = ∫ s in (0 : ℝ)..t,
        Real.exp (-(l * t)) • (K (t - s) (F ω s) - K (t - s) (F η s)) := by
      rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub
        ((hconv ω).1 t (hsub ht)) ((hconv η).1 t (hsub ht))]
      rw [hΦ, hΦ, ← smul_sub]
      congr 1
      abel
    rw [dist_eq_norm, e]
    have h2 : ‖∫ s in (0 : ℝ)..t, Real.exp (-(l * t)) • (K (t - s) (F ω s) - K (t - s) (F η s))‖
        ≤ ∫ r in Ioi (0 : ℝ), C * M * dist ω η * (r ^ (-(3 / 4) : ℝ) * Real.exp (-(l * r))) := by
      refine evolution_norm_integral_le ht.1 ((evolution_gamma_integrable hl).const_mul _)
        (fun r hr => by positivity) ?_
      intro s hs
      have hts : 0 < (t : ℝ) - s := by linarith [hs.2]
      have h3 : F ω s - F η s
          = A s (Real.exp (l * s) • (ω (projIcc 0 b' hb' s) - η (projIcc 0 b' hb' s))) := by
        simp only [F]
        rw [← map_sub, ← smul_sub]
      have h4 : ‖F ω s - F η s‖ ≤ M * (Real.exp (l * s) * dist ω η) := by
        rw [h3]
        refine (A s).le_of_opNorm_le_of_le (hM s ⟨hs.1, hs.2.le.trans ht.2⟩) ?_
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← dist_eq_norm]
        gcongr
        exact ContinuousMap.dist_apply_le_dist _
      rw [← map_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h5 := (K (t - s)).le_of_opNorm_le_of_le
        (hK (t - s) ⟨hts, by linarith [hs.1, (hsub ht).2]⟩) h4
      refine (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans_eq ?_
      rw [show -(l * ((t : ℝ) - s)) = -(l * t) + l * s by ring, Real.exp_add]
      ring
    refine h2.trans_eq ?_
    rw [integral_const_mul]
    ring
  set ω := ContractingWith.fixedPoint Φ hcontr
  have hω : Φ ω = ω := hcontr.fixedPoint_isFixedPt
  refine ⟨fun t => Real.exp (l * t) • ω (projIcc 0 b' hb' t), Continuous.continuousOn
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (l * s)).smul
        (ω.continuous.comp continuous_projIcc)), fun t ht => ?_⟩
  have h1 := congrArg (fun f : C(Icc 0 b', X) => f ⟨t, ht⟩) hω
  simp only [hΦ] at h1
  simp only [projIcc_of_mem hb' ht]
  rw [← h1, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

omit [CompleteSpace X] in
/-- A bound for an integral whose integrand is singular at the right end. -/
theorem levels_small_integral {c h : ℝ} (hh : 0 ≤ h) {f : ℝ → X}
    (hf : ∀ s ∈ Ico 0 h, ‖f s‖ ≤ c * (h - s) ^ (-(3 / 4) : ℝ)) :
    ‖∫ s in (0 : ℝ)..h, f s‖ ≤ 4 * c * h ^ (1 / 4 : ℝ) := by
  have hi : IntervalIntegrable (fun r : ℝ => c * r ^ (-(3 / 4) : ℝ)) volume 0 h :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul c
  have hi' : IntervalIntegrable (fun s : ℝ => c * (h - s) ^ (-(3 / 4) : ℝ)) volume 0 h := by
    have := (hi.comp_sub_left h).symm
    simpa using this
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ h := by simp [ae_iff, measure_singleton]
  calc ‖∫ s in (0 : ℝ)..h, f s‖ ≤ ∫ s in (0 : ℝ)..h, c * (h - s) ^ (-(3 / 4) : ℝ) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hh ?_ hi'
        filter_upwards [hne] with s hs hst
        exact hf s ⟨hst.1.le, lt_of_le_of_ne hst.2 hs⟩
    _ = ∫ r in (0 : ℝ)..h, c * r ^ (-(3 / 4) : ℝ) := by
        rw [intervalIntegral.integral_comp_sub_left (fun r => c * r ^ (-(3 / 4) : ℝ)) h]
        simp
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
          show (-(3 / 4) : ℝ) + 1 = 1 / 4 by norm_num, Real.zero_rpow (by norm_num)]
        ring

omit [CompleteSpace X] in
/-- A bound for an integral whose integrand is singular at the left end. -/
theorem levels_norm_integral_le {t : ℝ} (ht : 0 ≤ t) {f : ℝ → X} {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioi 0)) (h0 : ∀ r, 0 < r → 0 ≤ φ r)
    (h : ∀ s ∈ Ioc 0 t, ‖f s‖ ≤ φ s) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ ∫ r in Ioi (0 : ℝ), φ r := by
  have h1 : ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, f (t - s) := by
    rw [intervalIntegral.integral_comp_sub_left f t]
    simp
  rw [h1]
  exact evolution_norm_integral_le ht hφ h0 fun s hs =>
    h _ ⟨by linarith [hs.2], by linarith [hs.1]⟩

omit [CompleteSpace X] [CompleteSpace Z] in
/-- The integrand of a time integral is continuous before the final time. -/
theorem levels_kernel_continuousOn {a c t : ℝ} {K : ℝ → Z →L[ℝ] X}
    (hK : ∀ r, 0 < r → ‖K r‖ ≤ c * r ^ (-a))
    (hKc : ∀ z, ContinuousOn (fun r => K r z) (Ioi 0)) {z : ℝ → Z}
    (hz : ContinuousOn z (Icc 0 t)) : ContinuousOn (fun s => K (t - s) (z s)) (Ico 0 t) := by
  intro s₀ hs₀
  have hpos : 0 < t - s₀ := by linarith [hs₀.2]
  have hz' := hz.mono (Ico_subset_Icc_self : Ico 0 t ⊆ Icc 0 t)
  have h1 : Tendsto (fun s => K (t - s) (z s₀)) (𝓝[Ico 0 t] s₀) (𝓝 (K (t - s₀) (z s₀))) := by
    have h2 : ContinuousOn (fun s => K (t - s) (z s₀)) (Ico 0 t) :=
      (hKc (z s₀)).comp (by fun_prop) fun s hs => by
        have := hs.2
        simp only [mem_Ioi]
        linarith
    exact h2 s₀ hs₀
  have h2 : Tendsto (fun s => K (t - s) (z s - z s₀)) (𝓝[Ico 0 t] s₀) (𝓝 0) := by
    have hrp : Tendsto (fun s : ℝ => c * (t - s) ^ (-a)) (𝓝[Ico 0 t] s₀)
        (𝓝 (c * (t - s₀) ^ (-a))) := by
      have h3 : ContinuousAt (fun s : ℝ => (t - s) ^ (-a)) s₀ :=
        (by fun_prop : ContinuousAt (fun s : ℝ => t - s) s₀).rpow_const (Or.inl hpos.ne')
      exact (h3.tendsto.mono_left nhdsWithin_le_nhds).const_mul c
    have hzz : Tendsto (fun s => ‖z s - z s₀‖) (𝓝[Ico 0 t] s₀) (𝓝 0) := by
      have := ((hz' s₀ hs₀).tendsto.sub_const (z s₀)).norm
      simpa using this
    have hprod := hrp.mul hzz
    rw [mul_zero] at hprod
    refine squeeze_zero_norm' ?_ hprod
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (K (t - s)).le_of_opNorm_le (hK _ (by linarith [hs.2])) _
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr fun s => ?_
  rw [← map_add, sub_add_cancel]

omit [CompleteSpace X] [CompleteSpace Z] in
/-- Integrability from a bound of the integrand that is better than the bound of the kernel. -/
theorem levels_kernel_integrable {a c M t : ℝ} (ht : 0 ≤ t) {K : ℝ → Z →L[ℝ] X}
    (hK : ∀ r, 0 < r → ‖K r‖ ≤ c * r ^ (-a))
    (hKc : ∀ z, ContinuousOn (fun r => K r z) (Ioi 0)) {z : ℝ → Z}
    (hz : ContinuousOn z (Icc 0 t))
    (hM : ∀ s ∈ Ico 0 t, ‖K (t - s) (z s)‖ ≤ M * (t - s) ^ (-(3 / 4) : ℝ)) :
    IntervalIntegrable (fun s => K (t - s) (z s)) volume 0 t := by
  have hi : IntervalIntegrable (fun s : ℝ => M * (t - s) ^ (-(3 / 4) : ℝ)) volume 0 t := by
    have h1 : IntervalIntegrable (fun r : ℝ => M * r ^ (-(3 / 4) : ℝ)) volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul M
    have := (h1.comp_sub_left t).symm
    simpa using this
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht, integrableOn_Ioc_iff_integrableOn_Ioo]
    at hi ⊢
  refine Integrable.mono' hi ?_ ?_
  · exact ((levels_kernel_continuousOn hK hKc hz).mono Ioo_subset_Ico_self).aestronglyMeasurable
      measurableSet_Ioo
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs =>
      hM s ⟨hs.1.le, hs.2⟩)

end ClosedNS
