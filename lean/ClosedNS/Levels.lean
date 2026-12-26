-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Levels.Motion

/-!
# Regularity on the scale of powers of a positive operator

A solution of the abstract integral equation whose initial value lies in the range of every
power of `J` stays in all these ranges, and it is smooth in time there.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a positive self-adjoint operator `L ≥ 1` the operator `J` is `L^(-1/2)`, and
`T t = e^{-tL}`, `N t = L^(1/2) e^{-tL}`, `D t = L e^{-tL}`. -/
structure IsRootFlow (J : H →L[ℝ] H) (T N D : ℝ → H →L[ℝ] H) : Prop where
  J_symm : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ
  J_pos : ∀ x, 0 ≤ ⟪J x, x⟫_ℝ
  J_injective : Function.Injective J
  J_norm : ‖J‖ ≤ 1
  T_zero : T 0 = 1
  T_add : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s ∘L T t
  T_norm : ∀ t, 0 ≤ t → ‖T t‖ ≤ 1
  T_cont : ∀ x, ContinuousOn (fun t => T t x) (Ici 0)
  T_comm : ∀ t, 0 ≤ t → T t ∘L J = J ∘L T t
  N_left : ∀ t, 0 < t → J ∘L N t = T t
  N_right : ∀ t, 0 < t → N t ∘L J = T t
  N_norm : ∀ t, 0 < t → ‖N t‖ ≤ t ^ (-(1 / 2) : ℝ)
  N_cont : ∀ x, ContinuousOn (fun t => N t x) (Ioi 0)
  D_left : ∀ t, 0 < t → J ∘L D t = N t
  D_right : ∀ t, 0 < t → D t ∘L J = N t
  D_norm : ∀ t, 0 < t → ‖D t‖ ≤ t⁻¹
  D_cont : ∀ x, ContinuousOn (fun t => D t x) (Ioi 0)
  /-- `T t x` is differentiable for `x` in the range of `J²`, with derivative `- L T t x` -/
  T_deriv : ∀ x, ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => T s (J (J x))) (-(T t x)) (Ici 0) t

/-! ### Algebra of the operator families -/

section Algebra

variable {J : H →L[ℝ] H} {T N D : ℝ → H →L[ℝ] H}

omit [CompleteSpace H] in
theorem levels_pow_succ (m : ℕ) (x : H) : (J ^ (m + 1)) x = J ((J ^ m) x) := by
  rw [pow_succ']
  rfl

omit [CompleteSpace H] in
theorem levels_pow_succ' (m : ℕ) (x : H) : (J ^ (m + 1)) x = (J ^ m) (J x) := by
  rw [pow_succ]
  rfl

omit [CompleteSpace H] in
theorem levels_pow_comm {A : H →L[ℝ] H} (hA : ∀ x, A (J x) = J (A x)) (m : ℕ) (x : H) :
    A ((J ^ m) x) = (J ^ m) (A x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [levels_pow_succ, hA, ih, levels_pow_succ]

variable (hF : IsRootFlow J T N D)
include hF

omit [CompleteSpace H] in
theorem levels_pow_injective (m : ℕ) : Function.Injective (J ^ m) := by
  induction m with
  | zero => exact fun x y h => h
  | succ m ih =>
    intro x y h
    rw [levels_pow_succ, levels_pow_succ] at h
    exact ih (hF.J_injective h)

omit [CompleteSpace H] in
theorem levels_JD {t : ℝ} (ht : 0 < t) (x : H) : J (D t x) = N t x :=
  DFunLike.congr_fun (hF.D_left t ht) x

omit [CompleteSpace H] in
theorem levels_DJ {t : ℝ} (ht : 0 < t) (x : H) : D t (J x) = N t x :=
  DFunLike.congr_fun (hF.D_right t ht) x

omit [CompleteSpace H] in
theorem levels_JN {t : ℝ} (ht : 0 < t) (x : H) : J (N t x) = T t x :=
  DFunLike.congr_fun (hF.N_left t ht) x

omit [CompleteSpace H] in
theorem levels_NJ {t : ℝ} (ht : 0 < t) (x : H) : N t (J x) = T t x :=
  DFunLike.congr_fun (hF.N_right t ht) x

omit [CompleteSpace H] in
theorem levels_TJ {t : ℝ} (ht : 0 ≤ t) (x : H) : T t (J x) = J (T t x) :=
  DFunLike.congr_fun (hF.T_comm t ht) x

omit [CompleteSpace H] in
theorem levels_flow : levels_Flow J T D where
  J_symm := hF.J_symm
  J_injective := hF.J_injective
  T_zero := hF.T_zero
  T_add := fun s t hs ht x => DFunLike.congr_fun (hF.T_add s t hs ht) x
  T_norm := hF.T_norm
  T_cont := hF.T_cont
  T_comm := fun t ht x => levels_TJ hF ht x
  D_eq := fun t ht x => by rw [levels_JD hF ht, levels_JN hF ht]
  D_norm := hF.D_norm
  D_cont := hF.D_cont
  T_deriv := hF.T_deriv

end Algebra

/-! ### The quadratic source -/

section Quadratic

variable {J : H →L[ℝ] H} {T N D : ℝ → H →L[ℝ] H} {Q B : H →L[ℝ] H →L[ℝ] H} {Z : H →L[ℝ] H}
  {C b : ℝ} {x : ℝ → H} (hF : IsRootFlow J T N D)
  (hQ : ∀ t, 0 < t → ∀ x y, ‖D t (Q x y)‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖x‖ * ‖y‖)
include hF hQ

omit [CompleteSpace H] in
theorem levels_quadratic_source : levels_IsSource D fun u => Q u u + J (Z u) := by
  refine ⟨by simp, by fun_prop, fun β M => ?_⟩
  refine ⟨|C| * (2 * max M 0) + ‖Z‖ * (max β 0) ^ (1 / 4 : ℝ), by positivity, ?_⟩
  intro r hr u v hu hv
  have hr0 : 0 < r := hr.1
  have h0 : 0 < r ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hu' := hu.trans (le_max_left M 0)
  have hv' := hv.trans (le_max_left M 0)
  have hM : 0 ≤ max M 0 := le_max_right _ _
  have e : D r (Q u u + J (Z u) - (Q v v + J (Z v)))
      = D r (Q (u - v) u) + D r (Q v (u - v)) + N r (Z (u - v)) := by
    rw [← levels_DJ hF hr0, ← map_add, ← map_add]
    congr 1
    simp only [map_sub, sub_apply]
    abel
  have h1 : ‖D r (Q (u - v) u)‖ ≤ |C| * max M 0 * r ^ (-(3 / 4) : ℝ) * ‖u - v‖ := by
    calc _ ≤ _ := hQ r hr0 _ _
      _ ≤ |C| * r ^ (-(3 / 4) : ℝ) * ‖u - v‖ * max M 0 := by
          gcongr
          exact le_abs_self C
      _ = _ := by ring
  have h2 : ‖D r (Q v (u - v))‖ ≤ |C| * max M 0 * r ^ (-(3 / 4) : ℝ) * ‖u - v‖ := by
    calc _ ≤ _ := hQ r hr0 _ _
      _ ≤ |C| * r ^ (-(3 / 4) : ℝ) * max M 0 * ‖u - v‖ := by
          gcongr
          exact le_abs_self C
      _ = _ := by ring
  have h3 : ‖N r (Z (u - v))‖
      ≤ ‖Z‖ * (max β 0) ^ (1 / 4 : ℝ) * r ^ (-(3 / 4) : ℝ) * ‖u - v‖ := by
    have h4 : r ^ (-(1 / 2) : ℝ) ≤ (max β 0) ^ (1 / 4 : ℝ) * r ^ (-(3 / 4) : ℝ) := by
      rw [show (-(1 / 2) : ℝ) = 1 / 4 + -(3 / 4) by norm_num, Real.rpow_add hr0]
      gcongr
      exact hr.2.trans (le_max_left _ _)
    calc _ ≤ r ^ (-(1 / 2) : ℝ) * (‖Z‖ * ‖u - v‖) :=
          (N r).le_of_opNorm_le_of_le (hF.N_norm r hr0) (Z.le_opNorm _)
      _ ≤ (max β 0) ^ (1 / 4 : ℝ) * r ^ (-(3 / 4) : ℝ) * (‖Z‖ * ‖u - v‖) := by gcongr
      _ = _ := by ring
  rw [e]
  calc _ ≤ _ := norm_add₃_le
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- For large `μ` the equation `d + μ J² d = Q x d` has only the zero solution. -/
theorem levels_elliptic_unique (x : H) :
    ∃ μ₀ : ℝ, ∀ μ, μ₀ ≤ μ → ∀ d, d + μ • J (J d) = Q x d → d = 0 := by
  set c := |C| * ‖x‖ with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨l, hl, hsmall⟩ := Flat.evolution_exists_rate (2 * c)
  set I : ℝ := ∫ r in Ioi (0 : ℝ), r ^ (-(3 / 4) : ℝ) * Real.exp (-(l * r)) with hI
  refine ⟨max l 1, fun μ hμ d hd => ?_⟩
  have hbd : ∀ s, 0 < s → ‖D s (Q x d)‖ ≤ c * ‖d‖ * s ^ (-(3 / 4) : ℝ) := by
    intro s hs
    have h0 : 0 < s ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos hs _
    calc _ ≤ _ := hQ s hs _ _
      _ ≤ |C| * s ^ (-(3 / 4) : ℝ) * ‖x‖ * ‖d‖ := by
          gcongr
          exact le_abs_self C
      _ = _ := by rw [hc]; ring
  have hint : IntervalIntegrable (fun s => D s (Q x d)) volume 0 1 := by
    have h1 := levels_kernel_integrable (a := 1) (c := 1) (M := c * ‖d‖) zero_le_one
      (fun r hr => by rw [one_mul, Real.rpow_neg_one]; exact hF.D_norm r hr) hF.D_cont
      (z := fun _ => Q x d) continuousOn_const fun s hs => hbd (1 - s) (by linarith [hs.2])
    have := (h1.comp_sub_left 1).symm
    simpa using this
  have h1 := levels_duhamel (levels_flow hF) zero_le_one hd hint
  have h2 : ‖∫ s in (0 : ℝ)..1, Real.exp (-(μ * s)) • D s (Q x d)‖ ≤ c * ‖d‖ * I := by
    rw [hI, ← integral_const_mul]
    refine levels_norm_integral_le zero_le_one
      ((Flat.evolution_gamma_integrable hl).const_mul _) (fun r hr => by positivity) ?_
    intro s hs
    have hs0 : 0 < s := hs.1
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h3 : Real.exp (-(μ * s)) ≤ Real.exp (-(l * s)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hμ) hs0.le
    calc _ ≤ Real.exp (-(l * s)) * (c * ‖d‖ * s ^ (-(3 / 4) : ℝ)) :=
          mul_le_mul h3 (hbd s hs0) (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  have h3 : ‖Real.exp (-(μ * 1)) • T 1 d‖ ≤ 1 / 2 * ‖d‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul ?_ (levels_T_norm (levels_flow hF) zero_le_one d) (norm_nonneg _)
      (by norm_num)
    have h4 : (2 : ℝ) ≤ Real.exp μ := by
      have := Real.add_one_le_exp μ
      linarith [(le_max_right l 1).trans hμ]
    rw [mul_one, Real.exp_neg, one_div]
    exact inv_anti₀ two_pos h4
  have h4 : ‖d‖ ≤ 1 / 2 * ‖d‖ + c * ‖d‖ * I := by
    nth_rewrite 1 [h1]
    exact (norm_add_le _ _).trans (add_le_add h3 h2)
  by_contra hne
  have h5 : 0 < ‖d‖ := norm_pos_iff.2 hne
  nlinarith

variable (hQB : ∀ x y, Q x (J y) = J (B x y))
  (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * (‖J y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ)))
include hQB hB

/-- A solution of the stationary equation lies in the range of `J`. -/
theorem levels_elliptic {x g : H} (hg : J (J g) = x - (Q x x + J (Z x))) :
    ∃ y, x = J y ∧ y = J g + Z x + B x y := by
  obtain ⟨μ₁, h1⟩ := levels_perturbed hF.J_symm (S := B x) (hB x)
  obtain ⟨μ₂, h2⟩ := levels_elliptic_unique hF hQ x
  obtain ⟨y, hy⟩ := h1 (max μ₁ μ₂) (le_max_left _ _) (J g + Z x + max μ₁ μ₂ • J x)
  set μ := max μ₁ μ₂
  have h3 : x - J y = 0 := by
    refine h2 μ (le_max_right _ _) _ ?_
    have h4 := congrArg J hy
    simp only [map_add, map_smul, ← hQB] at h4
    rw [hg] at h4
    simp only [map_sub, smul_sub]
    have h5 : J y + μ • J (J (J y)) - μ • J (J x) - x + Q x x = Q x (J y) := by
      rw [h4]
      abel
    rw [← h5]
    abel
  have h4 : x = J y := sub_eq_zero.1 h3
  refine ⟨y, h4, hF.J_injective ?_⟩
  rw [map_add, map_add, hg, ← hQB, ← h4]
  abel

/-- The first gain: a solution lies in the range of `J`, continuously in time. -/
theorem levels_first (hx : levels_IsMild T D (fun u => Q u u + J (Z u)) b x) {g₀ : H}
    (hg₀ : J (J g₀) = x 0 - (Q (x 0) (x 0) + J (Z (x 0)))) :
    ∃ y : ℝ → H, ContinuousOn y (Ico 0 b) ∧ ∀ t ∈ Ico 0 b, x t = J (y t) := by
  have hq := levels_quadratic_source (Z := Z) hF hQ
  have hex : ∀ t, ∃ y, t ∈ Ico 0 b → x t = J y := by
    intro t
    by_cases ht : t ∈ Ico 0 b
    · obtain ⟨b', htb, hbb⟩ := exists_between ht.2
      obtain ⟨M, hM, hMb⟩ := levels_velocity (levels_flow hF) hq hx hbb hg₀
      obtain ⟨g, hg, -⟩ := hMb t ⟨ht.1, htb⟩
      obtain ⟨y, hy, -⟩ := levels_elliptic hF hQ hQB hB hg
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose y hy using hex
  refine ⟨y, fun t₀ ht₀ => ?_, hy⟩
  obtain ⟨b', htb, hbb⟩ := exists_between ht₀.2
  obtain ⟨M, hM, hMb⟩ := levels_velocity (levels_flow hF) hq hx hbb hg₀
  obtain ⟨g₁, hg₁, hgM₁⟩ := hMb t₀ ⟨ht₀.1, htb⟩
  set p : ℝ → H := fun t => x t - (Q (x t) (x t) + J (Z (x t))) with hp
  have hpc : ContinuousOn p (Ico 0 b) := hx.cont.sub (hq.cont.comp_continuousOn hx.cont)
  have hyeq : ∀ t ∈ Ico 0 b, ∀ g, J (J g) = p t → y t = J g + Z (x t) + B (x t) (y t) := by
    intro t ht g hg
    obtain ⟨y', h1, h2⟩ := levels_elliptic hF hQ hQB hB hg
    have h3 : y t = y' := hF.J_injective (by rw [← hy t ht, h1])
    rw [h3]
    exact h2
  set ψ : ℝ → ℝ := fun t => 2 * (√(‖p t - p t₀‖ * (2 * M)) + ‖Z‖ * ‖x t - x t₀‖
    + ‖B‖ * ‖x t - x t₀‖ * ‖y t₀‖) + (C * ‖x t‖) ^ 2 * ‖x t - x t₀‖ with hψ
  have hxd : ContinuousOn (fun t => ‖x t - x t₀‖) (Ico 0 b) := (hx.cont.sub continuousOn_const).norm
  have hψc : ContinuousOn ψ (Ico 0 b) := by
    refine ContinuousOn.add (continuousOn_const.mul (ContinuousOn.add
      (ContinuousOn.add ?_ ?_) ?_)) ?_
    · exact (((hpc.sub continuousOn_const).norm).mul continuousOn_const).sqrt
    · exact continuousOn_const.mul hxd
    · exact (continuousOn_const.mul hxd).mul continuousOn_const
    · exact ((continuousOn_const.mul hx.cont.norm).pow 2).mul hxd
  have hψ0 : ψ t₀ = 0 := by simp [hψ]
  have hlim : Tendsto ψ (𝓝[Ico 0 b] t₀) (𝓝 0) := by
    have := (hψc t₀ ht₀).tendsto
    rwa [hψ0] at this
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds htb)] with t ht ht'
  obtain ⟨g, hg, hgM⟩ := hMb t ⟨ht.1, ht'⟩
  have h1 : y t - y t₀ = (J (g - g₁) + Z (x t - x t₀) + B (x t - x t₀) (y t₀))
      + B (x t) (y t - y t₀) := by
    nth_rewrite 1 [hyeq t ht g hg, hyeq t₀ ht₀ g₁ hg₁]
    simp only [map_sub, sub_apply]
    abel
  have h2 := levels_absorb (S := B (x t)) (hB (x t)) h1
  have h3 : J (y t - y t₀) = x t - x t₀ := by rw [map_sub, ← hy t ht, ← hy t₀ ht₀]
  have h4 : ‖J (g - g₁)‖ ≤ √(‖p t - p t₀‖ * (2 * M)) := by
    refine Real.le_sqrt_of_sq_le ((levels_interp hF.J_symm _).trans ?_)
    rw [map_sub, map_sub, hg, hg₁]
    gcongr
    linarith [norm_sub_le g g₁]
  have h5 : ‖J (g - g₁) + Z (x t - x t₀) + B (x t - x t₀) (y t₀)‖
      ≤ √(‖p t - p t₀‖ * (2 * M)) + ‖Z‖ * ‖x t - x t₀‖ + ‖B‖ * ‖x t - x t₀‖ * ‖y t₀‖ := by
    refine norm_add₃_le.trans (add_le_add (add_le_add h4 (Z.le_opNorm _)) (B.le_opNorm₂ _ _))
  rw [h3] at h2
  refine h2.trans ?_
  simp only [hψ]
  gcongr

end Quadratic

/-! ### The higher levels -/

section Higher

variable {J : H →L[ℝ] H} {T N D : ℝ → H →L[ℝ] H} {Q B : H →L[ℝ] H →L[ℝ] H} {Z : H →L[ℝ] H}
  {C b : ℝ} {x : ℝ → H} (hF : IsRootFlow J T N D)
include hF

omit [CompleteSpace H] in
/-- Continuous coefficients on every compact interval give continuous coefficients on `[0,b)`. -/
theorem levels_glue {n : ℕ} (h : ∀ b' ∈ Ico 0 b, ∃ w : ℝ → H, ContinuousOn w (Icc 0 b') ∧
    ∀ t ∈ Icc 0 b', x t = (J ^ n) (w t)) :
    ∃ w : ℝ → H, ContinuousOn w (Ico 0 b) ∧ ∀ t ∈ Ico 0 b, x t = (J ^ n) (w t) := by
  have hex : ∀ t, ∃ y, t ∈ Ico 0 b → x t = (J ^ n) y := by
    intro t
    by_cases ht : t ∈ Ico 0 b
    · obtain ⟨w, -, hw⟩ := h t ht
      exact ⟨w t, fun _ => hw t ⟨ht.1, le_rfl⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose y hy using hex
  refine ⟨y, fun t ht => ?_, hy⟩
  obtain ⟨b', htb, hbb⟩ := exists_between ht.2
  obtain ⟨w, hwc, hw⟩ := h b' ⟨ht.1.trans htb.le, hbb⟩
  have heq : ∀ s ∈ Icc 0 b', y s = w s := fun s hs => levels_pow_injective hF n (by
    rw [← hy s ⟨hs.1, hs.2.trans_lt hbb⟩, hw s hs])
  have h1 : ContinuousWithinAt y (Icc 0 b') t :=
    (hwc t ⟨ht.1, htb.le⟩).congr heq (heq t ⟨ht.1, htb.le⟩)
  refine h1.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds htb)] with s hs hs'
  exact ⟨hs.1, le_of_lt hs'⟩

omit [CompleteSpace H] hF in
/-- The source at a high level. -/
theorem levels_source_lift (hQB : ∀ x y, Q x (J y) = J (B x y)) {n : ℕ}
    {B' : H →L[ℝ] H →L[ℝ] H} {Z' : H →L[ℝ] H}
    (hB' : ∀ x y, B ((J ^ n) x) ((J ^ n) y) = (J ^ (n + 1)) (B' x y))
    (hZ' : ∀ x, Z ((J ^ n) x) = (J ^ (n + 1)) (Z' x)) (a w : H) :
    Q ((J ^ n) a) ((J ^ (n + 1)) w) + J (Z ((J ^ n) a)) = J ((J ^ (n + 1)) (B' a w + Z' a)) := by
  rw [levels_pow_succ, hQB, hB', hZ', map_add, map_add]

/-- The gain from one level to the next. -/
theorem levels_up (hQ : ∀ t, 0 < t → ∀ x y, ‖D t (Q x y)‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖x‖ * ‖y‖)
    (hQB : ∀ x y, Q x (J y) = J (B x y)) {n : ℕ} {B' : H →L[ℝ] H →L[ℝ] H} {Z' : H →L[ℝ] H}
    (hB' : ∀ x y, B ((J ^ n) x) ((J ^ n) y) = (J ^ (n + 1)) (B' x y))
    (hZ' : ∀ x, Z ((J ^ n) x) = (J ^ (n + 1)) (Z' x))
    (hx : levels_IsMild T D (fun u => Q u u + J (Z u)) b x) {a : ℝ → H}
    (ha : ContinuousOn a (Ico 0 b)) (hxa : ∀ t ∈ Ico 0 b, x t = (J ^ n) (a t)) {w₀ : H}
    (hw₀ : x 0 = (J ^ (n + 1)) w₀) :
    ∃ w : ℝ → H, ContinuousOn w (Ico 0 b) ∧ ∀ t ∈ Ico 0 b, x t = (J ^ (n + 1)) (w t) := by
  have hq := levels_quadratic_source (Z := Z) hF hQ
  refine levels_glue hF fun b' hb' => ?_
  have hb : 0 < b := hb'.1.trans_lt hb'.2
  have hsub : Icc 0 b' ⊆ Ico 0 b := fun s hs => ⟨hs.1, hs.2.trans_lt hb'.2⟩
  have hNc : ∀ z, ContinuousOn (fun t => N t z) (Ioc 0 b) := fun z =>
    (hF.N_cont z).mono Ioc_subset_Ioi_self
  have hconv := fun (F : ℝ → H) (hFc : ContinuousOn F (Ico 0 b)) =>
    levels_convolution (a := 1 / 2) (C := 1) (by norm_num) (by norm_num) hb
      (fun t ht => by rw [one_mul]; exact hF.N_norm t ht.1) hNc hFc
  have hZa : ContinuousOn (fun s => Z' (a s)) (Ico 0 b) := Z'.continuous.comp_continuousOn ha
  -- the linear equation for the new coefficients
  obtain ⟨w, hwc, hw⟩ := levels_volterra (C := b ^ (1 / 4 : ℝ)) (by positivity) hb'.1 hb'.2
    (K := N) (fun t ht => by
      refine (hF.N_norm t ht.1).trans ?_
      rw [show (-(1 / 2) : ℝ) = 1 / 4 + -(3 / 4) by norm_num, Real.rpow_add ht.1]
      have h0 : 0 < t ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos ht.1 _
      gcongr
      · exact ht.1.le
      · exact ht.2) hNc
    (g := fun t => T t w₀ + ∫ s in (0 : ℝ)..t, N (t - s) (Z' (a s))) (A := fun s => B' (a s))
    (((hF.T_cont w₀).mono Ico_subset_Ici_self).add (hconv _ hZa).2)
    (B'.continuous.comp_continuousOn ha)
  refine ⟨w, hwc, ?_⟩
  set P := J ^ (n + 1) with hP
  have hcomm : ∀ t, 0 < t → ∀ y, P (N t y) = N t (P y) := fun t ht y =>
    (levels_pow_comm (fun y => by rw [levels_NJ hF ht, levels_JN hF ht]) _ _).symm
  have hcommT : ∀ t, 0 ≤ t → ∀ y, P (T t y) = T t (P y) := fun t ht y =>
    (levels_pow_comm (fun y => levels_TJ hF ht y) _ _).symm
  have hxc := hx.cont.mono hsub
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hb'.1⟩)
  obtain ⟨A, hA, hgron⟩ := levels_gronwall H (|C| * M) b' (by positivity)
  -- `J^(n+1) w` and `x` solve the same linear equation
  have key := hgron b' 0 (fun s => ‖x s - P (w s)‖)
    (fun t s => D (t - s) (Q (x s) (x s) + J (Z (x s)))
      - P (N (t - s) (Z' (a s)) + N (t - s) (B' (a s) (w s)))) le_rfl le_rfl
    (hxc.sub (P.continuous.comp_continuousOn hwc)).norm (fun _ _ => norm_nonneg _)
    (fun t ht => by
      have hsub' : Icc 0 t ⊆ Icc 0 b' := Icc_subset_Icc_right ht.2
      have hi1 := levels_source_integrable (levels_flow hF) hq ht.1 (hxc.mono hsub')
      have hi2 := (hconv _ hZa).1 t (hsub ht)
      have hBw : ContinuousOn (fun s => B' (a s) (w s)) (Icc 0 b') :=
        (B'.continuous.comp_continuousOn (ha.mono hsub)).clm_apply hwc
      have hi3 : IntervalIntegrable (fun s => N (t - s) (B' (a s) (w s))) volume 0 t := by
        obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hBw
        refine levels_kernel_integrable (a := 1 / 2) (c := 1) (M := b ^ (1 / 4 : ℝ) * M') ht.1
          (fun r hr => by rw [one_mul]; exact hF.N_norm r hr) hF.N_cont (hBw.mono hsub')
          fun s hs => ?_
        have hts : 0 < t - s := by linarith [hs.2]
        have h1 := hM' s (hsub' ⟨hs.1, hs.2.le⟩)
        have h2 : (t - s) ^ (-(1 / 2) : ℝ) ≤ b ^ (1 / 4 : ℝ) * (t - s) ^ (-(3 / 4) : ℝ) := by
          rw [show (-(1 / 2) : ℝ) = 1 / 4 + -(3 / 4) by norm_num, Real.rpow_add hts]
          have h0 : 0 < (t - s) ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos hts _
          gcongr
          linarith [hs.1, (hsub ht).2]
        calc _ ≤ (t - s) ^ (-(1 / 2) : ℝ) * M' :=
              (N (t - s)).le_of_opNorm_le_of_le (hF.N_norm _ hts) h1
          _ ≤ b ^ (1 / 4 : ℝ) * (t - s) ^ (-(3 / 4) : ℝ) * M' :=
              mul_le_mul_of_nonneg_right h2 ((norm_nonneg _).trans h1)
          _ = _ := by ring
      have hi4 : IntervalIntegrable (fun s => P (N (t - s) (Z' (a s))
          + N (t - s) (B' (a s) (w s)))) volume 0 t := by
        have := hi2.add hi3
        exact ⟨P.integrable_comp this.1, P.integrable_comp this.2⟩
      rw [zero_add, intervalIntegral.integral_sub hi1 hi4,
        P.intervalIntegral_comp_comm (hi2.add hi3), intervalIntegral.integral_add hi2 hi3]
      refine le_of_eq (congrArg norm ?_)
      rw [hw t ht, hx.eq t (hsub ht), map_add, map_add, map_add, hcommT t ht.1, ← hw₀]
      abel)
    (fun t ht s hs => by
      have hts : 0 < t - s := by linarith [hs.2]
      have hs' : s ∈ Icc 0 b' := ⟨hs.1, hs.2.le.trans ht.2⟩
      have h0 : 0 < (t - s) ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos hts _
      have h1 : P (N (t - s) (Z' (a s)) + N (t - s) (B' (a s) (w s)))
          = D (t - s) (Q (x s) (P (w s)) + J (Z (x s))) := by
        rw [hxa s (hsub hs'), levels_source_lift hQB hB' hZ', levels_DJ hF hts, ← hcomm _ hts,
          map_add (N (t - s)), add_comm]
      rw [h1, ← map_sub, add_sub_add_right_eq_sub, ← map_sub]
      have h2 := hM s hs'
      calc _ ≤ _ := hQ _ hts _ _
        _ ≤ |C| * (t - s) ^ (-(3 / 4) : ℝ) * M * ‖x s - P (w s)‖ := by
            gcongr
            exact le_abs_self C
        _ = _ := by ring)
  intro t ht
  have h1 := key t ht
  rw [mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

omit hF in
/-- A right derivative that comes from a continuous path of coefficients is the derivative of the
coefficients. -/
theorem levels_lift_deriv {A : H →L[ℝ] H} (hA : Function.Injective A) {w v : ℝ → H}
    (hx : ContinuousOn x (Ico 0 b)) (hv : ContinuousOn v (Ico 0 b))
    (hxw : ∀ t ∈ Ico 0 b, x t = A (w t))
    (hd : ∀ t ∈ Ico 0 b, HasDerivWithinAt x (A (v t)) (Ioi t) t) :
    ∀ t ∈ Ico 0 b, HasDerivWithinAt w (v t) (Ico 0 b) t := by
  intro t ht
  obtain ⟨b', htb, hbb⟩ := exists_between ht.2
  have ht' : t ∈ Icc 0 b' := ⟨ht.1, htb.le⟩
  have h0 : (0 : ℝ) ∈ Icc 0 b' := ⟨le_rfl, ht.1.trans htb.le⟩
  have hsub : Icc 0 b' ⊆ Ico 0 b := fun s hs => ⟨hs.1, hs.2.trans_lt hbb⟩
  have hint : ∀ s ∈ Icc 0 b', IntervalIntegrable v volume 0 s := fun s hs =>
    ((hv.mono hsub).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have heq : ∀ s ∈ Icc 0 b', w s = w 0 + ∫ r in (0 : ℝ)..s, v r := by
    intro s hs
    have hsub' : Icc 0 s ⊆ Ico 0 b := (Icc_subset_Icc_right hs.2).trans hsub
    have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1 (hx.mono hsub')
      (f' := fun r => A (v r)) (fun r hr => hd r (hsub' ⟨hr.1.le, hr.2.le⟩))
      ((A.continuous.comp_continuousOn (hv.mono hsub')).intervalIntegrable_of_Icc hs.1)
    rw [A.intervalIntegral_comp_comm (hint s hs), hxw s (hsub hs), hxw 0 (hsub h0)] at h1
    refine hA ?_
    rw [map_add, h1]
    abel
  have h2 : HasDerivWithinAt (fun s => w 0 + ∫ r in (0 : ℝ)..s, v r) (v t) (Icc 0 b') t := by
    have : Fact (t ∈ Icc 0 b') := ⟨ht'⟩
    refine HasDerivWithinAt.const_add _ ?_
    exact intervalIntegral.integral_hasDerivWithinAt_right (hint t ht')
      ((hv.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hv.mono hsub) t ht')
  refine (h2.congr heq (heq t ht')).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds htb)] with s hs hs'
  exact ⟨hs.1, le_of_lt hs'⟩

end Higher

/-- A solution of the integral equation with a quadratic term `Q` and a linear term `Z`. The path `x`
stands for the solution `J (x t)` in the space of `L²`. If the initial value lies in the range of
every power of `J`, so does the solution, with coefficients that are smooth in time. The maps `B`
and `B' m` are the quadratic term between higher spaces, and `Z' m` is the linear term. -/
theorem level_regularity {J : H →L[ℝ] H} {T N D : ℝ → H →L[ℝ] H} (hF : IsRootFlow J T N D)
    (Q B : H →L[ℝ] H →L[ℝ] H) (B' : ℕ → H →L[ℝ] H →L[ℝ] H) (Z : H →L[ℝ] H)
    (Z' : ℕ → H →L[ℝ] H) {C b : ℝ}
    (hQ : ∀ t, 0 < t → ∀ x y, ‖D t (Q x y)‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖x‖ * ‖y‖)
    (hQB : ∀ x y, Q x (J y) = J (B x y))
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * (‖J y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ)))
    (hB' : ∀ m, 2 ≤ m → ∀ x y, B ((J ^ (m - 1)) x) ((J ^ (m - 1)) y) = (J ^ m) (B' m x y))
    (hZ' : ∀ m, 1 ≤ m → ∀ x, Z ((J ^ (m - 1)) x) = (J ^ m) (Z' m x)) {x : ℝ → H}
    (hx : ContinuousOn x (Ico 0 b)) (h0 : ∀ m : ℕ, ∃ y, x 0 = (J ^ m) y)
    (hmild : ∀ t ∈ Ico 0 b, x t = T t (x 0)
      + ∫ s in (0 : ℝ)..t, (D (t - s) (Q (x s) (x s)) + N (t - s) (Z (x s)))) :
    ∀ m : ℕ, ∃ y : ℝ → H, ContDiffOn ℝ ∞ y (Ico 0 b) ∧ ∀ t ∈ Ico 0 b, x t = (J ^ m) (y t) := by
  have hq := levels_quadratic_source (Z := Z) hF hQ
  have hne : ∀ t : ℝ, ∀ᵐ s : ℝ ∂volume, s ≠ t := fun t => by simp [ae_iff, measure_singleton]
  have hm : levels_IsMild T D (fun u => Q u u + J (Z u)) b x := by
    refine ⟨hx, fun t ht => ?_⟩
    rw [hmild t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne t] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    rw [map_add, levels_DJ hF (sub_pos.2 (lt_of_le_of_ne hst.2 hs))]
  -- the initial velocity
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, J (J g₀) = x 0 - (Q (x 0) (x 0) + J (Z (x 0))) := by
    obtain ⟨y, hy⟩ := h0 2
    have hy' : x 0 = J (J y) := hy
    have h1 : B (J (J y)) (J y) = J (J (B' 2 (J y) y)) := hB' 2 le_rfl (J y) y
    have h2 : Z (x 0) = J (Z' 1 (x 0)) := hZ' 1 le_rfl (x 0)
    refine ⟨y - (J (B' 2 (J y) y) + Z' 1 (x 0)), ?_⟩
    have h3 : Q (x 0) (x 0) = J (J (J (B' 2 (J y) y))) := by rw [hy', hQB, h1]
    rw [h2, h3, map_sub, map_sub, map_add, map_add, ← hy']
  -- continuous coefficients at every level
  have hall : ∀ n : ℕ, ∃ w : ℝ → H, ContinuousOn w (Ico 0 b) ∧
      ∀ t ∈ Ico 0 b, x t = (J ^ (n + 1)) (w t) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨y, hyc, hy⟩ := levels_first hF hQ hQB hB hm hg₀
      exact ⟨y, hyc, fun t ht => by rw [zero_add, pow_one, hy t ht]⟩
    | succ n ih =>
      obtain ⟨a, hac, ha⟩ := ih
      obtain ⟨w₀, hw₀⟩ := h0 (n + 1 + 1)
      exact levels_up hF hQ hQB (hB' (n + 1 + 1) (by omega)) (hZ' (n + 1 + 1) (by omega)) hm hac ha
        hw₀
  choose w hwc hw using hall
  -- the coefficients solve a system of ordinary differential equations
  have hderiv : ∀ n, ∀ t ∈ Ico 0 b, HasDerivWithinAt (w n) (B' (n + 2) (w n t) (w (n + 1) t)
      + Z' (n + 2) (w n t) - w (n + 2) t) (Ico 0 b) t := by
    intro n
    refine levels_lift_deriv (levels_pow_injective hF (n + 1)) hx ?_ (hw n) fun t ht => ?_
    · exact ((((B' (n + 2)).continuous.comp_continuousOn (hwc n)).clm_apply (hwc (n + 1))).add
        ((Z' (n + 2)).continuous.comp_continuousOn (hwc n))).sub (hwc (n + 2))
    · have h1 := levels_source_lift (n := n + 1) hQB (hB' (n + 2) (by omega))
        (hZ' (n + 2) (by omega))
        (w n t) (w (n + 1) t)
      rw [← hw n t ht, ← hw (n + 1) t ht] at h1
      have h2 := levels_right_deriv (levels_flow hF) hq hm hg₀ ht
        (g := (J ^ (n + 1)) (w (n + 2) t - (B' (n + 2) (w n t) (w (n + 1) t)
          + Z' (n + 2) (w n t)))) (by
          rw [h1, ← levels_pow_succ, ← levels_pow_succ, map_sub, ← hw (n + 2) t ht,
            levels_pow_succ])
      rwa [← map_neg, neg_sub] at h2
  have hsmooth : ∀ k : ℕ, ∀ n, ContDiffOn ℝ k (w n) (Ico 0 b) := by
    intro k
    induction k with
    | zero => exact fun n => contDiffOn_zero.2 (hwc n)
    | succ k ih =>
      intro n
      have hu : UniqueDiffOn ℝ (Ico 0 b) := uniqueDiffOn_Ico 0 b
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hu]
      refine ⟨fun t ht => (hderiv n t ht).differentiableWithinAt, fun h => by simp at h, ?_⟩
      refine ContDiffOn.congr ?_ fun t ht => (hderiv n t ht).derivWithin (hu t ht)
      exact ((((B' (n + 2)).contDiff.comp_contDiffOn (ih n)).clm_apply (ih (n + 1))).add
        ((Z' (n + 2)).contDiff.comp_contDiffOn (ih n))).sub (ih (n + 2))
  intro m
  cases m with
  | zero =>
    refine ⟨fun t => J (w 0 t), J.contDiff.comp_contDiffOn
      (contDiffOn_infty.2 fun k => hsmooth k 0), fun t ht => ?_⟩
    rw [hw 0 t ht, zero_add, pow_one, pow_zero]
    rfl
  | succ n => exact ⟨w n, contDiffOn_infty.2 fun k => hsmooth k n, hw n⟩

end ClosedNS
