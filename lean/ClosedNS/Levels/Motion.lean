-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Levels.Volterra
public import ClosedNS.Levels.Elliptic

/-!
# Motion in time of a solution of a semilinear equation

Let `T t = e^{-tL}` with `J² = L⁻¹` and `D t = L T t`. A continuous solution of
`x(t) = T t x(0) + ∫₀ᵗ D(t-s) q(x(s)) ds` with smooth initial value is Lipschitz in time, and at
every time it solves the stationary equation `x - q(x) = J² g` with a bounded `g`, which is minus
its right derivative.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace

noncomputable section

namespace ClosedNS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The contraction semigroup `T` with generator `-J⁻²`, and `D t = J⁻² T t`. -/
structure levels_Flow (J : H →L[ℝ] H) (T D : ℝ → H →L[ℝ] H) : Prop where
  J_symm : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ
  J_injective : Function.Injective J
  T_zero : T 0 = 1
  T_add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, T (s + t) x = T s (T t x)
  T_norm : ∀ t, 0 ≤ t → ‖T t‖ ≤ 1
  T_cont : ∀ x, ContinuousOn (fun t => T t x) (Ici 0)
  T_comm : ∀ t, 0 ≤ t → ∀ x, T t (J x) = J (T t x)
  D_eq : ∀ t, 0 < t → ∀ x, J (J (D t x)) = T t x
  D_norm : ∀ t, 0 < t → ‖D t‖ ≤ t⁻¹
  D_cont : ∀ x, ContinuousOn (fun t => D t x) (Ioi 0)
  T_deriv : ∀ x, ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => T s (J (J x))) (-(T t x)) (Ici 0) t

section Semigroup

variable {J : H →L[ℝ] H} {T D : ℝ → H →L[ℝ] H} (hF : levels_Flow J T D)
include hF

omit [CompleteSpace H] in
theorem levels_TD {h r : ℝ} (hh : 0 ≤ h) (hr : 0 < r) (x : H) :
    T h (D r x) = D (h + r) x := by
  refine hF.J_injective (hF.J_injective ?_)
  rw [← hF.T_comm _ hh, ← hF.T_comm _ hh, hF.D_eq _ hr,
    hF.D_eq _ (by linarith), hF.T_add _ _ hh hr.le]

omit [CompleteSpace H] in
theorem levels_T_norm {t : ℝ} (ht : 0 ≤ t) (x : H) : ‖T t x‖ ≤ ‖x‖ := by
  simpa using (T t).le_of_opNorm_le (hF.T_norm t ht) x

omit [CompleteSpace H] in
/-- The orbit of an element of the range of `J²` moves at bounded speed. -/
theorem levels_T_move {h : ℝ} (hh : 0 ≤ h) (g : H) :
    ‖J (J g) - T h (J (J g))‖ ≤ ‖g‖ * h := by
  have h1 := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => T s (J (J g))) (f' := fun s => -(T s g)) (C := ‖g‖)
    (fun s hs => hF.T_deriv g s hs)
    (fun s hs => by rw [norm_neg]; exact levels_T_norm hF hs g) (mem_Ici.2 hh) (mem_Ici.2 le_rfl)
  simpa [hF.T_zero, abs_of_nonneg hh] using h1

/-- The integral of the orbit with an exponential weight. -/
theorem levels_duhamel {μ τ : ℝ} (hτ : 0 ≤ τ) {d q : H} (hq : d + μ • J (J d) = q)
    (hint : IntervalIntegrable (fun s => D s q) volume 0 τ) :
    d = Real.exp (-(μ * τ)) • T τ d + ∫ s in (0 : ℝ)..τ, Real.exp (-(μ * s)) • D s q := by
  have hexp : ∀ s : ℝ,
      HasDerivAt (fun s => Real.exp (-(μ * s))) (-(μ * Real.exp (-(μ * s)))) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => -(μ * s)) (-μ) s := by
      simpa using ((hasDerivAt_id' s).const_mul μ).fun_neg
    convert h1.exp using 1
    ring
  have hcont : ∀ x : H, ContinuousOn (fun s => Real.exp (-(μ * s)) • T s x) (Icc 0 τ) := fun x =>
    ContinuousOn.smul (by fun_prop) ((hF.T_cont x).mono Icc_subset_Ici_self)
  have hint' : IntervalIntegrable (fun s => Real.exp (-(μ * s)) • D s q) volume 0 τ :=
    hint.continuousOn_smul (by fun_prop)
  have h1 : ∫ s in (0 : ℝ)..τ, -(Real.exp (-(μ * s)) • T s q)
      = Real.exp (-(μ * τ)) • T τ (J (J d)) - J (J d) := by
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ (hcont (J (J d)))
      (f' := fun s => -(Real.exp (-(μ * s)) • T s q)) (fun s hs => by
        have h3 := (hexp s).smul ((hF.T_deriv d s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
        refine h3.congr_deriv ?_
        rw [← hq, map_add, map_smul]
        module)
      ((hcont q).neg.intervalIntegrable_of_Icc hτ)
    simpa [hF.T_zero] using h2
  have h2 : J (J (∫ s in (0 : ℝ)..τ, Real.exp (-(μ * s)) • D s q))
      = ∫ s in (0 : ℝ)..τ, Real.exp (-(μ * s)) • T s q := by
    have h3 := (J ∘L J).intervalIntegral_comp_comm hint'
    change _ = J (J _) at h3
    rw [← h3, intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    change J (J (Real.exp (-(μ * s)) • D s q)) = _
    rw [map_smul, map_smul, hF.D_eq _ hs.1]
  refine hF.J_injective (hF.J_injective ?_)
  rw [map_add, map_add, h2, map_smul, map_smul, ← hF.T_comm _ hτ, ← hF.T_comm _ hτ]
  rw [intervalIntegral.integral_neg] at h1
  rw [← neg_neg (∫ s in (0 : ℝ)..τ, Real.exp (-(μ * s)) • T s q), h1]
  abel

end Semigroup

/-! ### The first level: motion in time -/

section Motion

variable {J : H →L[ℝ] H} {T D : ℝ → H →L[ℝ] H} {q : H → H} {x : ℝ → H} {b : ℝ}

/-- The source `q` loses the power `3/4` of time, with a Lipschitz bound on bounded sets. -/
structure levels_IsSource (D : ℝ → H →L[ℝ] H) (q : H → H) : Prop where
  zero : q 0 = 0
  cont : Continuous q
  bound : ∀ β M : ℝ, ∃ K, 0 ≤ K ∧ ∀ r ∈ Ioc 0 β, ∀ u v, ‖u‖ ≤ M → ‖v‖ ≤ M →
    ‖D r (q u - q v)‖ ≤ K * r ^ (-(3 / 4) : ℝ) * ‖u - v‖

/-- A continuous solution of the integral equation with source `q`. -/
structure levels_IsMild (T D : ℝ → H →L[ℝ] H) (q : H → H) (b : ℝ) (x : ℝ → H) : Prop where
  cont : ContinuousOn x (Ico 0 b)
  eq : ∀ t ∈ Ico 0 b, x t = T t (x 0) + ∫ s in (0 : ℝ)..t, D (t - s) (q (x s))

variable (hF : levels_Flow J T D) (hq : levels_IsSource D q)
include hF hq

omit [CompleteSpace H] in
theorem levels_source_integrable {t : ℝ} (ht : 0 ≤ t) {u : ℝ → H} (hu : ContinuousOn u (Icc 0 t)) :
    IntervalIntegrable (fun s => D (t - s) (q (u s))) volume 0 t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, ht⟩)
  obtain ⟨K, hK, hKb⟩ := hq.bound t M
  refine levels_kernel_integrable (a := 1) (c := 1) (M := K * M) ht
    (fun r hr => by rw [one_mul, Real.rpow_neg_one]; exact hF.D_norm r hr) hF.D_cont
    (hq.cont.comp_continuousOn hu) fun s hs => ?_
  have h1 := hKb (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (u s) 0
    (hM s ⟨hs.1, hs.2.le⟩) (by simpa using hM0)
  rw [hq.zero, sub_zero, sub_zero] at h1
  have h2 := hM s ⟨hs.1, hs.2.le⟩
  have h3 : 0 ≤ (t - s) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (by linarith [hs.2]) _
  calc _ ≤ _ := h1
    _ ≤ K * (t - s) ^ (-(3 / 4) : ℝ) * M := by gcongr
    _ = _ := by ring

theorem levels_source_const {h : ℝ} (hh : 0 ≤ h) (u : H) :
    ∫ s in (0 : ℝ)..h, D (h - s) (q u) = q u - T h (q u) := by
  have h1 := levels_source_integrable hF hq hh (u := fun _ => u) continuousOn_const
  have h2 : IntervalIntegrable (fun s => D s (q u)) volume 0 h := by
    have := (h1.comp_sub_left h).symm
    simpa using this
  have h3 := levels_duhamel hF (μ := 0) hh (d := q u) (q := q u) (by simp) h2
  simp only [zero_mul, neg_zero, Real.exp_zero, one_smul] at h3
  rw [intervalIntegral.integral_comp_sub_left (fun s => D s (q u)) h, sub_self, sub_zero]
  exact eq_sub_of_add_eq' h3.symm

variable (hx : levels_IsMild T D q b x)
include hx

/-- The integral equation, started at a later time. -/
theorem levels_restart {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (hb : t + h < b) :
    x (t + h) = T h (x t) + ∫ s in (0 : ℝ)..h, D (h - s) (q (x (t + s))) := by
  have hxc : ContinuousOn x (Icc 0 (t + h)) := hx.cont.mono fun s hs => ⟨hs.1, hs.2.trans_lt hb⟩
  have hi := levels_source_integrable hF hq (add_nonneg ht hh) hxc
  have hi1 : IntervalIntegrable (fun s => D (t + h - s) (q (x s))) volume 0 t :=
    hi.mono_set (by
      rw [uIcc_of_le ht, uIcc_of_le (add_nonneg ht hh)]
      exact Icc_subset_Icc_right (by linarith))
  have hi2 : IntervalIntegrable (fun s => D (t + h - s) (q (x s))) volume t (t + h) :=
    hi.mono_set (by
      rw [uIcc_of_le (by linarith : t ≤ t + h), uIcc_of_le (add_nonneg ht hh)]
      exact Icc_subset_Icc_left ht)
  have hi3 := levels_source_integrable hF hq ht
    (hxc.mono (Icc_subset_Icc_right (by linarith)))
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
  have h1 : ∫ s in (0 : ℝ)..t, D (t + h - s) (q (x s))
      = T h (∫ s in (0 : ℝ)..t, D (t - s) (q (x s))) := by
    rw [← (T h).intervalIntegral_comp_comm hi3]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with s hs hst
    rw [uIoc_of_le ht] at hst
    rw [levels_TD hF hh (sub_pos.2 (lt_of_le_of_ne hst.2 hs))]
    congr 2
    ring
  have h2 : ∫ s in t..(t + h), D (t + h - s) (q (x s))
      = ∫ s in (0 : ℝ)..h, D (h - s) (q (x (t + s))) := by
    have h3 := intervalIntegral.integral_comp_add_left (a := 0) (b := h)
      (fun s => D (t + h - s) (q (x s))) t
    rw [add_zero] at h3
    rw [← h3]
    refine intervalIntegral.integral_congr fun s _ => ?_
    congr 2
    ring
  rw [hx.eq (t + h) ⟨add_nonneg ht hh, hb⟩, ← intervalIntegral.integral_add_adjacent_intervals
    hi1 hi2, h1, h2, ← add_assoc, hx.eq t ⟨ht, by linarith⟩, map_add, ← hF.T_add _ _ hh ht,
    add_comm h t]

/-- The increment of the solution over a short time. -/
theorem levels_step {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (hb : t + h < b) :
    x (t + h) - x t + ((x t - q (x t)) - T h (x t - q (x t)))
      = ∫ s in (0 : ℝ)..h, D (h - s) (q (x (t + s)) - q (x t)) := by
  have hxc : ContinuousOn (fun s => x (t + s)) (Icc 0 h) :=
    hx.cont.comp (by fun_prop) fun s hs => ⟨add_nonneg ht hs.1, by linarith [hs.2]⟩
  simp only [map_sub]
  rw [intervalIntegral.integral_sub (levels_source_integrable hF hq hh hxc)
    (levels_source_integrable hF hq hh (u := fun _ => x t) continuousOn_const),
    levels_source_const hF hq hh, levels_restart hF hq hx ht hh hb]
  abel

/-- The solution leaves its smooth initial value at bounded speed. -/
theorem levels_lipschitz_zero {b' : ℝ} (hb : b' < b) {g : H}
    (hg : J (J g) = x 0 - q (x 0)) :
    ∃ L, 0 ≤ L ∧ ∀ h ∈ Icc 0 b', ‖x h - x 0‖ ≤ L * h := by
  have hxc : ContinuousOn x (Icc 0 b') := hx.cont.mono fun s hs => ⟨hs.1, hs.2.trans_lt hb⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨K, hK, hKb⟩ := hq.bound b' M
  obtain ⟨A, hA, hgron⟩ := levels_gronwall H K b' hK
  refine ⟨A * ‖g‖, by positivity, fun h hh => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 b' := ⟨le_rfl, hh.1.trans hh.2⟩
  have hsub : Icc 0 h ⊆ Icc 0 b' := Icc_subset_Icc_right hh.2
  have := hgron h (‖g‖ * h) (fun s => ‖x s - x 0‖)
    (fun t s => D (t - s) (q (x s) - q (x 0))) hh.2 (mul_nonneg (norm_nonneg _) hh.1)
    ((hxc.mono hsub).sub continuousOn_const).norm (fun _ _ => norm_nonneg _)
    (fun t ht => by
      have h1 := levels_step hF hq hx (t := 0) (h := t) le_rfl ht.1
        (by linarith [ht.2, hh.2])
      simp only [zero_add] at h1
      rw [← h1, ← hg]
      have h2 := levels_T_move hF ht.1 g
      have h3 : ‖g‖ * t ≤ ‖g‖ * h := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
      have h4 := norm_sub_le (x t - x 0 + (J (J g) - T t (J (J g)))) (J (J g) - T t (J (J g)))
      rw [add_sub_cancel_right] at h4
      linarith)
    (fun t ht s hs => hKb (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2, hh.2]⟩ _ _
      (hM s (hsub ⟨hs.1, hs.2.le.trans ht.2⟩)) (hM 0 h0)) h ⟨hh.1, le_rfl⟩
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The solution is Lipschitz in time. -/
theorem levels_lipschitz {b' : ℝ} (hb : b' < b) {g : H} (hg : J (J g) = x 0 - q (x 0)) :
    ∃ L, 0 ≤ L ∧ ∀ t h, 0 ≤ t → 0 ≤ h → t + h ≤ b' → ‖x (t + h) - x t‖ ≤ L * h := by
  have hxc : ContinuousOn x (Icc 0 b') := hx.cont.mono fun s hs => ⟨hs.1, hs.2.trans_lt hb⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨K, hK, hKb⟩ := hq.bound b' M
  obtain ⟨A, hA, hgron⟩ := levels_gronwall H K b' hK
  obtain ⟨L, hL, hLb⟩ := levels_lipschitz_zero hF hq hx hb hg
  refine ⟨A * L, by positivity, fun t h ht hh hth => ?_⟩
  have hc1 : ContinuousOn (fun s => x (h + s)) (Icc 0 (b' - h)) :=
    hxc.comp (by fun_prop) fun s hs => ⟨add_nonneg hh hs.1, by linarith [hs.2]⟩
  have hc2 : ContinuousOn x (Icc 0 (b' - h)) := hxc.mono (Icc_subset_Icc_right (by linarith))
  have := hgron (b' - h) (L * h) (fun s => ‖x (h + s) - x s‖)
    (fun t s => D (t - s) (q (x (h + s)) - q (x s))) (by linarith) (by positivity)
    (hc1.sub hc2).norm (fun _ _ => norm_nonneg _)
    (fun t ht => by
      have h1 : x (h + t) - x t = T t (x h - x 0)
          + ∫ s in (0 : ℝ)..t, D (t - s) (q (x (h + s)) - q (x s)) := by
        simp only [map_sub]
        rw [intervalIntegral.integral_sub
          (levels_source_integrable hF hq ht.1 (hc1.mono (Icc_subset_Icc_right ht.2)))
          (levels_source_integrable hF hq ht.1 (hc2.mono (Icc_subset_Icc_right ht.2))),
          levels_restart hF hq hx hh ht.1 (by linarith [ht.2])]
        nth_rewrite 1 [hx.eq t ⟨ht.1, by linarith [ht.2]⟩]
        abel
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      gcongr
      exact (levels_T_norm hF ht.1 _).trans (hLb h ⟨hh, by linarith⟩))
    (fun t ht s hs => hKb (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩ _ _
      (hM _ ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)
      (hM s ⟨hs.1, by linarith [hs.2, ht.2]⟩)) t ⟨ht, by linarith⟩
  rw [add_comm t h]
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The increment of the solution, up to an error of higher order. -/
theorem levels_remainder {b' : ℝ} (hb : b' < b) {g : H} (hg : J (J g) = x 0 - q (x 0)) :
    ∃ A, 0 ≤ A ∧ ∀ t h, 0 ≤ t → 0 ≤ h → t + h ≤ b' →
      ‖x (t + h) - x t + ((x t - q (x t)) - T h (x t - q (x t)))‖ ≤ A * h * h ^ (1 / 4 : ℝ) := by
  have hxc : ContinuousOn x (Icc 0 b') := hx.cont.mono fun s hs => ⟨hs.1, hs.2.trans_lt hb⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨K, hK, hKb⟩ := hq.bound b' M
  obtain ⟨L, hL, hLb⟩ := levels_lipschitz hF hq hx hb hg
  refine ⟨4 * (K * L), by positivity, fun t h ht hh hth => ?_⟩
  rw [levels_step hF hq hx ht hh (by linarith)]
  refine (levels_small_integral (c := K * (L * h)) hh fun s hs => ?_).trans_eq (by ring)
  have h1 := hKb (h - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (x (t + s)) (x t)
    (hM _ ⟨add_nonneg ht hs.1, by linarith [hs.2]⟩) (hM t ⟨ht, by linarith⟩)
  have h2 : ‖x (t + s) - x t‖ ≤ L * h :=
    (hLb t s ht hs.1 (by linarith [hs.2])).trans (mul_le_mul_of_nonneg_left hs.2.le hL)
  have h3 : 0 ≤ (h - s) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (by linarith [hs.2]) _
  calc _ ≤ _ := h1
    _ ≤ K * (h - s) ^ (-(3 / 4) : ℝ) * (L * h) := by gcongr
    _ = _ := by ring

/-- At every time the solution satisfies the stationary equation with a bounded velocity. -/
theorem levels_velocity {b' : ℝ} (hb : b' < b) {g₀ : H} (hg : J (J g₀) = x 0 - q (x 0)) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Ico 0 b', ∃ g, J (J g) = x t - q (x t) ∧ ‖g‖ ≤ M := by
  obtain ⟨A, hA, hAb⟩ := levels_remainder hF hq hx hb hg
  obtain ⟨L, hL, hLb⟩ := levels_lipschitz hF hq hx hb hg
  refine ⟨L + A * (max b' 0) ^ (1 / 4 : ℝ), by positivity, fun t ht => ?_⟩
  set p := x t - q (x t) with hp
  refine levels_closed hF.J_symm hF.J_injective (by positivity) (F := 𝓝[>] (0 : ℝ))
    (G := fun h => h⁻¹ • (p - T h p)) ?_ ?_
  · have hpos : 0 < b' - t := by linarith [ht.2]
    filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
    have h1 := hAb t h ht.1 hh.1.le (by linarith [hh.2])
    have h2 := hLb t h ht.1 hh.1.le (by linarith [hh.2])
    have h3 := norm_sub_le (x (t + h) - x t + (p - T h p)) (x (t + h) - x t)
    rw [add_sub_cancel_left] at h3
    have h4 : h ^ (1 / 4 : ℝ) ≤ (max b' 0) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hh.1.le ((by linarith [hh.2, ht.1] : h ≤ b').trans (le_max_left _ _))
        (by norm_num)
    have h5 : A * h * h ^ (1 / 4 : ℝ) ≤ A * h * (max b' 0) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg hA hh.1.le)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.1.le, inv_mul_le_iff₀ hh.1]
    calc _ ≤ _ := h3
      _ ≤ A * h * (max b' 0) ^ (1 / 4 : ℝ) + L * h := add_le_add (h1.trans h5) h2
      _ = _ := by ring
  · have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (x := 0) (by simp)).1
      ((hF.T_deriv p 0 le_rfl).mono Ioi_subset_Ici_self)
    have h2 := h1.neg
    rw [neg_neg, hF.T_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : (0 : ℝ) < h := hh
    have h3 : J (J (p - T h p)) = J (J p) - T h (J (J p)) := by
      rw [map_sub, map_sub, ← hF.T_comm _ hh'.le, ← hF.T_comm _ hh'.le]
    rw [slope_def_module, hF.T_zero, sub_zero, map_smul, map_smul, h3, ← smul_neg, neg_sub]
    rfl

/-- The solution has a right derivative at every time. -/
theorem levels_right_deriv {g₀ : H} (hg₀ : J (J g₀) = x 0 - q (x 0)) {t : ℝ} (ht : t ∈ Ico 0 b)
    {g : H} (hg : J (J g) = x t - q (x t)) : HasDerivWithinAt x (-g) (Ioi t) t := by
  obtain ⟨b', htb, hbb⟩ := exists_between ht.2
  obtain ⟨A, hA, hAb⟩ := levels_remainder hF hq hx hbb hg₀
  have h1 : HasDerivWithinAt (fun s => T (s - t) (J (J g))) (-g) (Ioi t) t := by
    have h2 : HasDerivWithinAt (fun s => T s (J (J g))) (-g) (Ici 0) (t - t) := by
      have := hF.T_deriv g 0 le_rfl
      rw [hF.T_zero] at this
      rw [sub_self]
      exact this
    have h3 := h2.scomp (h := fun s => s - t) t
      (((hasDerivAt_id' t).sub_const t).hasDerivWithinAt (s := Ioi t))
      (fun s hs => by simpa using (mem_Ioi.1 hs).le)
    simpa [Function.comp_def] using h3
  have h2 : HasDerivWithinAt (fun s => x s - T (s - t) (J (J g))) 0 (Ioi t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have h3 : Tendsto (fun s : ℝ => A * (s - t) ^ (1 / 4 : ℝ)) (𝓝[>] t) (𝓝 0) := by
      have h4 : ContinuousAt (fun s : ℝ => A * (s - t) ^ (1 / 4 : ℝ)) t :=
        continuousAt_const.mul ((by fun_prop : ContinuousAt (fun s : ℝ => s - t) t).rpow_const
          (Or.inr (by norm_num)))
      have h5 := h4.tendsto
      simp only [sub_self] at h5
      rw [Real.zero_rpow (by norm_num), mul_zero] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [Ioo_mem_nhdsGT htb] with s hs
    have hst : 0 < s - t := by linarith [hs.1]
    have h6 := hAb t (s - t) ht.1 hst.le (by linarith [hs.2])
    rw [← hg, add_sub_cancel] at h6
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_of_nonneg hst.le,
      inv_mul_le_iff₀ hst, sub_self, hF.T_zero]
    refine (le_of_eq ?_).trans (h6.trans_eq (by ring))
    congr 1
    change x s - T (s - t) (J (J g)) - (x t - J (J g)) = _
    abel
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr (fun s _ => ?_) ?_ <;> simp

end Motion

end ClosedNS
