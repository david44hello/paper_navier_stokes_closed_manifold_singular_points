-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A differential inequality with integrable coefficients

If `E' + D ≤ a E + b` on `[0, T)` with nonnegative functions, and `a` and `b` have bounded
antiderivatives, then `E` is bounded and `D` has a bounded antiderivative.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

noncomputable section

namespace ClosedNS

/-- `f` has an antiderivative on `[0, T)` with values between zero and `K`. -/
def interior_Prim (T : ℝ) (f : ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ t ∈ Ico 0 T, HasDerivWithinAt F (f t) (Ico 0 T) t) ∧
    ∀ t ∈ Ico 0 T, 0 ≤ F t ∧ F t ≤ K

theorem interior_prim_add {T K K' : ℝ} {f g : ℝ → ℝ} (hf : interior_Prim T f K)
    (hg : interior_Prim T g K') : interior_Prim T (fun t => f t + g t) (K + K') := by
  obtain ⟨F, h1, h2⟩ := hf
  obtain ⟨F', h1', h2'⟩ := hg
  exact ⟨fun t => F t + F' t, fun t ht => (h1 t ht).add (h1' t ht), fun t ht =>
    ⟨add_nonneg (h2 t ht).1 (h2' t ht).1, add_le_add (h2 t ht).2 (h2' t ht).2⟩⟩

theorem interior_prim_mul {T K c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ} (hf : interior_Prim T f K) :
    interior_Prim T (fun t => c * f t) (c * K) := by
  obtain ⟨F, h1, h2⟩ := hf
  exact ⟨fun t => c * F t, fun t ht => (h1 t ht).const_mul c, fun t ht =>
    ⟨mul_nonneg hc (h2 t ht).1, mul_le_mul_of_nonneg_left (h2 t ht).2 hc⟩⟩

theorem interior_prim_const {T c : ℝ} (hc : 0 ≤ c) : interior_Prim T (fun _ => c) (c * T) := by
  refine ⟨fun t => c * t, fun t _ => ?_, fun t ht =>
    ⟨mul_nonneg hc ht.1, mul_le_mul_of_nonneg_left ht.2.le hc⟩⟩
  simpa using (hasDerivWithinAt_id t (Ico 0 T)).const_mul c

/-- The powers `(T - t)^(s - 1)` with `0 < s` are integrable up to the final time. -/
theorem interior_prim_rpow {T s : ℝ} (hs : 0 < s) :
    interior_Prim T (fun t => (T - t) ^ (s - 1)) (T ^ s / s) := by
  refine ⟨fun t => (T ^ s - (T - t) ^ s) / s, fun t ht => ?_, fun t ht => ?_⟩
  · have h0 : 0 < T - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun t => T - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub T
    have h2 := ((h1.rpow_const (p := s) (Or.inl h0.ne')).const_sub (T ^ s)).div_const s
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    field_simp
  · have h0 : 0 < T - t := by linarith [ht.2]
    have h1 : (T - t) ^ s ≤ T ^ s := Real.rpow_le_rpow h0.le (by linarith [ht.1]) hs.le
    have h2 : 0 ≤ (T - t) ^ s := Real.rpow_nonneg h0.le _
    exact ⟨div_nonneg (by linarith) hs.le, div_le_div_of_nonneg_right (by linarith) hs.le⟩

/-- A continuous function on `[0, T)` has an antiderivative that vanishes at zero. -/
theorem interior_exists_prim {T : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ico 0 T)) :
    ∃ F : ℝ → ℝ, F 0 = 0 ∧ ∀ t ∈ Ico 0 T, HasDerivWithinAt F (f t) (Ico 0 T) t := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨fun _ => 0, rfl, fun t ht => absurd (ht.1.trans_lt ht.2) (not_lt.2 hT)⟩
  set g : ℝ → ℝ := fun t => f (max 0 t) with hg
  have hgc : ContinuousOn g (Iio T) :=
    hf.comp (continuous_const.max continuous_id).continuousOn fun t ht =>
      ⟨le_max_left _ _, max_lt hT ht⟩
  refine ⟨fun t => ∫ s in (0 : ℝ)..t, g s, by simp, fun t ht => ?_⟩
  have h1 : IntervalIntegrable g volume 0 t := by
    refine ContinuousOn.intervalIntegrable (hgc.mono ?_)
    rw [uIcc_of_le ht.1]
    exact fun s hs => hs.2.trans_lt ht.2
  have h2 := intervalIntegral.integral_hasDerivAt_right h1
    (hgc.stronglyMeasurableAtFilter isOpen_Iio t ht.2) (hgc.continuousAt (Iio_mem_nhds ht.2))
  have h3 : g t = f t := by simp [hg, ht.1]
  rw [h3] at h2
  exact h2.hasDerivWithinAt

theorem interior_antitone {T : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ico 0 T) t) (h : ∀ t ∈ Ico 0 T, f' t ≤ 0) :
    ∀ t ∈ Ico 0 T, f t ≤ f 0 := by
  have hanti : AntitoneOn f (Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
      (fun t ht => (hf t ht).continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).mono interior_subset) fun t ht =>
        h t (interior_subset ht)
  intro t ht
  exact hanti ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1

/-- The inequality of Gronwall with integrable coefficients. -/
theorem interior_gronwall {T Ka Kb : ℝ} {e e' d a b : ℝ → ℝ}
    (he : ∀ t ∈ Ico 0 T, HasDerivWithinAt e (e' t) (Ico 0 T) t) (he0 : ∀ t ∈ Ico 0 T, 0 ≤ e t)
    (hd : ContinuousOn d (Ico 0 T)) (hd0 : ∀ t ∈ Ico 0 T, 0 ≤ d t)
    (ha : interior_Prim T a Ka) (ha0 : ∀ t ∈ Ico 0 T, 0 ≤ a t)
    (hb : interior_Prim T b Kb) (hb0 : ∀ t ∈ Ico 0 T, 0 ≤ b t)
    (h : ∀ t ∈ Ico 0 T, e' t + d t ≤ a t * e t + b t) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ t ∈ Ico 0 T, e t ≤ K) ∧ interior_Prim T d K := by
  rcases le_or_gt T 0 with hT | hT
  · have h0 : ∀ t, t ∉ Ico 0 T := fun t ht => absurd (ht.1.trans_lt ht.2) (not_lt.2 hT)
    exact ⟨0, le_rfl, fun t ht => absurd ht (h0 t), fun _ => 0, fun t ht => absurd ht (h0 t),
      fun t ht => absurd ht (h0 t)⟩
  obtain ⟨Fa, hFa, hFa'⟩ := ha
  obtain ⟨Fb, hFb, hFb'⟩ := hb
  have hz : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hKa : 0 ≤ Ka := (hFa' 0 hz).1.trans (hFa' 0 hz).2
  have hKb : 0 ≤ Kb := (hFb' 0 hz).1.trans (hFb' 0 hz).2
  have he00 := he0 0 hz
  set K₁ : ℝ := Real.exp Ka * (e 0 + Kb) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hE : ∀ t ∈ Ico 0 T, e t ≤ K₁ := by
    intro t ht
    have h1 := interior_antitone (f := fun s => Real.exp (- Fa s) * e s - Fb s)
      (f' := fun s => Real.exp (- Fa s) * (- a s) * e s + Real.exp (- Fa s) * e' s - b s)
      (fun s hs => (((hFa s hs).neg.exp).mul (he s hs)).sub (hFb s hs)) (fun s hs => ?_) t ht
    · have h2 : Real.exp (- Fa t) * e t ≤ e 0 + Kb := by
        have h3 : Real.exp (- Fa 0) * e 0 ≤ e 0 := by
          refine mul_le_of_le_one_left he00 (Real.exp_le_one_iff.2 ?_)
          linarith [(hFa' 0 hz).1]
        linarith [(hFb' t ht).2, (hFb' 0 hz).1]
      calc e t = Real.exp (Fa t) * (Real.exp (- Fa t) * e t) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp Ka * (e 0 + Kb) := by
            refine mul_le_mul (Real.exp_le_exp.2 (hFa' t ht).2) h2 ?_ (Real.exp_pos _).le
            exact mul_nonneg (Real.exp_pos _).le (he0 t ht)
    · have h1 : Real.exp (- Fa s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [(hFa' s hs).1])
      have h2 := Real.exp_pos (- Fa s)
      have h3 := h s hs
      have h4 := hd0 s hs
      have h5 : Real.exp (- Fa s) * (e' s - a s * e s) ≤ Real.exp (- Fa s) * b s :=
        mul_le_mul_of_nonneg_left (by linarith) h2.le
      have h6 : Real.exp (- Fa s) * b s ≤ 1 * b s := mul_le_mul_of_nonneg_right h1 (hb0 s hs)
      linarith
  obtain ⟨Fd, hFd0, hFd⟩ := interior_exists_prim hd
  set K : ℝ := e 0 + K₁ * Ka + Kb + K₁ with hK
  refine ⟨K, by positivity, fun t ht => (hE t ht).trans ?_, Fd, hFd, fun t ht => ⟨?_, ?_⟩⟩
  · have : 0 ≤ K₁ * Ka := mul_nonneg hK₁0 hKa
    rw [hK]
    linarith
  · have h1 := interior_antitone (f := fun s => - Fd s) (f' := fun s => - d s)
      (fun s hs => (hFd s hs).neg) (fun s hs => by linarith [hd0 s hs]) t ht
    simp only [hFd0] at h1
    linarith
  · have h1 := interior_antitone (f := fun s => e s + Fd s - K₁ * Fa s - Fb s)
      (f' := fun s => e' s + d s - K₁ * a s - b s)
      (fun s hs => (((he s hs).add (hFd s hs)).sub ((hFa s hs).const_mul K₁)).sub (hFb s hs))
      (fun s hs => ?_) t ht
    · simp only [hFd0] at h1
      have h2 : K₁ * Fa t ≤ K₁ * Ka := mul_le_mul_of_nonneg_left (hFa' t ht).2 hK₁0
      have h3 : 0 ≤ K₁ * Fa 0 := mul_nonneg hK₁0 (hFa' 0 hz).1
      rw [hK]
      linarith [he0 t ht, (hFb' t ht).2, (hFb' 0 hz).1]
    · have h2 : a s * e s ≤ a s * K₁ := mul_le_mul_of_nonneg_left (hE s hs) (ha0 s hs)
      have h3 := h s hs
      linarith

end ClosedNS
