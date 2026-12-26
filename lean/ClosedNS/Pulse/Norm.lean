-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Decay
public import ClosedNS.Flat.Pieces

/-!
# Square integrals over a ball

The square integral norm over a ball of a field that is continuous on the closed ball, with
the inequalities of Minkowski and of Cauchy and Schwarz.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace

noncomputable section

namespace ClosedNS

/-- The square integral norm over the ball of radius `r`. -/
def pulse_n {F : Type*} [NormedAddCommGroup F] (r : ℝ) (f : E → F) : ℝ :=
  √(∫ y in ball (0 : E) r, ‖f y‖ ^ 2)

section

variable {F F₁ F₂ F₃ : Type*} [NormedAddCommGroup F] [NormedAddCommGroup F₁]
  [NormedAddCommGroup F₂] [NormedAddCommGroup F₃] {r : ℝ}

theorem pulse_n_nonneg (f : E → F) : 0 ≤ pulse_n r f := Real.sqrt_nonneg _

theorem pulse_n_sq (f : E → F) : pulse_n r f ^ 2 = ∫ y in ball (0 : E) r, ‖f y‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => by positivity)

theorem pulse_n_int {f : E → F} (hf : ContinuousOn f (closedBall 0 r)) :
    IntegrableOn (fun y => ‖f y‖ ^ 2) (ball (0 : E) r) :=
  ((hf.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem pulse_n_norm (f : E → F) : pulse_n r (fun y => ‖f y‖) = pulse_n r f := by
  simp [pulse_n]

/-- Monotonicity. -/
theorem pulse_n_mono {f : E → F} {g : E → F₁} (hf : ContinuousOn f (closedBall 0 r))
    (hg : ContinuousOn g (closedBall 0 r)) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ y ∈ ball (0 : E) r, ‖f y‖ ≤ a * ‖g y‖) : pulse_n r f ≤ a * pulse_n r g := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg ha (pulse_n_nonneg g), ?_⟩
  rw [mul_pow, pulse_n_sq, ← integral_const_mul]
  refine setIntegral_mono_on (pulse_n_int hf) ((pulse_n_int hg).const_mul _) measurableSet_ball
    fun y hy => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h y hy) 2

/-- The inequality of Minkowski for the sum of the lengths. -/
theorem pulse_n_add {f : E → F} {g : E → F₁} (hf : ContinuousOn f (closedBall 0 r))
    (hg : ContinuousOn g (closedBall 0 r)) :
    pulse_n r (fun y => ‖f y‖ + ‖g y‖) ≤ pulse_n r f + pulse_n r g := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (pulse_n_nonneg f) (pulse_n_nonneg g), ?_⟩
  obtain ⟨h1, h2⟩ := defect_cs (S := ball (0 : E) r) (f := fun y => ‖f y‖) (g := fun y => ‖g y‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    ((hf.norm.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    ((hg.norm.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    (pulse_n_int hf) (pulse_n_int hg)
  have h3 : ∀ y, ‖‖f y‖ + ‖g y‖‖ ^ 2 = ‖f y‖ ^ 2 + 2 * (‖f y‖ * ‖g y‖) + ‖g y‖ ^ 2 := fun y => by
    rw [Real.norm_of_nonneg (by positivity)]; ring
  simp only [h3]
  have h4 := integral_add ((pulse_n_int hf).add (h1.const_mul 2)) (pulse_n_int hg)
  have h5 := integral_add (pulse_n_int hf) (h1.const_mul 2)
  simp only [Pi.add_apply] at h4 h5
  rw [h4, h5, integral_const_mul, add_sq, pulse_n_sq, pulse_n_sq]
  have h6 : ∫ y in ball (0 : E) r, ‖f y‖ * ‖g y‖ ≤ pulse_n r f * pulse_n r g := h2
  linarith

/-- A field bounded by two others. -/
theorem pulse_n_le₂ {f : E → F} {g : E → F₁} {h : E → F₂} (hf : ContinuousOn f (closedBall 0 r))
    (hg : ContinuousOn g (closedBall 0 r)) (hh : ContinuousOn h (closedBall 0 r)) {a : ℝ}
    (ha : 0 ≤ a) (hb : ∀ y ∈ ball (0 : E) r, ‖f y‖ ≤ a * (‖g y‖ + ‖h y‖)) :
    pulse_n r f ≤ a * (pulse_n r g + pulse_n r h) := by
  refine (pulse_n_mono (g := fun y => ‖g y‖ + ‖h y‖) hf (hg.norm.add hh.norm) ha fun y hy => ?_).trans
    (mul_le_mul_of_nonneg_left (pulse_n_add hg hh) ha)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hb y hy

/-- A field bounded by three others. -/
theorem pulse_n_le₃ {f : E → F} {g : E → F₁} {h : E → F₂} {k : E → F₃}
    (hf : ContinuousOn f (closedBall 0 r)) (hg : ContinuousOn g (closedBall 0 r))
    (hh : ContinuousOn h (closedBall 0 r)) (hk : ContinuousOn k (closedBall 0 r)) {a : ℝ}
    (ha : 0 ≤ a) (hb : ∀ y ∈ ball (0 : E) r, ‖f y‖ ≤ a * (‖g y‖ + ‖h y‖ + ‖k y‖)) :
    pulse_n r f ≤ a * (pulse_n r g + pulse_n r h + pulse_n r k) := by
  have h1 := pulse_n_le₂ (g := fun y => ‖g y‖ + ‖h y‖) hf (hg.norm.add hh.norm) hk ha fun y hy => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb y hy
  exact h1.trans (by gcongr; exact pulse_n_add hg hh)

/-- A larger ball gives a larger norm. -/
theorem pulse_n_ball {r' : ℝ} (hr : r ≤ r') {f : E → F} (hf : ContinuousOn f (closedBall 0 r')) :
    pulse_n r f ≤ pulse_n r' f :=
  Real.sqrt_le_sqrt (setIntegral_mono_set (pulse_n_int hf) (Eventually.of_forall fun _ => by
    positivity) (Eventually.of_forall fun _ hy => ball_subset_ball hr hy))

end

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {r : ℝ}

/-- The pairing over a larger ball of a field that vanishes off the ball of radius `r`. -/
theorem pulse_n_pair {ρ : ℝ} (hr : r < ρ) {f g : E → F} (hf : ContinuousOn f (closedBall 0 r))
    (hg : ContinuousOn g (closedBall 0 r)) (h0 : ∀ y ∉ ball (0 : E) r, f y = 0) :
    |∫ y in ball (0 : E) ρ, ⟪f y, g y⟫_ℝ| ≤ pulse_n r f * pulse_n r g := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
    (ball_subset_ball hr.le) fun y hy => by rw [h0 y hy.2, inner_zero_left]]
  obtain ⟨h1, h2⟩ := defect_cs (S := ball (0 : E) r) (f := fun y => ‖f y‖) (g := fun y => ‖g y‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    ((hf.norm.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    ((hg.norm.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    (pulse_n_int hf) (pulse_n_int hg)
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le h1 (Eventually.of_forall fun y => norm_inner_le_norm _ _)).trans
    h2

theorem pulse_norm_sq {μ : Measure E} (a : Lp F 2 μ) : ‖a‖ ^ 2 = ∫ y, ‖a y‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun y => real_inner_self_eq_norm_sq _)

theorem pulse_norm_int (a : Lp F 2 (volume : Measure E)) :
    Integrable (fun y => ‖a y‖ ^ 2) (volume : Measure E) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).1 (Lp.memLp a)

/-- The norm over a ball is at most the norm of the class. -/
theorem pulse_n_le_norm {a : Lp F 2 (volume : Measure E)} {f : E → F} (h : ⇑a =ᵐ[volume] f) :
    pulse_n r f ≤ ‖a‖ := by
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  rw [pulse_norm_sq]
  have h1 : ∫ y in ball (0 : E) r, ‖f y‖ ^ 2 = ∫ y in ball (0 : E) r, ‖a y‖ ^ 2 :=
    integral_congr_ae (ae_restrict_of_ae (h.mono fun y hy => by simp only [hy]))
  rw [h1]
  exact setIntegral_le_integral (pulse_norm_int a) (Eventually.of_forall fun _ => by positivity)

/-- The norm over a ball is the norm of the class if the field vanishes off the ball. -/
theorem pulse_norm_eq_n {a : Lp F 2 (volume : Measure E)} {f : E → F} (h : ⇑a =ᵐ[volume] f)
    (h0 : ∀ y ∉ ball (0 : E) r, f y = 0) : ‖a‖ = pulse_n r f := by
  have h1 : ‖a‖ ^ 2 = pulse_n r f ^ 2 := by
    rw [pulse_norm_sq, pulse_n_sq, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [h0 y hy]]
    exact integral_congr_ae (h.mono fun y hy => by simp only [hy])
  exact (sq_eq_sq₀ (norm_nonneg _) (pulse_n_nonneg _)).1 h1

/-- The norm over a ball from a bound of the square integral norm. -/
theorem pulse_n_of_eLpNorm {f : E → F} (hf : AEStronglyMeasurable f (volume : Measure E)) {c : ℝ}
    (hc : 0 ≤ c) (h : eLpNorm f 2 volume ≤ ENNReal.ofReal c) : pulse_n r f ≤ c := by
  have hm : MemLp f 2 (volume : Measure E) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt ENNReal.ofReal_lt_top)
  refine (pulse_n_le_norm (r := r) hm.coeFn_toLp).trans ?_
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hc h

/-- On a ball the norm of `L⁶` controls the square integral norm. -/
theorem pulse_n_six (r : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : Lp F 6 (volume : Measure E)) (f : E → F),
    Continuous f → ⇑u =ᵐ[volume] f → pulse_n r f ≤ K * ‖u‖ := by
  set μ : Measure E := volume.restrict (ball (0 : E) r) with hμ
  set k : ℝ≥0∞ := μ univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) with hk
  have hkt : k ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [hμ, Measure.restrict_apply_univ]
    exact measure_ball_lt_top.ne
  refine ⟨k.toReal, ENNReal.toReal_nonneg, fun u f hf hu => ?_⟩
  have h1 : eLpNorm f 2 μ ≤ eLpNorm f 6 μ * k :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hf.aestronglyMeasurable
  have h2 : eLpNorm f 6 μ ≤ eLpNorm u 6 volume := by
    rw [eLpNorm_congr_ae hu]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h3 : eLpNorm f 2 μ ≤ eLpNorm u 6 volume * k := h1.trans (by gcongr)
  have h4 : eLpNorm (⇑u) 6 volume * k ≠ ⊤ := ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) hkt
  have hm : MemLp f 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h3.trans_lt h4.lt_top)
  have h5 : pulse_n r f = ‖hm.toLp f‖ := by
    refine (sq_eq_sq₀ (pulse_n_nonneg _) (norm_nonneg _)).1 ?_
    rw [pulse_n_sq, pulse_norm_sq]
    exact (integral_congr_ae (hm.coeFn_toLp.mono fun y hy => by simp only [hy])).symm
  rw [h5, Lp.norm_toLp, Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono h4 h3

end Inner

end ClosedNS
