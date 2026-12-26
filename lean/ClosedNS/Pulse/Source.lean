-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.Path
public import ClosedNS.ChartSource
public import ClosedNS.Defect.Weak

/-!
# The linearized source in the chart and the flat source

The source linearized about a field `a` with support in the ball, for a field `v` in the chart,
differs from `- (a · ∇ v + v · ∇ a)` by products of the metric error with first derivatives.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- The transport terms are the rotation terms plus a gradient. -/
theorem pulse_adv_eq {a v : E → E} (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) (x : E) :
    cross (Flat.curl a x) (v x) + cross (Flat.curl v x) (a x)
      + Flat.heatPot_gradS (fun z => ⟪a z, v z⟫_ℝ) x
      = fderiv ℝ a x (v x) + fderiv ℝ v x (a x) := by
  have hda := (ha.differentiable (by simp) x).hasFDerivAt
  have hdv := (hv.differentiable (by simp) x).hasFDerivAt
  have hg : ∀ w, fderiv ℝ (fun z => ⟪a z, v z⟫_ℝ) x w
      = ⟪a x, fderiv ℝ v x w⟫_ℝ + ⟪fderiv ℝ a x w, v x⟫_ℝ := fun w => by
    rw [(hda.inner ℝ hdv).fderiv]
    simp [fderivInnerCLM_apply]
  rw [Flat.heatPot_apply_sum (fderiv ℝ a x) (v x), Flat.heatPot_apply_sum (fderiv ℝ v x) (a x)]
  ext k
  have hgk : ∀ k : Fin 3, Flat.heatPot_gradS (fun z => ⟪a z, v z⟫_ℝ) x k
      = ⟪a x, fderiv ℝ v x (Flat.ee k)⟫_ℝ + ⟪fderiv ℝ a x (Flat.ee k), v x⟫_ℝ := fun k => by
    rw [← hg]; rfl
  simp only [PiLp.add_apply, hgk, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul]
  fin_cases k <;> simp [cross, Flat.curl, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

variable {ℓ ρ κ R B : ℝ} {W : E → E →L[ℝ] E} {m : E → ℝ}

/-- The constant of the source comparison. -/
def pulse_Ks (B : ℝ) : ℝ := ‖Flat.cutoff_cross‖
  * (3 * ‖Flat.pulse_curlL‖ + 12 * ‖Flat.pulse_curlL‖ * B + 12 * ‖Flat.pulse_curlL‖)

theorem pulse_Ks_nonneg (hB : 0 ≤ B) : 0 ≤ pulse_Ks B := by
  have h1 := norm_nonneg Flat.pulse_curlL
  have h2 := norm_nonneg Flat.cutoff_cross
  unfold pulse_Ks
  positivity

/-- The pointwise comparison of the rotation terms. -/
theorem pulse_source_point (hs : pulse_Size ℓ ρ κ R B W m) {a v : E → E} (ha : ContDiff ℝ ∞ a)
    (hv : ContDiff ℝ ∞ v) {y : E} (hy : y ∈ ball (0 : E) (3 * R)) :
    ‖m y • (cross (Flat.curl (fun z => W z (a z)) y) (v y)
        + cross (Flat.curl (fun z => W z (v z)) y) (a y))
      - (cross (Flat.curl a y) (v y) + cross (Flat.curl v y) (a y))‖
      ≤ pulse_Ks B * (κ * (3 * R)) * ((‖a y‖ + ‖Flat.grad a y‖) * ‖v y‖
        + (‖v y‖ + ‖Flat.grad v y‖) * ‖a y‖) := by
  have hR := hs.hR0
  have hB0 := hs.hB0
  have hL0 := norm_nonneg Flat.pulse_curlL
  have hX0 := norm_nonneg Flat.cutoff_cross
  have hk0 : 0 ≤ κ * (3 * R) := mul_nonneg hs.hκ (by linarith)
  have hkB := hs.hB
  have hy' := hs.mem hy
  have hm : ‖m y - 1‖ ≤ κ * (3 * R) :=
    (hs.hW.dens y hy').trans (mul_le_mul_of_nonneg_left (hs.le hy) hs.hκ)
  have key : ∀ {f : E → E}, ContDiff ℝ ∞ f →
      ‖Flat.curl (fun z => (W z - 1) (f z)) y‖
        ≤ 12 * ‖Flat.pulse_curlL‖ * (κ * (3 * R)) * (‖f y‖ + ‖Flat.grad f y‖) ∧
      Flat.curl (fun z => W z (f z)) y
        = Flat.curl f y + Flat.curl (fun z => (W z - 1) (f z)) y ∧
      ‖Flat.curl f y‖ ≤ 3 * ‖Flat.pulse_curlL‖ * (‖f y‖ + ‖Flat.grad f y‖) := by
    intro f hf
    refine ⟨(pulse_metric_point hs.hW hs.hκ hy' (hs.le hy) hs.hD hs.hB hf.contDiffOn).2.2, ?_, ?_⟩
    · have e3 : (fun z => W z (f z)) = fun z => f z + (W z - 1) (f z) := by
        funext z; simp
      rw [e3]
      refine defect_curl_add (hf.differentiable (by simp) y) ?_
      exact (((hs.hW.smooth_W.sub contDiffOn_const).clm_apply
        hf.contDiffOn).contDiffAt (isOpen_ball.mem_nhds hy')).differentiableAt (by simp)
    · rw [Flat.pulse_curl_eq]
      calc _ ≤ ‖Flat.pulse_curlL‖ * (3 * ‖Flat.grad f y‖) :=
            (Flat.pulse_curlL.le_opNorm _).trans (by gcongr; exact Flat.flow_norm_fderiv_le f y)
        _ ≤ _ := by nlinarith [norm_nonneg (f y), mul_nonneg hL0 (norm_nonneg (f y))]
  obtain ⟨a1, a2, a3⟩ := key ha
  obtain ⟨v1, v2, v3⟩ := key hv
  rw [a2, v2]
  generalize Flat.curl (fun z => (W z - 1) (a z)) y = Ea at a1 ⊢
  generalize Flat.curl (fun z => (W z - 1) (v z)) y = Ev at v1 ⊢
  generalize Flat.curl a y = ca at a3 ⊢
  generalize Flat.curl v y = cv at v3 ⊢
  have hP : 0 ≤ ‖a y‖ + ‖Flat.grad a y‖ := by positivity
  have hQ : 0 ≤ ‖v y‖ + ‖Flat.grad v y‖ := by positivity
  rw [pulse_Ks]
  generalize ‖a y‖ + ‖Flat.grad a y‖ = P at a1 a3 hP ⊢
  generalize ‖v y‖ + ‖Flat.grad v y‖ = Q at v1 v3 hQ ⊢
  generalize κ * (3 * R) = k at a1 v1 hm hk0 hkB ⊢
  generalize ‖Flat.pulse_curlL‖ = L at a1 a3 v1 v3 hL0 ⊢
  have hsplit : m y • (cross (ca + Ea) (v y) + cross (cv + Ev) (a y))
      - (cross ca (v y) + cross cv (a y))
      = (m y - 1) • (cross (ca + Ea) (v y) + cross (cv + Ev) (a y))
        + (cross Ea (v y) + cross Ev (a y)) := by
    simp only [defect_cross_eq, map_add, _root_.add_apply]
    module
  have hc : ∀ {u w : E} {b : ℝ}, ‖u‖ ≤ b → ‖cross u w‖ ≤ ‖Flat.cutoff_cross‖ * b * ‖w‖ :=
    fun hu => (defect_cross_le _ _).trans (by gcongr)
  have b1 : ‖ca + Ea‖ ≤ (3 * L + 12 * L * B) * P := by
    refine (norm_add_le _ _).trans ((add_le_add a3 a1).trans ?_)
    have : 12 * L * k * P ≤ 12 * L * B * P := by gcongr
    linarith
  have b2 : ‖cv + Ev‖ ≤ (3 * L + 12 * L * B) * Q := by
    refine (norm_add_le _ _).trans ((add_le_add v3 v1).trans ?_)
    have : 12 * L * k * Q ≤ 12 * L * B * Q := by gcongr
    linarith
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have c1 := (norm_add_le (cross (ca + Ea) (v y)) (cross (cv + Ev) (a y))).trans
    (add_le_add (hc b1) (hc b2))
  have c2 := (norm_add_le (cross Ea (v y)) (cross Ev (a y))).trans (add_le_add (hc a1) (hc v1))
  calc _ ≤ k * (‖Flat.cutoff_cross‖ * ((3 * L + 12 * L * B) * P) * ‖v y‖
        + ‖Flat.cutoff_cross‖ * ((3 * L + 12 * L * B) * Q) * ‖a y‖)
        + (‖Flat.cutoff_cross‖ * (12 * L * k * P) * ‖v y‖
          + ‖Flat.cutoff_cross‖ * (12 * L * k * Q) * ‖a y‖) :=
        add_le_add (mul_le_mul hm c1 (norm_nonneg _) hk0) c2
    _ = _ := by ring

/-! ### Hölder's inequality -/

/-- The product of the lengths of a class in `L²` and a class in `L⁶`. -/
theorem pulse_prod {F : Type} [NormedAddCommGroup F] (f : Lp F 2 (volume : Measure E))
    (u : Flat.L6) : ∃ P : Lp ℝ (3 / 2) (volume : Measure E),
      (⇑P =ᵐ[volume] fun x => ‖u x‖ * ‖f x‖) ∧ ‖P‖ ≤ ‖u‖ * ‖f‖ := by
  have := Flat.response_holderTriple
  have hu : MemLp (fun x => ‖u x‖) 6 (volume : Measure E) := (Lp.memLp u).norm
  have hf : MemLp (fun x => ‖f x‖) 2 (volume : Measure E) := (Lp.memLp f).norm
  have h1 : eLpNorm (fun x => ‖u x‖ * ‖f x‖) (3 / 2) (volume : Measure E)
      ≤ eLpNorm (fun x => ‖u x‖) 6 volume * eLpNorm (fun x => ‖f x‖) 2 volume :=
    eLpNorm_smul_le_mul_eLpNorm (p := 6) (q := 2) (r := 3 / 2) hu.aestronglyMeasurable
      hf.aestronglyMeasurable
  have h2 : MemLp (fun x => ‖u x‖ * ‖f x‖) (3 / 2) (volume : Measure E) :=
    (memLp_iff_eLpNorm_of_ne_zero (by simp)).2
      (h1.trans_lt (ENNReal.mul_lt_top hu.eLpNorm_lt_top hf.eLpNorm_lt_top))
  refine ⟨h2.toLp _, h2.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) (Lp.eLpNorm_ne_top f)) ?_
  rwa [eLpNorm_norm _ (Lp.aestronglyMeasurable u), eLpNorm_norm _ (Lp.aestronglyMeasurable f)] at h1

/-- The norm in `L^{3/2}` of a class that is bounded by three products. -/
theorem pulse_prod_bound {T : Flat.L32} {c : ℝ} (hc : 0 ≤ c) (u u' : Flat.L6) (b : Flat.L2)
    (g g' : Flat.L2G) (h : ∀ᵐ x ∂(volume : Measure E), ‖T x‖
      ≤ c * (2 * (‖u x‖ * ‖b x‖) + ‖u x‖ * ‖g x‖ + ‖u' x‖ * ‖g' x‖)) :
    ‖T‖ ≤ c * (2 * (‖u‖ * ‖b‖) + ‖u‖ * ‖g‖ + ‖u'‖ * ‖g'‖) := by
  obtain ⟨P₁, h₁, n₁⟩ := pulse_prod b u
  obtain ⟨P₂, h₂, n₂⟩ := pulse_prod g u
  obtain ⟨P₃, h₃, n₃⟩ := pulse_prod g' u'
  have h4 : ‖T‖ ≤ c * ‖(2 : ℝ) • P₁ + P₂ + P₃‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h, h₁, h₂, h₃, Lp.coeFn_add ((2 : ℝ) • P₁ + P₂) P₃,
      Lp.coeFn_add ((2 : ℝ) • P₁) P₂, Lp.coeFn_smul (2 : ℝ) P₁] with x e e1 e2 e3 e4 e5 e6
    rw [e4, Pi.add_apply, e5, Pi.add_apply, e6, Pi.smul_apply, e1, e2, e3, smul_eq_mul,
      Real.norm_of_nonneg (by positivity)]
    exact e
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ n₂)) n₃)
  rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  gcongr

end ClosedNS
