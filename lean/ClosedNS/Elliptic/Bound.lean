-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Elliptic.Form
public import ClosedNS.Elliptic.L2
public import ClosedNS.LevelChart.ChartOp
public import ClosedNS.Rates.Push

/-!
# Convergence in a chart

Bounds of a field and its derivatives in a chart by the form, and the limit in a chart of a
sequence of smooth fields that is Cauchy in the norm of the form.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem elliptic_mul_lintegral (h : IsScaledChart p ℓ ρ A Φ G) {f : M → ℝ≥0∞} (hf : Measurable f)
    {g : E → ℝ≥0∞} {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ y ∈ ball (0 : E) ρ, g y ≤ ENNReal.ofReal K * f (Φ y)) :
    ∫⁻ y in ball (0 : E) ρ, g y ≤ ENNReal.ofReal (2 * K * (ℓ ^ 3)⁻¹) * ∫⁻ x, f x ∂(vol M) := by
  have hl := h.scale_pos
  have h1 : ∀ y ∈ ball (0 : E) ρ, g y ≤ ENNReal.ofReal (2 * K * (ℓ ^ 3)⁻¹)
      * (ENNReal.ofReal (ℓ ^ 3) * (f (Φ y) * ENNReal.ofReal (dens G y))) := by
    intro y hy
    refine (hg y hy).trans ?_
    have h2 : ENNReal.ofReal K ≤ ENNReal.ofReal (2 * K * (ℓ ^ 3)⁻¹) * ENNReal.ofReal (ℓ ^ 3)
        * ENNReal.ofReal (dens G y) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := ((chart_dens h).2 y hy).1
      have h4 : 2 * K * (ℓ ^ 3)⁻¹ * ℓ ^ 3 = 2 * K := by field_simp
      rw [h4]
      nlinarith
    calc _ ≤ ENNReal.ofReal (2 * K * (ℓ ^ 3)⁻¹) * ENNReal.ofReal (ℓ ^ 3)
        * ENNReal.ofReal (dens G y) * f (Φ y) := by gcongr
      _ = _ := by ring
  refine (setLIntegral_mono' measurableSet_ball h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← chart_lintegral h measurableSet_ball subset_rfl hf]
  gcongr
  exact Measure.restrict_le_self

/-- The form bounds the field and its derivatives in the chart. -/
theorem elliptic_chart_bound (h : IsScaledChart p ℓ ρ A Φ G) : ∃ C : ℝ, 0 < C ∧
    ∀ v : VF M, IsSmooth v →
      ∫⁻ y in ball (0 : E) ρ, ‖hat ℓ Φ G v y‖ₑ ^ 2 ≤ ENNReal.ofReal (C * elliptic_form v v) ∧
      ∫⁻ y in ball (0 : E) ρ, ‖Flat.grad (hat ℓ Φ G v) y‖ₑ ^ 2
        ≤ ENNReal.ofReal (C * elliptic_form v v) := by
  obtain ⟨C₁, hC₁, h₁⟩ := gaffney (M := M)
  obtain ⟨C₂, hC₂, h₂⟩ := chart_nablaSq (M := M)
  have hl := h.scale_pos
  have hA := h.const_pos
  set K₁ : ℝ := 2 * (16 / 3 * ℓ) * (ℓ ^ 3)⁻¹ with hK₁
  set K₂ : ℝ := 2 * (C₂ * ℓ ^ 3) * (ℓ ^ 3)⁻¹ with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨K₁ + (K₂ * C₁ + C₂ * (A * ℓ) ^ 2 * K₁), by positivity, fun v hv => ?_⟩
  have hF := elliptic_form_nonneg v
  have h3 : ∫⁻ y in ball (0 : E) ρ, ‖hat ℓ Φ G v y‖ₑ ^ 2
      ≤ ENNReal.ofReal (K₁ * elliptic_form v v) := by
    have h4 := elliptic_mul_lintegral h (f := fun x => ‖v x‖ₑ ^ 2)
      (g := fun y => ‖hat ℓ Φ G v y‖ₑ ^ 2) (K := 16 / 3 * ℓ)
      ((rates_enorm_continuous hv).measurable.pow_const 2) (by positivity) fun y hy => by
        rw [rates_enorm_sq, rates_enorm_sq, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 := mul_le_mul_of_nonneg_left (rates_chart_norm h v hy).1
          (by positivity : 0 ≤ 16 / 3 * ℓ)
        refine le_trans (le_of_eq ?_) h5
        field_simp
    refine h4.trans ?_
    have h5 : ∫⁻ x, ‖v x‖ₑ ^ 2 ∂(vol M) = ENNReal.ofReal (l2In v v) := rates_l2Sq_eq hv
    rw [h5, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (elliptic_l2_le_form v) (by positivity))
  have h6 : ∫⁻ y in ball (0 : E) ρ, ‖Flat.grad (hat ℓ Φ G v) y‖ₑ ^ 2
      ≤ ENNReal.ofReal ((K₂ * C₁ + C₂ * (A * ℓ) ^ 2 * K₁) * elliptic_form v v) := by
    have hm : Measurable (nablaSq v) := (rates_nablaSq_continuous hv).measurable
    have hmh : AEMeasurable (fun y => ENNReal.ofReal (C₂ * (A * ℓ) ^ 2) * ‖hat ℓ Φ G v y‖ₑ ^ 2)
        (volume.restrict (ball (0 : E) ρ)) :=
      ((((chart_hat_smooth h hv).continuousOn.aestronglyMeasurable
        measurableSet_ball).eNorm).pow_const 2).const_mul _
    have h7 : ∀ y ∈ ball (0 : E) ρ, ‖Flat.grad (hat ℓ Φ G v) y‖ₑ ^ 2
        ≤ ENNReal.ofReal (C₂ * ℓ ^ 3) * nablaSq v (Φ y)
          + ENNReal.ofReal (C₂ * (A * ℓ) ^ 2) * ‖hat ℓ Φ G v y‖ₑ ^ 2 := by
      intro y hy
      rw [rates_enorm_sq, rates_enorm_sq, ← ENNReal.ofReal_mul (by positivity)]
      exact (h₂ p ℓ ρ A Φ G h v hv y hy).2
    refine (setLIntegral_mono' measurableSet_ball h7).trans ?_
    rw [lintegral_add_right' _ hmh, lintegral_const_mul' (ENNReal.ofReal (C₂ * (A * ℓ) ^ 2)) _
      ENNReal.ofReal_ne_top]
    have h8 := elliptic_mul_lintegral h (f := nablaSq v)
      (g := fun y => ENNReal.ofReal (C₂ * ℓ ^ 3) * nablaSq v (Φ y)) (K := C₂ * ℓ ^ 3) hm
      (by positivity) fun y _ => le_rfl
    have h9 : ∫⁻ x, nablaSq v x ∂(vol M) ≤ ENNReal.ofReal (C₁ * elliptic_form v v) := by
      rw [← elliptic_form_full hv]
      exact h₁ v hv
    calc _ ≤ ENNReal.ofReal K₂ * ENNReal.ofReal (C₁ * elliptic_form v v)
          + ENNReal.ofReal (C₂ * (A * ℓ) ^ 2) * ENNReal.ofReal (K₁ * elliptic_form v v) := by
          gcongr
          exact h8.trans (by gcongr)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hX : 0 ≤ (K₂ * C₁ + C₂ * (A * ℓ) ^ 2 * K₁) * elliptic_form v v := by positivity
  have hY : 0 ≤ K₁ * elliptic_form v v := by positivity
  exact ⟨h3.trans (ENNReal.ofReal_le_ofReal (by linarith)),
    h6.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

theorem elliptic_hat_meas (h : IsScaledChart p ℓ ρ A Φ G) {v : VF M} (hv : IsSmooth v) :
    AEStronglyMeasurable (hat ℓ Φ G v) (volume.restrict (ball (0 : E) ρ)) ∧
      AEStronglyMeasurable (Flat.grad (hat ℓ Φ G v)) (volume.restrict (ball (0 : E) ρ)) := by
  have h1 := chart_hat_smooth h hv
  refine ⟨h1.continuousOn.aestronglyMeasurable measurableSet_ball,
    ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball⟩
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i =>
    ((Flat.levelChart_fderiv_smooth isOpen_ball h1).clm_apply contDiffOn_const).continuousOn)

theorem elliptic_hat_memLp (h : IsScaledChart p ℓ ρ A Φ G) {v : VF M} (hv : IsSmooth v) :
    MemLp (hat ℓ Φ G v) 2 (volume.restrict (ball (0 : E) ρ)) ∧
      MemLp (Flat.grad (hat ℓ Φ G v)) 2 (volume.restrict (ball (0 : E) ρ)) := by
  obtain ⟨C, hC, hb⟩ := elliptic_chart_bound h
  obtain ⟨h1, h2⟩ := hb v hv
  obtain ⟨m1, m2⟩ := elliptic_hat_meas h hv
  have key : ∀ t : ℝ≥0∞, t ^ 2 < (⊤ : ℝ≥0∞) → t < (⊤ : ℝ≥0∞) := fun t ht => by
    by_contra hn
    rw [not_lt_top_iff.1 hn] at ht
    simp at ht
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (key _ ?_),
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (key _ ?_)⟩
  · rw [Flat.elliptic_eLpNorm_sq m1]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  · rw [Flat.elliptic_eLpNorm_sq m2]
    exact h2.trans_lt ENNReal.ofReal_lt_top

theorem elliptic_grad_hat_sub (h : IsScaledChart p ℓ ρ A Φ G) {u v : VF M} (hu : IsSmooth u)
    (hv : IsSmooth v) {y : E} (hy : y ∈ ball (0 : E) ρ) :
    Flat.grad (hat ℓ Φ G (u - v)) y = Flat.grad (hat ℓ Φ G u) y - Flat.grad (hat ℓ Φ G v) y := by
  have hd : ∀ {w : VF M}, IsSmooth w → DifferentiableAt ℝ (hat ℓ Φ G w) y := fun hw =>
    ((chart_hat_smooth h hw).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have h1 : hat ℓ Φ G (u - v) = hat ℓ Φ G u - hat ℓ Φ G v := funext (levelChart_hat_sub u v)
  ext i j
  simp [Flat.grad, h1, fderiv_sub (hd hu) (hd hv)]

/-- A sequence of smooth fields that is Cauchy in the norm of the form converges in the chart,
with its derivatives. -/
theorem elliptic_chart_limit (h : IsScaledChart p ℓ ρ A Φ G) {u : ℕ → VF M}
    (hu : ∀ n, IsSmooth (u n)) (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      elliptic_form (u m - u n) (u m - u n) < ε) :
    ∃ (w : E → E) (Dw : E → Flat.G), MemLp w 2 (volume.restrict (ball (0 : E) ρ)) ∧
      MemLp Dw 2 (volume.restrict (ball (0 : E) ρ)) ∧
      Tendsto (fun n => eLpNorm (hat ℓ Φ G (u n) - w) 2 (volume.restrict (ball (0 : E) ρ)))
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (Flat.grad (hat ℓ Φ G (u n)) - Dw) 2
        (volume.restrict (ball (0 : E) ρ))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := elliptic_chart_bound h
  have key : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ENNReal.ofReal (C * elliptic_form (u m - u n) (u m - u n)) < ε ^ 2 := by
    intro ε hε
    obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε ^ 2 := by
      rcases eq_or_ne ε (⊤ : ℝ≥0∞) with rfl | hεt
      · exact ⟨1, one_pos, by simp⟩
      · refine ⟨(ε ^ 2).toReal, ENNReal.toReal_pos (pow_ne_zero 2 hε.ne') (ENNReal.pow_ne_top hεt),
          ENNReal.ofReal_toReal_le⟩
    obtain ⟨N, hN⟩ := hc (r / C) (by positivity)
    refine ⟨N, fun m hm n hn => lt_of_lt_of_le ?_ hrε⟩
    refine (ENNReal.ofReal_lt_ofReal_iff hr).2 ?_
    have := hN m hm n hn
    rwa [lt_div_iff₀ hC, mul_comm] at this
  have hlt : ∀ s t : ℝ≥0∞, s ^ 2 < t ^ 2 → s < t := fun s t hst =>
    lt_of_not_ge fun hts => absurd (pow_le_pow_left hts 2) (not_le.2 hst)
  have hs : ∀ m n, IsSmooth (u m - u n) := fun m n => elliptic_sub_smooth (hu m) (hu n)
  obtain ⟨w, hw, hwl⟩ := Flat.elliptic_complete (μ := volume.restrict (ball (0 : E) ρ))
    (f := fun n => hat ℓ Φ G (u n)) (fun n => (elliptic_hat_memLp h (hu n)).1) fun ε hε => by
      obtain ⟨N, hN⟩ := key ε hε
      refine ⟨N, fun m hm n hn => hlt _ _ (lt_of_le_of_lt ?_ (hN m hm n hn))⟩
      have h1 : hat ℓ Φ G (u m) - hat ℓ Φ G (u n) = hat ℓ Φ G (u m - u n) :=
        funext fun y => (levelChart_hat_sub (u m) (u n) y).symm
      rw [h1, Flat.elliptic_eLpNorm_sq (elliptic_hat_meas h (hs m n)).1]
      exact (hb _ (hs m n)).1
  obtain ⟨Dw, hD, hDl⟩ := Flat.elliptic_complete (μ := volume.restrict (ball (0 : E) ρ))
    (f := fun n => Flat.grad (hat ℓ Φ G (u n))) (fun n => (elliptic_hat_memLp h (hu n)).2)
    fun ε hε => by
      obtain ⟨N, hN⟩ := key ε hε
      refine ⟨N, fun m hm n hn => hlt _ _ (lt_of_le_of_lt ?_ (hN m hm n hn))⟩
      have h1 : Flat.grad (hat ℓ Φ G (u m)) - Flat.grad (hat ℓ Φ G (u n))
          =ᵐ[volume.restrict (ball (0 : E) ρ)] Flat.grad (hat ℓ Φ G (u m - u n)) := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        rw [elliptic_grad_hat_sub h (hu m) (hu n) hy, Pi.sub_apply]
      rw [eLpNorm_congr_ae h1, Flat.elliptic_eLpNorm_sq (elliptic_hat_meas h (hs m n)).2]
      exact (hb _ (hs m n)).2
  exact ⟨w, Dw, hw, hD, hwl, hDl⟩

end ClosedNS
