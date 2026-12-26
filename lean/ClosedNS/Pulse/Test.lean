-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.Norm
public import ClosedNS.Defect.Energy

/-!
# A smooth solenoidal test field seen in a chart

Over a smaller ball the field, its curl in the chart and its gradient are bounded in the square
integral norm by the two norms of the field on the manifold.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [T2Space M]

/-- The square of the covariant derivative is a continuous function. -/
theorem pulse_nabla_cont {u : VF M} (hu : IsSmooth u) :
    Continuous fun x => ∑ i, ‖nabla u x (frame x i)‖ ^ 2 := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨e, he, hb⟩ := smooth_exists_global_frame x₀
  have h1 : Continuous fun x => ∑ i, ⟪nabla u x (e i x), nabla u x (e i x)⟫_ℝ :=
    continuous_finsetSum _ fun i _ =>
      model_inner_cont (nabla_smooth hu (e i) (he i)) (nabla_smooth hu (e i) (he i))
  refine h1.continuousAt.congr ?_
  filter_upwards [hb] with y hy
  obtain ⟨b, hb⟩ := hy
  have h2 := smooth_sum_basis (frame y) b (fun v w => ⟪nabla u y v, nabla u y w⟫_ℝ)
    (fun w => ⟨(innerₛₗ ℝ (nabla u y w)).comp (nabla u y : _ →ₗ[ℝ] _), fun v => by
      rw [LinearMap.comp_apply, innerₛₗ_apply_apply, real_inner_comm]; rfl⟩)
    (fun v => ⟨(innerₛₗ ℝ (nabla u y v)).comp (nabla u y : _ →ₗ[ℝ] _), fun w => by
      rw [LinearMap.comp_apply, innerₛₗ_apply_apply]; rfl⟩)
  simp only [real_inner_self_eq_norm_sq, hb] at h2 ⊢
  exact h2.symm

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- The integral over a smaller ball in the chart is at most the integral over the manifold. -/
theorem pulse_chart_le (h : IsScaledChart p ℓ ρ A Φ G) {r : ℝ} (hr : r < ρ) {f : M → ℝ}
    (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) :
    IntegrableOn (fun y => f (Φ y) * dens G y) (ball (0 : E) r) ∧
      ℓ ^ 3 * ∫ y in ball (0 : E) r, f (Φ y) * dens G y ≤ ∫ x, f x ∂(vol M) := by
  classical
  have hsub : closedBall (0 : E) r ⊆ ball 0 ρ := closedBall_subset_ball hr
  set U : Set M := Φ '' ball 0 r with hU
  have hUo : IsOpen U := h.isOpen_image _ (ball_subset_ball hr.le) isOpen_ball
  have hc : ContinuousOn (fun y => f (Φ y) * dens G y) (closedBall 0 r) :=
    (hf.comp_continuousOn (h.smooth.continuousOn.mono hsub)).mul
      ((chart_dens h).1.continuousOn.mono hsub)
  refine ⟨(hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall, ?_⟩
  have h1 : ∫ x, U.indicator f x ∂(vol M) ≤ ∫ x, f x ∂(vol M) :=
    integral_mono ((model_int hf).indicator hUo.measurableSet) (model_int hf) fun x =>
      indicator_le_self' (fun _ _ => h0 _) x
  rw [chart_integral h (hf.measurable.indicator hUo.measurableSet) fun x hx =>
    indicator_of_notMem (fun hx' => hx (image_mono (ball_subset_ball hr.le) hx')) _] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  have hoff : ∀ y ∈ ball (0 : E) ρ \ ball 0 r, U.indicator f (Φ y) * dens G y = 0 := fun y hy => by
    have h2 : Φ y ∉ U := fun hx => by
      obtain ⟨z, hz, hzy⟩ := hx
      exact hy.2 (h.injOn (ball_subset_ball hr.le hz) hy.1 hzy ▸ hz)
    rw [indicator_of_notMem h2, zero_mul]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
    (ball_subset_ball hr.le) hoff]
  refine setIntegral_congr_fun (s := ball (0 : E) r) measurableSet_ball fun y hy => ?_
  rw [indicator_of_mem (show Φ y ∈ U from mem_image_of_mem Φ hy)]

variable (𝓜 : EnergyModel M)

theorem pulse_hat_cont (h : IsScaledChart p ℓ ρ A Φ G) {r : ℝ} (hr : r < ρ) (φ : Sol M) :
    ContinuousOn (hat ℓ Φ G φ.1) (closedBall 0 r) :=
  (chart_hat_smooth h φ.2.1).continuousOn.mono (closedBall_subset_ball hr)

theorem pulse_curl_cont (h : IsScaledChart p ℓ ρ A Φ G) {r : ℝ} (hr : r < ρ) (φ : Sol M) :
    ContinuousOn (chartCurl G (hat ℓ Φ G φ.1)) (closedBall 0 r) :=
  (defect_chartCurl_smooth h (chart_hat_smooth h φ.2.1)).continuousOn.mono
    (closedBall_subset_ball hr)

theorem pulse_grad_smoothOn {V : E → E} (hV : ContDiffOn ℝ ∞ V (ball 0 ρ)) :
    ContDiffOn ℝ ∞ (Flat.grad V) (ball 0 ρ) :=
  Flat.pulse_gradL.contDiff.comp_contDiffOn (hV.fderiv_of_isOpen isOpen_ball (by simp))

theorem pulse_grad_cont (h : IsScaledChart p ℓ ρ A Φ G) {r : ℝ} (hr : r < ρ) (φ : Sol M) :
    ContinuousOn (Flat.grad (hat ℓ Φ G φ.1)) (closedBall 0 r) :=
  (pulse_grad_smoothOn (chart_hat_smooth h φ.2.1)).continuousOn.mono (closedBall_subset_ball hr)

/-- The field itself. -/
theorem pulse_test_zero (h : IsScaledChart p ℓ ρ A Φ G) {r : ℝ} (hr : r < ρ) (φ : Sol M) :
    pulse_n r (hat ℓ Φ G φ.1) ≤ 2 * ℓ⁻¹ * ‖𝓜.toH φ‖ := defect_dual 𝓜 h hr φ

/-- The curl of the field in the chart. -/
theorem pulse_test_curl (h : IsScaledChart p ℓ ρ A Φ G) {r : ℝ} (hr : r < ρ) (φ : Sol M) :
    pulse_n r (chartCurl G (hat ℓ Φ G φ.1)) ≤ 2 * ‖𝓜.toV φ‖ := by
  have hℓ := h.scale_pos
  obtain ⟨hi, h1⟩ := pulse_chart_le h hr (model_two_cont φ.2.1 φ.2.1) fun x => model_two_nonneg _
  have h2 : ∫ x, twoInner (rot φ.1 x) (rot φ.1 x) ∂(vol M) ≤ ‖𝓜.toV φ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, 𝓜.inner_toV, h1In]
    linarith [model_l2_nonneg φ.1]
  set c := chartCurl G (hat ℓ Φ G φ.1) with hcdef
  have h3 : ∀ y ∈ ball (0 : E) r, ℓ⁻¹ ^ 3 * (3 / 8) * ‖c y‖ ^ 2
      ≤ twoInner (rot φ.1 (Φ y)) (rot φ.1 (Φ y)) * dens G y := fun y hy => by
    have hy' := ball_subset_ball hr.le hy
    have hd := defect_dens_pos h hy'
    have e1 := defect_G_lower h hy' (c y)
    have e2 : 1 / 2 ≤ (dens G y)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hd]
      linarith [((chart_dens h).2 y hy').2]
    have e3 : ⟪mat G y (c y), c y⟫_ℝ = (dens G y)⁻¹ * ⟪G y (c y), c y⟫_ℝ := by
      simp [mat, real_inner_smul_left]
    rw [chart_twoInner h φ.2.1 φ.2.1 hy', ← hcdef, e3]
    have hd' := hd.ne'
    calc _ = ℓ⁻¹ ^ 3 * (1 / 2 * (3 / 4 * ‖c y‖ ^ 2)) := by ring
      _ ≤ ℓ⁻¹ ^ 3 * ((dens G y)⁻¹ * ⟪G y (c y), c y⟫_ℝ) := by gcongr
      _ = _ := by field_simp
  have h4 := setIntegral_mono_on ((pulse_n_int (pulse_curl_cont h hr φ)).const_mul
    (ℓ⁻¹ ^ 3 * (3 / 8))) hi measurableSet_ball h3
  rw [integral_const_mul, ← hcdef, ← pulse_n_sq] at h4
  have h5 : ℓ ^ 3 * (ℓ⁻¹ ^ 3 * (3 / 8) * pulse_n r c ^ 2) ≤ ‖𝓜.toV φ‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (h1.trans h2)
  have h6 : ℓ ^ 3 * (ℓ⁻¹ ^ 3 * (3 / 8) * pulse_n r c ^ 2) = 3 / 8 * pulse_n r c ^ 2 := by
    field_simp
  rw [h6] at h5
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg ‖𝓜.toV φ‖]

/-- The gradient of the field in the chart, by the inequality of Gaffney. -/
theorem pulse_test_grad : ∃ C : ℝ, 0 < C ∧ ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E),
    IsScaledChart p ℓ ρ A Φ G → A * ℓ ≤ 1 → ∀ r < ρ, ∀ φ : Sol M,
      pulse_n r (Flat.grad (hat ℓ Φ G φ.1)) ≤ C * (‖𝓜.toV φ‖ + ℓ⁻¹ * ‖𝓜.toH φ‖) := by
  obtain ⟨Cg, hCg, hgaf⟩ := gaffney (M := M)
  refine ⟨√(15360 * Cg + 30720), by positivity, fun p ℓ ρ A Φ G h hAℓ r hr φ => ?_⟩
  have hℓ := h.scale_pos
  have hA := h.const_pos
  set g : M → ℝ := fun x => ∑ i, ‖nabla φ.1 x (frame x i)‖ ^ 2 with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hgc : Continuous g := pulse_nabla_cont φ.2.1
  obtain ⟨hi, h1⟩ := pulse_chart_le h hr hgc hg0
  have h2 : ∫ x, g x ∂(vol M) ≤ Cg * ‖𝓜.toV φ‖ ^ 2 := by
    have e1 := hgaf φ.1 φ.2.1
    rw [model_full φ.2.1 φ.2.2, ← 𝓜.inner_toV, real_inner_self_eq_norm_sq] at e1
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hg0) hgc.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) e1)
    exact lintegral_congr fun x => (chartCalc_nablaSq_eq φ.1 x).symm
  have hph := pulse_hat_cont h hr φ
  have h3 : ∀ y ∈ ball (0 : E) r, ‖Flat.grad (hat ℓ Φ G φ.1) y‖ ^ 2
      ≤ 15360 * ℓ ^ 3 * (g (Φ y) * dens G y) + 7680 * ‖hat ℓ Φ G φ.1 y‖ ^ 2 := fun y hy => by
    have hy' := ball_subset_ball hr.le hy
    have e1 := (chartCalc_nabla_compare h φ.2.1 hy').2
    have e2 : g (Φ y) ≤ 2 * (g (Φ y) * dens G y) := by
      nlinarith [((chart_dens h).2 y hy').1, hg0 (Φ y)]
    have e3 : (A * ℓ) ^ 2 ≤ 1 := by
      have : 0 ≤ A * ℓ := by positivity
      nlinarith
    calc _ ≤ 7680 * ℓ ^ 3 * g (Φ y) + 7680 * (A * ℓ) ^ 2 * ‖hat ℓ Φ G φ.1 y‖ ^ 2 := e1
      _ ≤ 7680 * ℓ ^ 3 * (2 * (g (Φ y) * dens G y)) + 7680 * 1 * ‖hat ℓ Φ G φ.1 y‖ ^ 2 := by
          gcongr
      _ = _ := by ring
  have h4 := setIntegral_mono_on (pulse_n_int (pulse_grad_cont h hr φ))
    ((hi.const_mul (15360 * ℓ ^ 3)).add ((pulse_n_int hph).const_mul 7680)) measurableSet_ball h3
  have h5 := integral_add (hi.const_mul (15360 * ℓ ^ 3)) ((pulse_n_int hph).const_mul 7680)
  simp only [Pi.add_apply] at h4 h5
  rw [h5, integral_const_mul, integral_const_mul, ← pulse_n_sq, ← pulse_n_sq] at h4
  have h6 := pulse_test_zero 𝓜 h hr φ
  have h7 : pulse_n r (hat ℓ Φ G φ.1) ^ 2 ≤ (2 * ℓ⁻¹ * ‖𝓜.toH φ‖) ^ 2 :=
    pow_le_pow_left₀ (pulse_n_nonneg _) h6 2
  set a := ‖𝓜.toV φ‖ with ha
  set b := ℓ⁻¹ * ‖𝓜.toH φ‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h8 : 15360 * ℓ ^ 3 * ∫ y in ball (0 : E) r, g (Φ y) * dens G y ≤ 15360 * (Cg * a ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
  have h9 : (2 * ℓ⁻¹ * ‖𝓜.toH φ‖) ^ 2 = 4 * b ^ 2 := by rw [hb]; ring
  rw [h9] at h7
  have h10 : 0 ≤ a * b := by positivity
  nlinarith [mul_nonneg hCg.le (sq_nonneg b), mul_nonneg hCg.le h10, sq_nonneg a, sq_nonneg b]

end ClosedNS
