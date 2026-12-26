-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Metric

/-!
# Integration by parts in a ball

The curl moves from one field to the other, and a gradient is orthogonal to a solenoidal field.
One factor has compact support in the ball, the other one is defined in the ball only.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function that is smooth on an open set and zero off a closed subset is smooth. -/
theorem defect_smooth_of_supp {f : E → F} {U K : Set E} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ x ∉ K, f x = 0) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ K
  · exact hf.contDiffAt (hU.mem_nhds (hKU hx))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with z hz using h0 z hz

/-- A function that is smooth in a ball agrees near a compact subset with a smooth function on the
whole space. -/
theorem defect_extend {f : E → F} {ρ : ℝ} (hf : ContDiffOn ℝ ∞ f (ball 0 ρ)) {K : Set E}
    (hK : IsClosed K) (hKρ : K ⊆ ball 0 ρ) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.2 hρ, subset_empty_iff] at hKρ
    subst hKρ
    exact ⟨0, contDiff_const, by simp⟩
  obtain ⟨r, ⟨hr0, hr⟩, hKr⟩ := exists_pos_lt_subset_ball hρ hK hKρ
  let χ : ContDiffBump (0 : E) := ⟨r, (r + ρ) / 2, hr0, by linarith⟩
  refine ⟨fun x => χ x • f x, ?_, fun x hx => ?_⟩
  · refine defect_smooth_of_supp isOpen_ball (isClosed_tsupport χ) ?_
      (χ.contDiff.contDiffOn.smul hf) fun x hx => ?_
    · rw [χ.tsupport_eq]
      exact closedBall_subset_ball (by change (r + ρ) / 2 < ρ; linarith)
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  · filter_upwards [χ.eventuallyEq_one_of_mem_ball (hKr hx)] with z hz
    rw [hz, Pi.one_apply, one_smul]

/-- Integration by parts for one partial derivative. -/
theorem defect_parts {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (v : E) :
    Integrable (fun x => f x * fderiv ℝ g x v) ∧ Integrable (fun x => fderiv ℝ f x v * g x) ∧
      ∫ x, f x * fderiv ℝ g x v = - ∫ x, fderiv ℝ f x v * g x := by
  have hf' : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg' : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc' : HasCompactSupport fun x => fderiv ℝ f x v :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L v) rfl
  have h1 : Integrable (fun x => f x * fderiv ℝ g x v) :=
    (hf.continuous.mul hg').integrable_of_hasCompactSupport hc.mul_right
  have h2 : Integrable (fun x => fderiv ℝ f x v * g x) :=
    (hf'.mul hg.continuous).integrable_of_hasCompactSupport hc'.mul_right
  have h3 : Integrable (fun x => f x * g x) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right
  exact ⟨h1, h2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
    (fun x _ => hf.differentiable (by simp) x) fun x _ => hg.differentiable (by simp) x⟩

theorem defect_comp_smooth {f : E → E} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ fun x => f x i :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp hf

theorem defect_comp_fderiv {f : E → E} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (x v : E) :
    fderiv ℝ (fun x => f x i) x v = fderiv ℝ f x v i := by
  have h := ((EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp x
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fun x => f x i) x = _ at h
  rw [h]; rfl

theorem defect_comp_compact {f : E → E} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport fun x => f x i := hf.comp_left (g := fun v : E => v i) rfl

theorem defect_int_six {u₁ u₂ u₃ u₄ u₅ u₆ : E → ℝ} (h₁ : Integrable u₁) (h₂ : Integrable u₂)
    (h₃ : Integrable u₃) (h₄ : Integrable u₄) (h₅ : Integrable u₅) (h₆ : Integrable u₆) :
    ∫ x, ((u₁ x - u₂ x) + (u₃ x - u₄ x) + (u₅ x - u₆ x))
      = ((∫ x, u₁ x) - ∫ x, u₂ x) + ((∫ x, u₃ x) - ∫ x, u₄ x) + ((∫ x, u₅ x) - ∫ x, u₆ x) := by
  have e₁ := integral_sub h₁ h₂
  have e₂ := integral_sub h₃ h₄
  have e₃ := integral_sub h₅ h₆
  have e₄ := integral_add (h₁.sub h₂) (h₃.sub h₄)
  have e₅ := integral_add ((h₁.sub h₂).add (h₃.sub h₄)) (h₅.sub h₆)
  simp only [Pi.add_apply, Pi.sub_apply] at e₄ e₅
  rw [e₅, e₄, e₁, e₂, e₃]

/-- The curl is symmetric. -/
theorem defect_curl_parts {f g : E → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) :
    ∫ x, ⟪f x, Flat.curl g x⟫_ℝ = ∫ x, ⟪Flat.curl f x, g x⟫_ℝ := by
  have hp : ∀ i j k : Fin 3, _ := fun i j k =>
    defect_parts (defect_comp_smooth hf i) (defect_comp_compact hc i) (defect_comp_smooth hg j)
      (Flat.ee k)
  simp only [defect_comp_fderiv hf, defect_comp_fderiv hg] at hp
  have h1 : ∀ x, ⟪f x, Flat.curl g x⟫_ℝ
      = (f x 0 * fderiv ℝ g x (Flat.ee 1) 2 - f x 0 * fderiv ℝ g x (Flat.ee 2) 1)
        + (f x 1 * fderiv ℝ g x (Flat.ee 2) 0 - f x 1 * fderiv ℝ g x (Flat.ee 0) 2)
        + (f x 2 * fderiv ℝ g x (Flat.ee 0) 1 - f x 2 * fderiv ℝ g x (Flat.ee 1) 0) := fun x => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, Flat.curl]
    ring
  have h2 : ∀ x, ⟪Flat.curl f x, g x⟫_ℝ
      = (fderiv ℝ f x (Flat.ee 1) 2 * g x 0 - fderiv ℝ f x (Flat.ee 2) 1 * g x 0)
        + (fderiv ℝ f x (Flat.ee 2) 0 * g x 1 - fderiv ℝ f x (Flat.ee 0) 2 * g x 1)
        + (fderiv ℝ f x (Flat.ee 0) 1 * g x 2 - fderiv ℝ f x (Flat.ee 1) 0 * g x 2) := fun x => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, Flat.curl]
    ring
  simp only [h1, h2]
  rw [defect_int_six (hp 0 2 1).1 (hp 0 1 2).1 (hp 1 0 2).1 (hp 1 2 0).1 (hp 2 1 0).1 (hp 2 0 1).1,
    defect_int_six (hp 2 0 1).2.1 (hp 1 0 2).2.1 (hp 0 1 2).2.1 (hp 2 1 0).2.1 (hp 1 2 0).2.1
      (hp 0 2 1).2.1,
    (hp 0 2 1).2.2, (hp 0 1 2).2.2, (hp 1 0 2).2.2, (hp 1 2 0).2.2, (hp 2 1 0).2.2,
    (hp 2 0 1).2.2]
  ring

/-- The curl moves from a field in the ball to a field with compact support in the ball. -/
theorem defect_curl_ball {ρ : ℝ} {f g : E → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball 0 ρ) (hg : ContDiffOn ℝ ∞ g (ball 0 ρ)) :
    ∫ x in ball (0 : E) ρ, ⟪f x, Flat.curl g x⟫_ℝ
      = ∫ x in ball (0 : E) ρ, ⟪Flat.curl f x, g x⟫_ℝ := by
  obtain ⟨g', hg', he⟩ := defect_extend hg (isClosed_tsupport f) hs
  have hcz : ∀ x ∉ tsupport f, Flat.curl f x = 0 := fun x hx => by
    have : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with z hz
        using image_eq_zero_of_notMem_tsupport hz
    rw [Flat.pulse_curl_eq, this.fderiv_eq]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine Eq.trans ?_ ((defect_curl_parts hf hc hg').trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport f
      · simp only [Flat.pulse_curl_eq, (he x hx).fderiv_eq]
      · simp only [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport f
      · simp only [(he x hx).eq_of_nhds]
      · simp only [hcz x hx, inner_zero_left]
  · intro x hx
    rw [hcz x fun hx' => hx (hs hx'), inner_zero_left]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (hs hx'), inner_zero_left]

theorem defect_gradS_eq (q : E → ℝ) (x : E) : gradient q x = Flat.heatPot_gradS q x := by
  ext i
  have h : ⟪gradient q x, Flat.ee i⟫_ℝ = fderiv ℝ q x (Flat.ee i) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have h' : ∀ v : E, ⟪v, Flat.ee i⟫_ℝ = v i := fun v => by
    rw [Flat.ee, EuclideanSpace.inner_single_right]
    simp
  rw [← h' (gradient q x), h]
  rfl

/-- A gradient is orthogonal to a field that is solenoidal in the ball. -/
theorem defect_grad_ball {ρ : ℝ} {q : E → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (hs : tsupport q ⊆ ball 0 ρ) {g : E → E} (hg : ContDiffOn ℝ ∞ g (ball 0 ρ))
    (hdiv : ∀ x ∈ ball (0 : E) ρ, Flat.divg g x = 0) :
    ∫ x in ball (0 : E) ρ, ⟪Flat.heatPot_gradS q x, g x⟫_ℝ = 0 := by
  obtain ⟨g', hg', he⟩ := defect_extend hg (isClosed_tsupport q) hs
  have hcz : ∀ x ∉ tsupport q, Flat.heatPot_gradS q x = 0 := fun x hx => by
    have : q =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport q).isOpen_compl.mem_nhds hx] with z hz
        using image_eq_zero_of_notMem_tsupport hz
    rw [Flat.heatPot_gradS_eq, this.fderiv_eq]
    simp
  have hp : ∀ i : Fin 3, _ := fun i => defect_parts hq hc (defect_comp_smooth hg' i) (Flat.ee i)
  simp only [defect_comp_fderiv hg'] at hp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [hcz x fun hx' => hx (hs hx'), inner_zero_left]]
  have h1 : ∀ x, ⟪Flat.heatPot_gradS q x, g x⟫_ℝ = ∑ i, fderiv ℝ q x (Flat.ee i) * g' x i := by
    intro x
    by_cases hx : x ∈ tsupport q
    · rw [← (he x hx).eq_of_nhds]
      simp [PiLp.inner_apply, Flat.heatPot_gradS, mul_comm]
    · rw [hcz x hx, inner_zero_left]
      have h2 : ∀ i, fderiv ℝ q x (Flat.ee i) = 0 := fun i => by
        simpa [Flat.heatPot_gradS] using congrFun (congrArg WithLp.ofLp (hcz x hx)) i
      simp [h2]
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => (hp i).2.1]
  have h2 : ∀ i : Fin 3, ∫ x, fderiv ℝ q x (Flat.ee i) * g' x i
      = - ∫ x, q x * fderiv ℝ g' x (Flat.ee i) i := fun i => by rw [(hp i).2.2, neg_neg]
  simp only [h2, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ => (hp i).1, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport q
  · have h3 := hdiv x (hs hx)
    rw [Flat.divg, ← (he x hx).fderiv_eq] at h3
    simp only [← Finset.mul_sum, h3, mul_zero, Pi.zero_apply]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end ClosedNS
