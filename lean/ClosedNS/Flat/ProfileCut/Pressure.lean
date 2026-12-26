-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.ProfileCut.Source
public import ClosedNS.Flat.ProfileCut.Joint

/-!
# The pressure gradient

The averages `m(r) = ∫ φ(z) ∂ₖp(t, x + rz) dz` have the derivative `-r⁻¹ ∫ ∇∂ₖη · (U·∇)U(x + rz) dz`,
which is at most a multiple of `r⁻⁴`. For large `r` the average of the pressure gradient is minus the
time derivative of an average of `U` of size `1/r`, up to `r⁻³`. After an integration in time
this gives `|m(r)| ≤ C r⁻³` for all `r > 0`, and `m(0) = ∂ₖp(t, x)` is at most a multiple of `d⁻³`.
No bound of the pressure is assumed.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

/-! ### The radial derivative of an average -/

/-- The two kernels: `φ` has integral one and `∇η(z) = -φ(z) z`. -/
structure profileCut_Kernels (φ η : E → ℝ) : Prop where
  kern : profileCut_Kern φ
  kern' : profileCut_Kern η
  one : ∫ z in profileCut_ball, φ z = 1
  deriv : ∀ z v, fderiv ℝ η z v = - φ z * inner ℝ z v

theorem profileCut_exists_kernels : ∃ φ η : E → ℝ, profileCut_Kernels φ η := by
  obtain ⟨φ, η, h1, h2, h3, h4, h5, h6⟩ := profileCut_exists_kernel
  have hz : ∀ z ∉ profileCut_ball, 1 ≤ ‖z‖ := fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact hz.le
  exact ⟨φ, η, ⟨h1, fun z hz' => h3 z (hz z hz')⟩, ⟨h2, fun z hz' => h4 z (hz z hz')⟩, h5, h6⟩

theorem profileCut_avg_radial {χ f : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) (x : E)
    (r : ℝ) : HasDerivAt (fun r => profileCut_avg χ r f x)
      (∫ z in profileCut_ball, χ z * fderiv ℝ f (x + r • z) z) r := by
  have hF : ContDiff ℝ ∞ (Function.uncurry fun (r : ℝ) (z : E) => χ z • f (x + r • z)) := by
    unfold Function.uncurry
    fun_prop
  have h := hasFDerivAt_integral_of_contDiffOn (μ := (volume : Measure E)) (𝕜 := ℝ) (x₀ := r)
    (u := univ) univ_mem profileCut_isCompact_ball profileCut_isCompact_ball.measure_lt_top.ne
    Subset.rfl (hF.of_le (by simp)).contDiffOn
  refine h.hasDerivAt.congr_deriv ?_
  have h2 : ∀ z, HasDerivAt (fun r => χ z • f (x + r • z)) (χ z * fderiv ℝ f (x + r • z) z) r :=
    fun z => by
      have h3 : HasDerivAt (fun r : ℝ => x + r • z) z r := by
        simpa using ((hasDerivAt_id r).smul_const z).const_add x
      exact ((hf.differentiable (by simp) (x + r • z)).hasFDerivAt.comp_hasDerivAt r h3).const_smul
        (χ z)
  rw [ContinuousLinearMap.integral_apply]
  · refine setIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
    show fderiv ℝ (fun r => χ z • f (x + r • z)) r 1 = _
    rw [fderiv_apply_one_eq_deriv, (h2 z).deriv]
  · have h5 := (hF.contDiffOn (s := univ ×ˢ profileCut_ball)).of_le (m := 1) (by simp)
    have h6 : ContinuousOn (fun z => fderiv ℝ (fun r => χ z • f (x + r • z)) r)
        profileCut_ball :=
      (h5.fderiv_left isOpen_univ (n := 0)).continuousOn.comp (f := fun z => (r, z))
        (by fun_prop) fun z hz => ⟨mem_univ _, hz⟩
    exact h6.integrableOn_compact profileCut_isCompact_ball

theorem profileCut_linear_apply (L : E →L[ℝ] ℝ) (v : E) :
    L v = v 0 * L (ee 0) + v 1 * L (ee 1) + v 2 * L (ee 2) := by
  conv_lhs => rw [cutoff_sum_ee v]
  simp

theorem profileCut_partial_contDiff {q : E → ℝ} (hq : ContDiff ℝ ∞ q) (v : E) :
    ContDiff ℝ ∞ fun y => fderiv ℝ q y v :=
  (hq.fderiv_right (by simp)).clm_apply contDiff_const

/-- The radial derivative of an average of a gradient is a pairing with that gradient. -/
theorem profileCut_radial_eq {φ η q : E → ℝ} (hk : profileCut_Kernels φ η) (hq : ContDiff ℝ ∞ q)
    (k : Fin 3) (x : E) (r : ℝ) :
    r * ∫ z in profileCut_ball, φ z * fderiv ℝ (fun y => fderiv ℝ q y (ee k)) (x + r • z) z
      = profileCut_pair (fun z => fderiv ℝ η z (ee k)) r (gradient q) x := by
  have hin : ∀ (z : E) (i : Fin 3), fderiv ℝ η z (ee i) = - φ z * z i := fun z i => by
    rw [hk.deriv]
    simp [ee, EuclideanSpace.inner_single_right]
  have hD : ∀ i, ContDiff ℝ ∞ fun y => fderiv ℝ q y (ee i) := fun i =>
    profileCut_partial_contDiff hq (ee i)
  have hDD : ∀ i, Continuous fun y => fderiv ℝ (fun y => fderiv ℝ q y (ee i)) y (ee k) := fun i =>
    (profileCut_partial_contDiff (hD i) (ee k)).continuous
  have h1 : ∀ z, φ z * fderiv ℝ (fun y => fderiv ℝ q y (ee k)) (x + r • z) z
      = - ∑ i, fderiv ℝ η z (ee i)
        • fderiv ℝ (fun y => fderiv ℝ q y (ee i)) (x + r • z) (ee k) := fun z => by
    rw [profileCut_linear_apply, Fin.sum_univ_three, hin, hin, hin,
      profileCut_fderiv_comm hq _ (ee k) (ee 0), profileCut_fderiv_comm hq _ (ee k) (ee 1),
      profileCut_fderiv_comm hq _ (ee k) (ee 2)]
    simp only [smul_eq_mul]
    ring
  have hint : ∀ i, IntegrableOn (fun z => fderiv ℝ η z (ee i)
      • fderiv ℝ (fun y => fderiv ℝ q y (ee i)) (x + r • z) (ee k)) profileCut_ball := fun i =>
    profileCut_avg_integrable (hk.kern'.fderiv (ee i)).smooth.continuous (hDD i) x
  rw [setIntegral_congr_fun measurableSet_closedBall fun z _ => h1 z, integral_neg,
    integral_finsetSum _ fun i _ => hint i, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
    profileCut_pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := profileCut_avg_parts (ρ := r) (hk.kern'.fderiv (ee i)) (hD i) x (ee k)
  have h3 : -(r * ∫ z in profileCut_ball, fderiv ℝ η z (ee i)
      • fderiv ℝ (fun y => fderiv ℝ q y (ee i)) (x + r • z) (ee k))
      = -(r • profileCut_avg (fun z => fderiv ℝ η z (ee i)) r
        (fun y => fderiv ℝ (fun y => fderiv ℝ q y (ee i)) y (ee k)) x) := rfl
  rw [h3, h2, neg_neg]
  congr 1
  · funext z
    exact profileCut_fderiv_comm hk.kern'.smooth z (ee i) (ee k)
  · funext y
    exact (profileCut_gradient_apply q y i).symm

/-! ### A bound for a function that is a time derivative up to a bounded error -/

theorem profileCut_time_le {g : ℝ → ℝ} {B t : ℝ} (ht : t < 1) (hg : ContinuousAt g t)
    (h : ∀ ε > 0, ∃ u : ℝ → ℝ, (∀ τ < 1, DifferentiableAt ℝ u τ) ∧ (∀ τ < 1, |u τ| ≤ ε) ∧
      ∀ τ < 1, |g τ + deriv u τ| ≤ B) : g t ≤ B := by
  by_contra! hB
  set δ := (g t - B) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hev : ∀ᶠ τ in 𝓝 t, B + δ < g τ := hg.eventually (lt_mem_nhds (by linarith))
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set t' := t + min (e / 2) ((1 - t) / 2) with ht'
  have hm : 0 < min (e / 2) ((1 - t) / 2) := lt_min (by linarith) (by linarith)
  have hm1 : min (e / 2) ((1 - t) / 2) ≤ e / 2 := min_le_left _ _
  have hm2 : min (e / 2) ((1 - t) / 2) ≤ (1 - t) / 2 := min_le_right _ _
  have htt : t < t' := by linarith
  have ht1 : t' < 1 := by linarith
  obtain ⟨u, hu1, hu2, hu3⟩ := h (δ * (t' - t) / 4) (by have := sub_pos.2 htt; positivity)
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope u htt
    (fun τ hτ => (hu1 τ (hτ.2.trans_lt ht1)).continuousAt.continuousWithinAt)
    fun τ hτ => (hu1 τ (hτ.2.trans ht1)).differentiableWithinAt
  have h1 : B + δ < g c := hball (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hc.1)]
    linarith [hc.2])
  have h2 := (abs_le.1 (hu3 c (hc.2.trans ht1))).2
  have h3 : deriv u c < -δ := by linarith
  rw [hc', div_lt_iff₀ (sub_pos.2 htt)] at h3
  have h4 := (abs_le.1 (hu2 t ht)).2
  have h5 := (abs_le.1 (hu2 t' ht1)).1
  have h6 : 0 < δ * (t' - t) := mul_pos hδ0 (sub_pos.2 htt)
  linarith

theorem profileCut_time_abs_le {g : ℝ → ℝ} {B t : ℝ} (ht : t < 1) (hg : ContinuousAt g t)
    (h : ∀ ε > 0, ∃ u : ℝ → ℝ, (∀ τ < 1, DifferentiableAt ℝ u τ) ∧ (∀ τ < 1, |u τ| ≤ ε) ∧
      ∀ τ < 1, |g τ + deriv u τ| ≤ B) : |g t| ≤ B := by
  refine abs_le.2 ⟨?_, profileCut_time_le ht hg h⟩
  have h1 : - g t ≤ B := by
    refine profileCut_time_le (g := fun τ => - g τ) (t := t) ht hg.neg fun ε hε => ?_
    obtain ⟨u, hu1, hu2, hu3⟩ := h ε hε
    refine ⟨fun τ => - u τ, fun τ hτ => (hu1 τ hτ).neg, fun τ hτ => by simpa using hu2 τ hτ,
      fun τ hτ => ?_⟩
    rw [deriv.fun_neg, ← neg_add, abs_neg]
    exact hu3 τ hτ
  linarith

/-! ### The averages of the pressure gradient -/

section Crit

variable {K : ℝ} {U : ℝ → E → E} {p : ℝ → E → ℝ} {φ η : E → ℝ}

theorem profileCut_gradient_contDiff {q : E → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (gradient q) := by
  rw [contDiff_euclidean]
  intro i
  simp only [profileCut_gradient_apply]
  exact profileCut_partial_contDiff hq (ee i)

theorem profileCut_Crit.time_contDiff (h : profileCut_Crit K U p) {t : ℝ} (ht : t < 1) :
    ContDiff ℝ ∞ fun y => deriv (fun s => U s y) t :=
  profileCut_slice (a := fun t y => deriv (fun s => U s y) t) (profileCut_contDiffOn_time h.smooth) ht

theorem profileCut_Crit.gradient_eq (h : profileCut_Crit K U p) {t : ℝ} (ht : t < 1) (y : E) :
    gradient (p t) y = lap (U t) y - deriv (fun s => U s y) t - adv (U t) (U t) y := by
  have h1 := h.eq t ht y
  rw [← sub_eq_zero, ← h1]
  abel

/-- The pairing of the pressure gradient with a gradient. -/
theorem profileCut_pair_gradient (h : profileCut_Crit K U p) {ψ : E → ℝ} (hψ : profileCut_Kern ψ)
    {t : ℝ} (ht : t < 1) (r : ℝ) (x : E) :
    profileCut_pair ψ r (gradient (p t)) x = - profileCut_pair ψ r (adv (U t) (U t)) x := by
  have hu := h.slice ht
  have hl := profileCut_lap_contDiff hu
  have ht' := h.time_contDiff ht
  rw [show gradient (p t) = fun y => (fun y => lap (U t) y - deriv (fun s => U s y) t) y
      - adv (U t) (U t) y from funext fun y => h.gradient_eq ht y,
    profileCut_pair_sub hψ (hl.sub ht').continuous (profileCut_adv_contDiff hu).continuous,
    profileCut_pair_sub hψ hl.continuous ht'.continuous,
    profileCut_pair_lap hψ hu (h.div_free t ht),
    profileCut_pair_deriv hψ h.smooth (fun s hs => h.slice hs) h.div_free ht
      fun y => profileCut_path_differentiableAt h.smooth y ht]
  ring

/-- The derivative of the average of the pressure gradient in the radius. -/
theorem profileCut_radial_deriv (h : profileCut_Crit K U p) (hk : profileCut_Kernels φ η)
    {t : ℝ} (ht : t < 1) (k : Fin 3) (x : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => profileCut_avg φ r (fun y => fderiv ℝ (p t) y (ee k)) x)
      (-(r⁻¹ * profileCut_pair (fun z => fderiv ℝ η z (ee k)) r (adv (U t) (U t)) x)) r := by
  have hq := h.slice_p ht
  refine (profileCut_avg_radial hk.kern.smooth (profileCut_partial_contDiff hq (ee k)) x
    r).congr_deriv ?_
  have h1 := profileCut_radial_eq hk hq k x r
  rw [profileCut_pair_gradient h (hk.kern'.fderiv (ee k)) ht] at h1
  rw [← mul_neg, ← h1, inv_mul_cancel_left₀ hr.ne']

/-- Averages of the pressure gradient at two scales differ little. -/
theorem profileCut_radial_diff (h : profileCut_Crit K U p) (hk : profileCut_Kernels φ η)
    (k : Fin 3) : ∃ C : ℝ, 0 < C ∧ ∀ t < 1, ∀ (x : E) (a b : ℝ), 0 < a → a < b →
      |profileCut_avg φ b (fun y => fderiv ℝ (p t) y (ee k)) x
        - profileCut_avg φ a (fun y => fderiv ℝ (p t) y (ee k)) x| ≤ C * a⁻¹ ^ 3 := by
  obtain ⟨C, hC, hb⟩ := profileCut_pair_adv h (hk.kern'.fderiv (ee k))
  refine ⟨C, hC, fun t ht x a b ha hab => ?_⟩
  set m := fun r => profileCut_avg φ r (fun y => fderiv ℝ (p t) y (ee k)) x with hm
  have hd : ∀ r, 0 < r → HasDerivAt m _ r := fun r hr => profileCut_radial_deriv h hk ht k x hr
  set g : ℝ → ℝ := fun r => r⁻¹ ^ 3 with hg
  have hgd : ∀ r, 0 < r → HasDerivAt g (-(3 * r⁻¹ ^ 4)) r := fun r hr => by
    refine ((hasDerivAt_inv hr.ne').pow 3).congr_deriv ?_
    field_simp
    norm_num
    exact mul_inv_cancel_right₀ (by positivity) _
  obtain ⟨c, hc, hc'⟩ := exists_ratio_deriv_eq_ratio_slope m hab
    (fun r hr => (hd r (ha.trans_le hr.1)).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (ha.trans hr.1)).differentiableAt.differentiableWithinAt) g
    (fun r hr => (hgd r (ha.trans_le hr.1)).continuousAt.continuousWithinAt)
    fun r hr => (hgd r (ha.trans hr.1)).differentiableAt.differentiableWithinAt
  have hc0 : 0 < c := ha.trans hc.1
  rw [(hd c hc0).deriv, (hgd c hc0).deriv] at hc'
  have h1 := congrArg abs hc'
  rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hc0),
    abs_of_pos (show 0 < 3 * c⁻¹ ^ 4 by positivity)] at h1
  have hb0 : 0 < b := ha.trans hab
  have h2 : |g b - g a| ≤ a⁻¹ ^ 3 := by
    have h3 : g b ≤ g a := by
      simp only [hg]
      gcongr
    have h4 : 0 ≤ g b := by simp only [hg]; positivity
    rw [abs_of_nonpos (by linarith)]
    simp only [hg] at *
    linarith
  have h5 : |m b - m a| * (3 * c⁻¹ ^ 4) ≤ C * a⁻¹ ^ 3 * (3 * c⁻¹ ^ 4) := by
    rw [← h1]
    calc _ ≤ a⁻¹ ^ 3 * (c⁻¹ * (C * c⁻¹ ^ 3)) := by gcongr; exact hb t ht x c hc0
      _ = C * a⁻¹ ^ 3 * (1 * c⁻¹ ^ 4) := by ring
      _ ≤ _ := by gcongr; norm_num
  exact le_of_mul_le_mul_right h5 (by positivity)

/-- The averages of the pressure gradient, for all centres, all scales and all times. -/
theorem profileCut_avg_pressure (h : profileCut_Crit K U p) (hk : profileCut_Kernels φ η)
    (k : Fin 3) : ∃ C : ℝ, 0 < C ∧ ∀ t < 1, ∀ (x : E) (r : ℝ), 0 < r →
      |profileCut_avg φ r (fun y => fderiv ℝ (p t) y (ee k)) x| ≤ C * r⁻¹ ^ 3 := by
  obtain ⟨C₁, hC₁, h₁⟩ := profileCut_radial_diff h hk k
  obtain ⟨C₂, hC₂, h₂⟩ := profileCut_avg_lap h hk.kern
  obtain ⟨C₃, hC₃, h₃⟩ := profileCut_avg_adv h hk.kern
  obtain ⟨C₄, hC₄, h₄⟩ := profileCut_avg_field h hk.kern
  refine ⟨C₁ + C₂ + C₃, by positivity, fun t ht x r hr => ?_⟩
  have hjoint := profileCut_avg_contDiffOn (ρ := r) hk.kern.smooth
    (U := fun t y => fderiv ℝ (p t) y (ee k)) (profileCut_contDiffOn_space h.smooth_p (ee k))
  refine profileCut_time_abs_le
    (g := fun t => profileCut_avg φ r (fun y => fderiv ℝ (p t) y (ee k)) x) ht ?_ fun ε hε => ?_
  · exact (profileCut_path_differentiableAt
      (a := fun t x => profileCut_avg φ r (fun y => fderiv ℝ (p t) y (ee k)) x) hjoint x
      ht).continuousAt
  -- the larger scale
  set L := max (2 * r) (C₄ / ε) with hL
  have hLr : r < L := by linarith [le_max_left (2 * r) (C₄ / ε)]
  have hL0 : 0 < L := hr.trans hLr
  have hLε : C₄ * L⁻¹ ≤ ε := by
    rw [← div_eq_mul_inv, div_le_iff₀ hL0]
    have := le_max_right (2 * r) (C₄ / ε)
    rw [div_le_iff₀ hε] at this
    linarith
  have hUk : ContDiffOn ℝ ∞ (fun z : ℝ × E => (fun s y => U s y k) z.1 z.2) (Iio 1 ×ˢ univ) :=
    (EuclideanSpace.proj k : E →L[ℝ] ℝ).contDiff.comp_contDiffOn h.smooth
  have hder : ∀ τ < 1, HasDerivAt (fun s => profileCut_avg φ L (fun y => U s y k) x)
      (profileCut_avg φ L (fun y => deriv (fun s => U s y) τ k) x) τ := fun τ hτ => by
    refine (profileCut_avg_deriv hk.kern.smooth hUk hτ x).congr_deriv ?_
    congr 1
    funext y
    exact ((EuclideanSpace.proj k : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ
      (profileCut_path_differentiableAt h.smooth y hτ).hasDerivAt).deriv
  refine ⟨fun s => profileCut_avg φ L (fun y => U s y k) x,
    fun τ hτ => (hder τ hτ).differentiableAt, fun τ hτ => (h₄ τ hτ x L hL0 k).trans hLε,
    fun τ hτ => ?_⟩
  rw [(hder τ hτ).deriv]
  have hu := h.slice hτ
  have hc := hk.kern.smooth.continuous
  have hl := profileCut_continuous_coord (profileCut_lap_contDiff hu).continuous k
  have hG := profileCut_continuous_coord (profileCut_adv_contDiff hu).continuous k
  have ht' := profileCut_continuous_coord (h.time_contDiff hτ).continuous k
  have hsum : profileCut_avg φ L (fun y => fderiv ℝ (p τ) y (ee k)) x
      = profileCut_avg φ L (fun y => lap (U τ) y k) x
        - profileCut_avg φ L (fun y => deriv (fun s => U s y) τ k) x
        - profileCut_avg φ L (fun y => adv (U τ) (U τ) y k) x := by
    rw [← profileCut_avg_sub hc hl ht', ← profileCut_avg_sub hc
      (g := fun y => lap (U τ) y k - deriv (fun s => U s y) τ k) (hl.sub ht') hG]
    congr 1
    funext y
    rw [← profileCut_gradient_apply, h.gradient_eq hτ y]
    rfl
  have e1 := h₁ τ hτ x r L hr hLr
  have e2 := h₂ τ hτ x L hL0 k
  have e3 := h₃ τ hτ x L hL0 k
  have e4 : L⁻¹ ^ 3 ≤ r⁻¹ ^ 3 := by gcongr
  rw [hsum] at e1
  have e5 := abs_le.1 e1
  have e6 := abs_le.1 (e2.trans (mul_le_mul_of_nonneg_left e4 hC₂.le))
  have e7 := abs_le.1 (e3.trans (mul_le_mul_of_nonneg_left e4 hC₃.le))
  rw [abs_le]
  constructor <;> linarith [e5.1, e5.2, e6.1, e6.2, e7.1, e7.2]

/-! ### The pointwise bounds -/

theorem profileCut_norm_le_sum (v : E) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  conv_lhs => rw [cutoff_sum_ee v]
  refine norm_add₃_le.trans ?_
  simp [norm_smul, cutoff_norm_ee]

theorem profileCut_lap_norm_le {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) :
    ‖lap u x‖ ≤ 3 * ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h1 : ∀ i, ‖fderiv ℝ (fun y => fderiv ℝ u y (ee i)) x (ee i)‖
      ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ := fun i => by
    have h2 : fderiv ℝ (fun y => fderiv ℝ u y (ee i)) x (ee i)
        = fderiv ℝ (fderiv ℝ u) x (ee i) (ee i) := by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rw [h2]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [cutoff_norm_ee, mul_one]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [cutoff_norm_ee, mul_one]
  rw [lap, Fin.sum_univ_three]
  refine norm_add₃_le.trans ?_
  linarith [h1 0, h1 1, h1 2]

/-- One partial derivative of the pressure. -/
theorem profileCut_partial_pressure (h : profileCut_Crit K U p) (hk : profileCut_Kernels φ η)
    (k : Fin 3) : ∃ C : ℝ, 0 < C ∧ ∀ t < 1, ∀ x,
      |fderiv ℝ (p t) x (ee k)| ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 3 := by
  obtain ⟨C₁, hC₁, h₁⟩ := profileCut_avg_pressure h hk k
  obtain ⟨C₂, hC₂, h₂⟩ := profileCut_pair_adv_small h (hk.kern'.fderiv (ee k))
  refine ⟨8 * C₁ + C₂, by positivity, fun t ht x => ?_⟩
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  set d := √(1 - t) + ‖x‖ with hd
  have hd0 : 0 < d := by positivity
  set m := fun r => profileCut_avg φ r (fun y => fderiv ℝ (p t) y (ee k)) x with hm
  have hsm := profileCut_partial_contDiff (h.slice_p ht) (ee k)
  have hdiff : ∀ r, DifferentiableAt ℝ m r := fun r =>
    (profileCut_avg_radial hk.kern.smooth hsm x r).differentiableAt
  have hm0 : m 0 = fderiv ℝ (p t) x (ee k) := by
    simp only [hm, profileCut_avg, zero_smul, add_zero]
    rw [integral_smul_const, hk.one, one_smul]
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope m (show (0 : ℝ) < d / 2 by positivity)
    (fun r _ => (hdiff r).continuousAt.continuousWithinAt)
    fun r _ => (hdiff r).differentiableWithinAt
  have hc0 : 0 < c := hc.1
  have h3 : |deriv m c| ≤ C₂ * d⁻¹ ^ 4 := by
    rw [(profileCut_radial_deriv h hk ht k x hc0).deriv, abs_neg, abs_mul,
      abs_of_pos (inv_pos.2 hc0)]
    calc _ ≤ c⁻¹ * (C₂ * c * d⁻¹ ^ 4) := by gcongr; exact h₂ t ht x c hc0 hc.2.le
      _ = _ := by field_simp
  have h4 : m (d / 2) - m 0 = deriv m c * (d / 2) := by
    rw [hc', sub_zero, div_mul_cancel₀ _ (by positivity)]
  have h5 := h₁ t ht x (d / 2) (by positivity)
  have h6 : |deriv m c * (d / 2)| ≤ C₂ * d⁻¹ ^ 3 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < d / 2 by positivity)]
    calc _ ≤ C₂ * d⁻¹ ^ 4 * d := by gcongr; linarith
      _ = _ := by field_simp
  have h7 : C₁ * (d / 2)⁻¹ ^ 3 = 8 * C₁ * d⁻¹ ^ 3 := by
    rw [show (d / 2)⁻¹ = 2 * d⁻¹ by field_simp]; ring
  rw [h7] at h5
  rw [← hm0, show m 0 = m (d / 2) - deriv m c * (d / 2) by linarith]
  refine (abs_sub _ _).trans ?_
  have h8 : |m (d / 2)| ≤ 8 * C₁ * d⁻¹ ^ 3 := h5
  linarith

/-- The pressure gradient and the time derivative of a solution with the critical bounds. -/
theorem profileCut_pressure (h : profileCut_Crit K U p) : ∃ C : ℝ, 0 < C ∧ ∀ t < 1, ∀ x,
    ‖gradient (p t) x‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 3 ∧
      ‖deriv (fun s => U s x) t‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 3 := by
  obtain ⟨φ, η, hk⟩ := profileCut_exists_kernels
  choose C hC0 hC using fun k => profileCut_partial_pressure h hk k
  have h0 := hC0 0
  have h1 := hC0 1
  have h2 := hC0 2
  have hK := h.pos
  refine ⟨C 0 + C 1 + C 2 + 3 * K + K ^ 2, by positivity, fun t ht x => ?_⟩
  have hu := h.slice ht
  set b := (√(1 - t) + ‖x‖)⁻¹ with hb
  have hb0 : 0 ≤ b := by positivity
  have hp : ‖gradient (p t) x‖ ≤ (C 0 + C 1 + C 2) * b ^ 3 := by
    refine (profileCut_norm_le_sum _).trans ?_
    simp only [profileCut_gradient_apply]
    linarith [hC 0 t ht x, hC 1 t ht x, hC 2 t ht x]
  constructor
  · exact hp.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg K]) (by positivity))
  · have h3 : deriv (fun s => U s x) t
        = lap (U t) x - adv (U t) (U t) x - gradient (p t) x := by
      rw [h.gradient_eq ht x]; abel
    have h4 : ‖lap (U t) x‖ ≤ 3 * (K * b ^ 3) :=
      (profileCut_lap_norm_le hu x).trans (by gcongr; exact h.b2 ht x)
    have h5 : ‖adv (U t) (U t) x‖ ≤ K * b ^ 2 * (K * b) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      · exact h.b1 ht x
      · exact h.b0 ht x
    rw [h3]
    calc _ ≤ 3 * (K * b ^ 3) + K * b ^ 2 * (K * b) + (C 0 + C 1 + C 2) * b ^ 3 :=
          (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h4 h5)) hp)
      _ = _ := by ring

end Crit

end ClosedNS.Flat
