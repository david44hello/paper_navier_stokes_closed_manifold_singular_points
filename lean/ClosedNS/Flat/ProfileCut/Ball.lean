-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.ProfileCut.Average
public import ClosedNS.Flat.ProfileCut.Kernel

/-!
# Averages over balls

The averages `∫ χ(z) g(x + ρz) dz` for smooth functions `χ` supported in the unit ball, with
integration by parts, and the pairing `∫ ∇ψ(z) · H(x + ρz) dz`, which vanishes for solenoidal `H`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

/-- Smooth functions supported in the closed unit ball. -/
structure profileCut_Kern (χ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  zero : ∀ z ∉ profileCut_ball, χ z = 0

theorem profileCut_Kern.compact {χ : E → ℝ} (h : profileCut_Kern χ) : HasCompactSupport χ :=
  HasCompactSupport.intro profileCut_isCompact_ball h.zero

/-- The partial derivative of a kernel is a kernel. -/
theorem profileCut_Kern.fderiv {χ : E → ℝ} (h : profileCut_Kern χ) (v : E) :
    profileCut_Kern fun z => _root_.fderiv ℝ χ z v := by
  refine ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const, fun z hz => ?_⟩
  have h1 : χ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy using h.zero y hy
  rw [h1.fderiv_eq]
  simp

theorem profileCut_Kern.exists_bound {χ : E → ℝ} (h : profileCut_Kern χ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z, |χ z| ≤ κ := by
  obtain ⟨C, hC⟩ := h.compact.exists_bound_of_continuous h.smooth.continuous
  exact ⟨|C| + 1, by positivity, fun z => (hC z).trans (by linarith [le_abs_self C])⟩

/-- The second derivatives of a smooth function commute. -/
theorem profileCut_fderiv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : ContDiff ℝ ∞ g) (x v w : E) :
    fderiv ℝ (fun y => fderiv ℝ g y v) x w = fderiv ℝ (fun y => fderiv ℝ g y w) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h : ∀ a b, fderiv ℝ (fun y => fderiv ℝ g y a) x b = fderiv ℝ (fderiv ℝ g) x b a := by
    intro a b
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  rw [h, h]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

section Avg

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The average of `g` over the ball of radius `ρ` about `x` with the weight `χ`. -/
def profileCut_avg (χ : E → ℝ) (ρ : ℝ) (g : E → F) (x : E) : F :=
  ∫ z in profileCut_ball, χ z • g (x + ρ • z)

/-- The weight of an average as a linear map. -/
def profileCut_scalar (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (χ : E → ℝ) (z : E) :
    F →L[ℝ] F :=
  χ z • ContinuousLinearMap.id ℝ F

theorem profileCut_avg_eq_op (χ : E → ℝ) (ρ : ℝ) (g : E → F) :
    profileCut_avg χ ρ g = profileCut_op volume profileCut_ball (profileCut_scalar F χ)
      (fun _ => 1) (fun z => ρ • z) g := by
  funext x
  simp [profileCut_avg, profileCut_op, profileCut_scalar]

variable {χ : E → ℝ} {ρ : ℝ}

theorem profileCut_scalar_contDiff (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (profileCut_scalar F χ) :=
  hχ.smul contDiff_const

theorem profileCut_avg_contDiffOn (hχ : ContDiff ℝ ∞ χ) {U : ℝ → E → F}
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × E => U z.1 z.2) (Iio 1 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => profileCut_avg χ ρ (U z.1) z.2) (Iio 1 ×ˢ univ) := by
  simp only [profileCut_avg_eq_op]
  exact profileCut_op_contDiffOn profileCut_isCompact_ball (profileCut_scalar_contDiff hχ)
    contDiff_const (contDiff_const_smul ρ) hU

theorem profileCut_avg_contDiff (hχ : ContDiff ℝ ∞ χ) {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (profileCut_avg χ ρ g) := by
  rw [profileCut_avg_eq_op]
  exact profileCut_op_contDiff profileCut_isCompact_ball (profileCut_scalar_contDiff hχ)
    contDiff_const (contDiff_const_smul ρ) hg

theorem profileCut_avg_fderiv [CompleteSpace F] (hχ : ContDiff ℝ ∞ χ) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (x v : E) : fderiv ℝ (profileCut_avg χ ρ g) x v
      = profileCut_avg χ ρ (fun y => fderiv ℝ g y v) x := by
  rw [profileCut_avg_eq_op, profileCut_op_fderiv_apply profileCut_isCompact_ball
    (profileCut_scalar_contDiff hχ) contDiff_const (contDiff_const_smul ρ) hg]
  simp [profileCut_avg, profileCut_scalar]

theorem profileCut_avg_deriv [CompleteSpace F] (hχ : ContDiff ℝ ∞ χ) {U : ℝ → E → F}
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × E => U z.1 z.2) (Iio 1 ×ˢ univ)) {t : ℝ} (ht : t < 1)
    (x : E) : HasDerivAt (fun s => profileCut_avg χ ρ (U s) x)
      (profileCut_avg χ ρ (fun y => deriv (fun s => U s y) t) x) t := by
  simp only [profileCut_avg_eq_op]
  exact profileCut_op_deriv profileCut_isCompact_ball (profileCut_scalar_contDiff hχ)
    contDiff_const (contDiff_const_smul ρ) hU ht x

theorem profileCut_avg_integrable (hχ : Continuous χ) {g : E → F} (hg : Continuous g) (x : E) :
    IntegrableOn (fun z => χ z • g (x + ρ • z)) profileCut_ball :=
  (Continuous.continuousOn (by fun_prop)).integrableOn_compact profileCut_isCompact_ball

theorem profileCut_avg_norm_le {κ : ℝ} (hκ : ∀ z, |χ z| ≤ κ) {g : E → F}
    (hg : Continuous g) (x : E) :
    ‖profileCut_avg χ ρ g x‖ ≤ κ * ∫ z in profileCut_ball, ‖g (x + ρ • z)‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun z => ?_)
  · exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact profileCut_isCompact_ball
  · rw [norm_smul]
    gcongr
    exact hκ z

theorem profileCut_avg_add (hχ : Continuous χ) {g h : E → F} (hg : Continuous g)
    (hh : Continuous h) (x : E) :
    profileCut_avg χ ρ (fun y => g y + h y) x
      = profileCut_avg χ ρ g x + profileCut_avg χ ρ h x := by
  simp only [profileCut_avg, smul_add]
  exact integral_add (profileCut_avg_integrable hχ hg x) (profileCut_avg_integrable hχ hh x)

theorem profileCut_avg_sub (hχ : Continuous χ) {g h : E → F} (hg : Continuous g)
    (hh : Continuous h) (x : E) :
    profileCut_avg χ ρ (fun y => g y - h y) x
      = profileCut_avg χ ρ g x - profileCut_avg χ ρ h x := by
  simp only [profileCut_avg, smul_sub]
  exact integral_sub (profileCut_avg_integrable hχ hg x) (profileCut_avg_integrable hχ hh x)

theorem profileCut_avg_sum (hχ : Continuous χ) {g : Fin 3 → E → F} (hg : ∀ i, Continuous (g i))
    (x : E) : profileCut_avg χ ρ (fun y => ∑ i, g i y) x = ∑ i, profileCut_avg χ ρ (g i) x := by
  simp only [profileCut_avg, Finset.smul_sum]
  exact integral_finsetSum _ fun i _ => profileCut_avg_integrable hχ (hg i) x

/-- A continuous linear map commutes with averages. -/
theorem profileCut_avg_clm {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [CompleteSpace F] [CompleteSpace F'] (L : F →L[ℝ] F') (hχ : Continuous χ) {g : E → F}
    (hg : Continuous g) (x : E) :
    L (profileCut_avg χ ρ g x) = profileCut_avg χ ρ (fun y => L (g y)) x := by
  rw [profileCut_avg, ← ContinuousLinearMap.integral_comp_comm _
    (profileCut_avg_integrable hχ hg x)]
  simp [profileCut_avg]

theorem profileCut_avg_const [CompleteSpace F] (hχ : ∫ z in profileCut_ball, χ z = 1) (c : F)
    (x : E) : profileCut_avg χ ρ (fun _ => c) x = c := by
  rw [profileCut_avg, integral_smul_const, hχ, one_smul]

/-- Integration by parts in an average. -/
theorem profileCut_avg_parts [CompleteSpace F] (hχ : profileCut_Kern χ) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (x v : E) :
    ρ • profileCut_avg χ ρ (fun y => fderiv ℝ g y v) x
      = - profileCut_avg (fun z => fderiv ℝ χ z v) ρ g x := by
  have hχ' := hχ.fderiv v
  set h : E → F := fun z => g (x + ρ • z) with hh
  have hhs : ContDiff ℝ ∞ h := by fun_prop
  have hd : ∀ z, fderiv ℝ h z v = ρ • fderiv ℝ g (x + ρ • z) v := fun z => by
    have h1 : HasFDerivAt (fun y : E => x + ρ • y) (ρ • ContinuousLinearMap.id ℝ E) z :=
      ((hasFDerivAt_id z).const_smul ρ).const_add x
    have h2 : HasFDerivAt h _ z :=
      (hg.differentiable (by simp) (x + ρ • z)).hasFDerivAt.comp z h1
    rw [h2.fderiv]
    simp
  have hfull : ∀ {ξ : E → ℝ} (_ : profileCut_Kern ξ) (f : E → F),
      ∫ z in profileCut_ball, ξ z • f z = ∫ z, ξ z • f z := fun hξ f =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hξ.zero z hz, zero_smul]
  have hint : ∀ {ξ : E → ℝ} (_ : profileCut_Kern ξ) {f : E → F} (_ : Continuous f),
      Integrable fun z => ξ z • f z := fun hξ f hf =>
    (hξ.smooth.continuous.smul hf).integrable_of_hasCompactSupport hξ.compact.smul_right
  have hdc : Continuous fun z => fderiv ℝ h z v :=
    (hhs.continuous_fderiv (by simp)).clm_apply continuous_const
  have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (f := χ)
    (g := h) (v := v) (hint hχ' hhs.continuous) (hint hχ hdc) (hint hχ hhs.continuous)
    (fun z _ => hχ.smooth.differentiable (by simp) z) fun z _ => hhs.differentiable (by simp) z
  rw [← hfull hχ, ← hfull hχ'] at key
  rw [profileCut_avg, ← integral_smul]
  refine Eq.trans ?_ key
  refine setIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
  show ρ • χ z • fderiv ℝ g (x + ρ • z) v = χ z • fderiv ℝ h z v
  rw [hd, smul_comm]

end Avg

/-! ### The pairing with a gradient -/

/-- The pairing of `H(x + ρ z)` with the gradient of `ψ`. -/
def profileCut_pair (ψ : E → ℝ) (ρ : ℝ) (H : E → E) (x : E) : ℝ :=
  ∑ i, profileCut_avg (fun z => fderiv ℝ ψ z (ee i)) ρ (fun y => H y i) x

variable {ψ : E → ℝ} {ρ : ℝ}

theorem profileCut_continuous_coord {H : E → E} (hH : Continuous H) (i : Fin 3) :
    Continuous fun y => H y i := by fun_prop

theorem profileCut_contDiff_coord {H : E → E} (hH : ContDiff ℝ ∞ H) (i : Fin 3) :
    ContDiff ℝ ∞ fun y => H y i := by fun_prop

/-- The derivative of a coordinate. -/
theorem profileCut_fderiv_coord {H : E → E} {x : E} (hH : DifferentiableAt ℝ H x) (i : Fin 3)
    (v : E) : fderiv ℝ (fun y => H y i) x v = fderiv ℝ H x v i := by
  have h : HasFDerivAt (fun y => H y i) ((EuclideanSpace.proj i : E →L[ℝ] ℝ).comp
      (fderiv ℝ H x)) x :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp x hH.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem profileCut_pair_add (hψ : profileCut_Kern ψ) {H H' : E → E} (hH : Continuous H)
    (hH' : Continuous H') (x : E) : profileCut_pair ψ ρ (fun y => H y + H' y) x
      = profileCut_pair ψ ρ H x + profileCut_pair ψ ρ H' x := by
  simp only [profileCut_pair, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact profileCut_avg_add (hψ.fderiv _).smooth.continuous (profileCut_continuous_coord hH i)
    (profileCut_continuous_coord hH' i) x

theorem profileCut_pair_sub (hψ : profileCut_Kern ψ) {H H' : E → E} (hH : Continuous H)
    (hH' : Continuous H') (x : E) : profileCut_pair ψ ρ (fun y => H y - H' y) x
      = profileCut_pair ψ ρ H x - profileCut_pair ψ ρ H' x := by
  simp only [profileCut_pair, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact profileCut_avg_sub (hψ.fderiv _).smooth.continuous (profileCut_continuous_coord hH i)
    (profileCut_continuous_coord hH' i) x

/-- The pairing of a gradient with a solenoidal field vanishes. -/
theorem profileCut_pair_divg (hψ : profileCut_Kern ψ) {H : E → E}
    (hH : ContDiff ℝ ∞ H) (hdiv : ∀ x, divg H x = 0) (x : E) : profileCut_pair ψ ρ H x = 0 := by
  have h1 : ∀ i, profileCut_avg (fun z => fderiv ℝ ψ z (ee i)) ρ (fun y => H y i) x
      = - (ρ • profileCut_avg ψ ρ (fun y => fderiv ℝ (fun y => H y i) y (ee i)) x) := fun i => by
    rw [profileCut_avg_parts hψ (profileCut_contDiff_coord hH i), neg_neg]
  have hc : ∀ i, Continuous fun y => fderiv ℝ (fun y => H y i) y (ee i) := fun i =>
    ((profileCut_contDiff_coord hH i).continuous_fderiv (by simp)).clm_apply continuous_const
  rw [profileCut_pair, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_neg_distrib,
    ← Finset.smul_sum, ← profileCut_avg_sum hψ.smooth.continuous hc]
  have h2 : (fun y => ∑ i, fderiv ℝ (fun y => H y i) y (ee i)) = fun _ => 0 := by
    funext y
    rw [← hdiv y]
    exact Finset.sum_congr rfl fun i _ =>
      profileCut_fderiv_coord (hH.differentiable (by simp) y) i _
  rw [h2]
  simp [profileCut_avg]

theorem profileCut_sum_apply (L : Fin 3 → E →L[ℝ] ℝ) (v : E) : (∑ i, L i) v = ∑ i, L i v := by
  simp [Fin.sum_univ_three]

/-- If the pairing vanishes for a field, it vanishes for its partial derivatives. -/
theorem profileCut_pair_fderiv (hψ : profileCut_Kern ψ) {H : E → E} (hH : ContDiff ℝ ∞ H)
    (h0 : ∀ x, profileCut_pair ψ ρ H x = 0) (v x : E) :
    profileCut_pair ψ ρ (fun y => fderiv ℝ H y v) x = 0 := by
  have h1 : fderiv ℝ (profileCut_pair ψ ρ H) x v = 0 := by
    rw [show profileCut_pair ψ ρ H = fun _ => 0 from funext h0]
    simp
  rw [← h1]
  have h2 : profileCut_pair ψ ρ H = fun x => ∑ i,
      profileCut_avg (fun z => fderiv ℝ ψ z (ee i)) ρ (fun y => H y i) x := rfl
  have hd : ∀ i, DifferentiableAt ℝ
      (profileCut_avg (fun z => fderiv ℝ ψ z (ee i)) ρ (fun y => H y i)) x := fun i =>
    (profileCut_avg_contDiff (hψ.fderiv _).smooth
      (profileCut_contDiff_coord hH i)).differentiable (by simp) x
  rw [h2, fderiv_fun_sum fun i _ => hd i, profileCut_sum_apply, profileCut_pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [profileCut_avg_fderiv (hψ.fderiv _).smooth (profileCut_contDiff_coord hH i)]
  congr 1
  funext y
  exact (profileCut_fderiv_coord (hH.differentiable (by simp) y) i v).symm

/-- The Laplacian of a smooth field is smooth. -/
theorem profileCut_lap_contDiff {H : E → E} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (lap H) := by
  have h : ∀ i, ContDiff ℝ ∞ fun y => fderiv ℝ H y (ee i) := fun i =>
    (hH.fderiv_right (by simp)).clm_apply contDiff_const
  exact ContDiff.sum fun i _ => ((h i).fderiv_right (by simp)).clm_apply contDiff_const

theorem profileCut_adv_contDiff {H : E → E} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (adv H H) :=
  (hH.fderiv_right (by simp)).clm_apply hH

/-- The pairing vanishes for the Laplacian of a solenoidal field. -/
theorem profileCut_pair_lap (hψ : profileCut_Kern ψ) {H : E → E}
    (hH : ContDiff ℝ ∞ H) (hdiv : ∀ x, divg H x = 0) (x : E) :
    profileCut_pair ψ ρ (lap H) x = 0 := by
  have h1 : ∀ i, ContDiff ℝ ∞ fun y => fderiv ℝ H y (ee i) := fun i =>
    (hH.fderiv_right (by simp)).clm_apply contDiff_const
  have h2 : ∀ i, ContDiff ℝ ∞ fun y => fderiv ℝ (fun y => fderiv ℝ H y (ee i)) y (ee i) :=
    fun i => ((h1 i).fderiv_right (by simp)).clm_apply contDiff_const
  have h3 : ∀ i x, profileCut_pair ψ ρ
      (fun y => fderiv ℝ (fun y => fderiv ℝ H y (ee i)) y (ee i)) x = 0 := fun i x =>
    profileCut_pair_fderiv hψ (h1 i) (fun x => profileCut_pair_fderiv hψ hH
      (fun x => profileCut_pair_divg hψ hH hdiv x) (ee i) x) (ee i) x
  have h4 : lap H = fun y => fderiv ℝ (fun y => fderiv ℝ H y (ee 0)) y (ee 0)
      + fderiv ℝ (fun y => fderiv ℝ H y (ee 1)) y (ee 1)
      + fderiv ℝ (fun y => fderiv ℝ H y (ee 2)) y (ee 2) := by
    funext y
    rw [lap, Fin.sum_univ_three]
  rw [h4, profileCut_pair_add hψ ((h2 0).add (h2 1)).continuous (h2 2).continuous,
    profileCut_pair_add hψ (h2 0).continuous (h2 1).continuous, h3, h3, h3]
  simp

/-- The pairing vanishes for the time derivative of a solenoidal field. -/
theorem profileCut_pair_deriv (hψ : profileCut_Kern ψ) {U : ℝ → E → E}
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × E => U z.1 z.2) (Iio 1 ×ˢ univ))
    (hs : ∀ t < 1, ContDiff ℝ ∞ (U t)) (hdiv : ∀ t < 1, ∀ x, divg (U t) x = 0) {t : ℝ}
    (ht : t < 1) (hd : ∀ y, DifferentiableAt ℝ (fun s => U s y) t) (x : E) :
    profileCut_pair ψ ρ (fun y => deriv (fun s => U s y) t) x = 0 := by
  have hUi : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun z : ℝ × E => (fun s y => U s y i) z.1 z.2)
      (Iio 1 ×ˢ univ) := fun i =>
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp_contDiffOn hU
  have h1 : HasDerivAt (fun s => profileCut_pair ψ ρ (U s) x)
      (profileCut_pair ψ ρ (fun y => deriv (fun s => U s y) t) x) t := by
    have h2 : ∀ i, HasDerivAt (fun s => profileCut_avg (fun z => fderiv ℝ ψ z (ee i)) ρ
        (fun y => U s y i) x) (profileCut_avg (fun z => fderiv ℝ ψ z (ee i)) ρ
          (fun y => deriv (fun s => U s y) t i) x) t := fun i => by
      refine (profileCut_avg_deriv (hψ.fderiv _).smooth (hUi i) ht x).congr_deriv ?_
      congr 1
      funext y
      exact ((EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (hd y).hasDerivAt).deriv
    exact HasDerivAt.fun_sum fun i _ => h2 i
  have h3 : (fun s => profileCut_pair ψ ρ (U s) x) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs'
    exact profileCut_pair_divg hψ (hs s hs') (hdiv s hs') x
  exact h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h3)

end ClosedNS.Flat
