-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.ProfileCut.Source
public import ClosedNS.Flat.ProfileCut.Scale
public import ClosedNS.Flat.ProfileCut.Joint

/-!
# A local potential for the difference of a field and its average

For a solenoidal field `u` the field `-L ∫∫ φ(z) u(x + sLz) × z ds dz`, with `z` in the unit ball and
`0 ≤ s ≤ 1`, has the curl `u(x) - ∫ φ(z) u(x + Lz) dz`. Its value at `x` depends only on the values
of `u` in the ball of radius `L` about `x`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

/-- An integral over a compact set is bounded by the volume times a bound of the function. -/
theorem profileCut_setIntegral_le {Ω : Type} [NormedAddCommGroup Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {μ : Measure Ω} [IsLocallyFiniteMeasure μ] {K : Set Ω} (hK : IsCompact K)
    {f : Ω → ℝ} (hf : Continuous f) {N : ℝ} (hN : ∀ ζ ∈ K, f ζ ≤ N) :
    ∫ ζ in K, f ζ ∂μ ≤ N * μ.real K := by
  calc ∫ ζ in K, f ζ ∂μ ≤ ∫ _ in K, N ∂μ :=
        setIntegral_mono_on (hf.continuousOn.integrableOn_compact hK)
          (continuous_const.continuousOn.integrableOn_compact hK) hK.measurableSet hN
    _ = _ := by simp [mul_comm]

/-- The set of parameters of the local potential. -/
abbrev profileCut_box : Set (E × ℝ) := profileCut_ball ×ˢ Icc 0 1

theorem profileCut_isCompact_box : IsCompact profileCut_box :=
  profileCut_isCompact_ball.prod isCompact_Icc

/-- The weight of the local potential. -/
def profileCut_locWeight (φ : E → ℝ) (L : ℝ) (ζ : E × ℝ) : E →L[ℝ] E :=
  (-(φ ζ.1 * L)) • cutoff_cross.flip ζ.1

/-- The shift of the local potential. -/
def profileCut_shift (L : ℝ) (ζ : E × ℝ) : E := (ζ.2 * L) • ζ.1

/-- The local potential. -/
def profileCut_loc (φ : E → ℝ) (L : ℝ) (u : E → E) : E → E :=
  profileCut_op volume profileCut_box (profileCut_locWeight φ L) (fun _ => 1)
    (profileCut_shift L) u

variable {φ : E → ℝ} {L : ℝ}

theorem profileCut_locWeight_contDiff (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (profileCut_locWeight φ L) := by
  have h1 : ContDiff ℝ ∞ fun ζ : E × ℝ => -(φ ζ.1 * L) :=
    ((hφ.comp contDiff_fst).mul contDiff_const).neg
  exact h1.smul (cutoff_cross.flip.contDiff.comp contDiff_fst)

theorem profileCut_shift_contDiff : ContDiff ℝ ∞ (profileCut_shift L) := by
  unfold profileCut_shift
  fun_prop

theorem profileCut_locWeight_norm {κ : ℝ} (hκ : ∀ z, |φ z| ≤ κ) (hL : 0 < L) {ζ : E × ℝ}
    (hζ : ζ ∈ profileCut_box) :
    ‖profileCut_locWeight φ L ζ‖ ≤ κ * L * ‖cutoff_cross.flip‖ := by
  have hz : ‖ζ.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hζ.1
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 0)
  rw [profileCut_locWeight, norm_smul, norm_neg, norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg hL.le]
  gcongr
  · exact hκ _
  · exact (cutoff_cross.flip.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg cutoff_cross.flip) hz)

theorem profileCut_shift_norm (hL : 0 < L) {ζ : E × ℝ} (hζ : ζ ∈ profileCut_box) :
    ‖profileCut_shift L ζ‖ ≤ L := by
  have hz : ‖ζ.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hζ.1
  have hs := hζ.2
  rw [profileCut_shift, norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 hL.le)]
  calc ζ.2 * L * ‖ζ.1‖ ≤ 1 * L * 1 := by gcongr; exact hs.2
    _ = L := by ring

/-- The curl of the integrand of the local potential. -/
theorem profileCut_curl_weight {M : E →L[ℝ] E}
    (htr : M (ee 0) 0 + M (ee 1) 1 + M (ee 2) 2 = 0) (ζ : E × ℝ) :
    cutoff_curl (profileCut_weight (profileCut_locWeight φ L) (fun _ => 1) ζ M)
      = (-(φ ζ.1 * L)) • M ζ.1 := by
  ext j
  have hx := cutoff_map_apply M ζ.1 j
  fin_cases j <;>
    simp [cutoff_curl_apply, profileCut_weight_apply, profileCut_locWeight,
      cutoff_cross_apply] at hx ⊢ <;> rw [hx]
  · linear_combination (φ ζ.1 * L * ζ.1 0) * htr
  · linear_combination (φ ζ.1 * L * ζ.1 1) * htr
  · linear_combination (φ ζ.1 * L * ζ.1 2) * htr

/-- The integral over the shift parameter. -/
theorem profileCut_loc_inner {u : E → E} (hu : ContDiff ℝ ∞ u) (x z : E) :
    ∫ s in Icc (0 : ℝ) 1, (-(φ z * L)) • fderiv ℝ u (x + (s * L) • z) z
      = φ z • u x - φ z • u (x + L • z) := by
  have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (-φ z) • u (x + (s * L) • z))
      ((-(φ z * L)) • fderiv ℝ u (x + (s * L) • z) z) s := fun s _ => by
    have h2 : HasDerivAt (fun s : ℝ => x + (s * L) • z) (L • z) s := by
      simpa using (((hasDerivAt_id s).mul_const L).smul_const z).const_add x
    refine (((hu.differentiable (by simp) (x + (s * L) • z)).hasFDerivAt.comp_hasDerivAt s
      h2).const_smul (-φ z)).congr_deriv ?_
    rw [map_smul]
    module
  have hc : Continuous fun s : ℝ => (-(φ z * L)) • fderiv ℝ u (x + (s * L) • z) z := by
    have h3 : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
    fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hc.intervalIntegrable 0 1)]
  simp only [one_mul, zero_mul, zero_smul, add_zero]
  module

theorem profileCut_loc_contDiff (hφ : ContDiff ℝ ∞ φ) {u : E → E} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (profileCut_loc φ L u) :=
  profileCut_op_contDiff profileCut_isCompact_box (profileCut_locWeight_contDiff hφ)
    contDiff_const profileCut_shift_contDiff hu

/-- The curl of the local potential. -/
theorem profileCut_curl_loc (hφ : ContDiff ℝ ∞ φ) (hone : ∫ z in profileCut_ball, φ z = 1)
    {u : E → E} (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divg u x = 0) (x : E) :
    cutoff_curl (fderiv ℝ (profileCut_loc φ L u) x) = u x - profileCut_avg φ L u x := by
  have hk := profileCut_locWeight_contDiff (L := L) hφ
  have hw := profileCut_weight_contDiff hk (contDiff_const (c := (1 : ℝ)))
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have : CompleteSpace (E →L[ℝ] E) := FiniteDimensional.completeSpace ℝ _
  have hint := profileCut_op_integrable (μ := volume) (α := fun _ => (1 : ℝ))
    profileCut_isCompact_box hw.continuous
    continuous_const (profileCut_shift_contDiff (L := L)).continuous hD x
  rw [profileCut_loc, profileCut_op_fderiv profileCut_isCompact_box hk contDiff_const
    profileCut_shift_contDiff hu, profileCut_op,
    ← ContinuousLinearMap.integral_comp_comm _ hint]
  have h1 : ∀ ζ : E × ℝ, cutoff_curl (profileCut_weight (profileCut_locWeight φ L) (fun _ => 1) ζ
      (fderiv ℝ u ((1 : ℝ) • x + profileCut_shift L ζ)))
      = (-(φ ζ.1 * L)) • fderiv ℝ u (x + (ζ.2 * L) • ζ.1) ζ.1 := fun ζ => by
    have hd := hdiv ((1 : ℝ) • x + profileCut_shift L ζ)
    simp only [divg, Fin.sum_univ_three] at hd
    rw [profileCut_curl_weight hd, one_smul]
    rfl
  have hc : Continuous fun ζ : E × ℝ =>
      (-(φ ζ.1 * L)) • fderiv ℝ u (x + (ζ.2 * L) • ζ.1) ζ.1 := by
    have h2 := hφ.continuous
    fun_prop
  rw [setIntegral_congr_fun profileCut_isCompact_box.measurableSet fun ζ _ => h1 ζ,
    Measure.volume_eq_prod, setIntegral_prod _
      (hc.continuousOn.integrableOn_compact profileCut_isCompact_box),
    setIntegral_congr_fun measurableSet_closedBall fun z _ => profileCut_loc_inner hu x z]
  have hi1 : IntegrableOn (fun z => φ z • u x) profileCut_ball :=
    (hφ.continuous.smul continuous_const).continuousOn.integrableOn_compact
      profileCut_isCompact_ball
  rw [integral_sub hi1 (profileCut_avg_integrable hφ.continuous hu.continuous x),
    integral_smul_const, hone, one_smul]
  rfl

/-! ### Bounds of the local potential -/

section Bounds

variable {K : ℝ} {U : ℝ → E → E} {p : ℝ → E → ℝ}

/-- The points used by the local potential stay away from the origin. -/
theorem profileCut_loc_dist {R : ℝ} (hR : 0 < R) {x : E} (hx : R / 2 ≤ ‖x‖) {s : ℝ} (hs : 0 < s)
    {ζ : E × ℝ} (hζ : ζ ∈ profileCut_box) :
    (s + ‖(1 : ℝ) • x + profileCut_shift (R / 8) ζ‖)⁻¹ ≤ 4 * R⁻¹ := by
  have h1 := profileCut_shift_norm (show 0 < R / 8 by positivity) hζ
  have h2 : ‖x‖ ≤ ‖x + profileCut_shift (R / 8) ζ‖ + ‖profileCut_shift (R / 8) ζ‖ := by
    simpa using norm_sub_le (x + profileCut_shift (R / 8) ζ) (profileCut_shift (R / 8) ζ)
  rw [one_smul]
  have h3 : R / 4 ≤ s + ‖x + profileCut_shift (R / 8) ζ‖ := by linarith
  exact (inv_anti₀ (by positivity) h3).trans (le_of_eq (by field_simp))

theorem profileCut_loc_bounds (h : profileCut_Crit K U p) {κ C₀ : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hκ0 : 0 < κ) (hκ : ∀ z, |φ z| ≤ κ) (hC₀ : 0 < C₀)
    (ht0 : ∀ t < 1, ∀ x, ‖deriv (fun s => U s x) t‖ ≤ C₀ * (√(1 - t) + ‖x‖)⁻¹ ^ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 0 < R → ∀ t < 1, ∀ x, R / 2 ≤ ‖x‖ →
      profileCut_Sc C R 0 (profileCut_loc φ (R / 8) (U t)) x ∧
        ‖deriv (fun s => profileCut_loc φ (R / 8) (U s) x) t‖ ≤ C * R⁻¹ ^ 2 := by
  set N := ‖cutoff_cross.flip‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg cutoff_cross.flip
  set v := (volume : Measure (E × ℝ)).real profileCut_box with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  have hK := h.pos
  refine ⟨κ * (N + 1) * (64 * (K + C₀)) * (v + 1), by positivity, fun R hR t ht x hx => ?_⟩
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hR8 : 0 < R / 8 := by positivity
  have hu := h.slice ht
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  have hw : ∀ ζ ∈ profileCut_box, ‖profileCut_locWeight φ (R / 8) ζ‖ ≤ κ * (R / 8) * N :=
    fun ζ hζ => profileCut_locWeight_norm hκ hR8 hζ
  have hg : Continuous fun ζ : E × ℝ => (1 : ℝ) • x + profileCut_shift (R / 8) ζ :=
    continuous_const.add profileCut_shift_contDiff.continuous
  -- the final comparison of constants
  have hfin : ∀ (m : ℕ) (Q : ℝ), 0 ≤ Q → Q ≤ K + C₀ →
      κ * (R / 8) * N * (Q * (64 * R⁻¹ ^ (m + 1)) * v)
        ≤ κ * (N + 1) * (64 * (K + C₀)) * (v + 1) * R⁻¹ ^ m := fun m Q hQ0 hQ => by
    have e : κ * (R / 8) * N * (Q * (64 * R⁻¹ ^ (m + 1)) * v)
        = κ * N * (64 * (Q / 8)) * v * R⁻¹ ^ m := by
      rw [pow_succ]; field_simp
    rw [e]
    gcongr
    · linarith
    · linarith
    · linarith
  constructor
  · intro m hm
    refine (profileCut_op_iterate profileCut_isCompact_box contDiff_const
      profileCut_shift_contDiff (fun _ _ => by simp) m E E _ (U t)
      (profileCut_locWeight_contDiff hφ) hu hw x).trans ?_
    have hci : Continuous (iteratedFDeriv ℝ m (U t)) :=
      hu.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    refine le_trans ?_ (hfin m K hK.le (by linarith))
    gcongr
    refine profileCut_setIntegral_le profileCut_isCompact_box (hci.comp hg).norm fun ζ hζ => ?_
    refine (h.bound t ht _ m hm).trans ?_
    gcongr
    calc _ ≤ (4 * R⁻¹) ^ (m + 1) := by gcongr; exact profileCut_loc_dist hR hx hs hζ
      _ = 4 ^ (m + 1) * R⁻¹ ^ (m + 1) := mul_pow _ _ _
      _ ≤ _ := by
        gcongr
        calc (4 : ℝ) ^ (m + 1) ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 64 := by norm_num
  · have hd := (profileCut_op_deriv (μ := volume) profileCut_isCompact_box
      (profileCut_locWeight_contDiff (L := R / 8) hφ) (contDiff_const (c := (1 : ℝ)))
      (profileCut_shift_contDiff (L := R / 8)) h.smooth ht x).deriv
    have hd' : deriv (fun s => profileCut_loc φ (R / 8) (U s) x) t = _ := hd
    have hct : Continuous fun y => deriv (fun s => U s y) t :=
      (profileCut_slice (a := fun t y => deriv (fun s => U s y) t)
        (profileCut_contDiffOn_time h.smooth) ht).continuous
    rw [hd']
    refine (profileCut_op_norm_le profileCut_isCompact_box continuous_const
      profileCut_shift_contDiff.continuous hw hct x).trans ?_
    refine le_trans ?_ (hfin 2 C₀ hC₀.le (by linarith))
    gcongr
    refine profileCut_setIntegral_le profileCut_isCompact_box (hct.comp hg).norm fun ζ hζ => ?_
    refine (ht0 t ht _).trans ?_
    gcongr
    calc _ ≤ (4 * R⁻¹) ^ 3 := by gcongr; exact profileCut_loc_dist hR hx hs hζ
      _ = _ := by ring

end Bounds

end ClosedNS.Flat
