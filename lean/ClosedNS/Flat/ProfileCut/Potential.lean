-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.ProfileCut.Local
public import ClosedNS.Flat.ProfileCut.Pressure

/-!
# A vector potential whose time derivative is bounded away from the origin

The potential `∫₀¹ l u(lx) × x dl` of the field itself has a time derivative that is not bounded near
time one. Instead the field is split into its average over balls of radius `L = R/8`, whose time
derivative is at most a multiple of `R⁻³` everywhere, and the difference, which has a local
potential. For `R/2 ≤ |x| ≤ R` the potential and its first two derivatives are bounded by multiples
of `1`, `R⁻¹`, `R⁻²` and the time derivative by a multiple of `R⁻²`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

section Avg

variable {K : ℝ} {U : ℝ → E → E} {p : ℝ → E → ℝ} {φ η : E → ℝ}

/-- The averages of the field and their first two derivatives. -/
theorem profileCut_avg_two (h : profileCut_Crit K U p) (hφ : profileCut_Kern φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t < 1, ∀ L, 0 < L → ∀ x, ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (profileCut_avg φ L (U t)) x‖ ≤ C * L⁻¹ ^ (m + 1) := by
  obtain ⟨κ, hκ0, hκ⟩ := hφ.exists_bound
  obtain ⟨κ', hκ'⟩ := (hφ.compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hφ.smooth.continuous_fderiv (by simp))
  have hκ'0 : 0 ≤ κ' := (norm_nonneg _).trans (hκ' 0)
  have hK := h.pos
  have hJ := profileCut_J_pos
  have hJ₁ := profileCut_J₁_pos
  refine ⟨κ * K * profileCut_J₁ + κ * K * profileCut_J + κ' * K * profileCut_J, by positivity,
    fun t ht L hL x m hm => ?_⟩
  have hu := h.slice ht
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hl : 0 < L⁻¹ := inv_pos.2 hL
  have hD : ∀ v, ContDiff ℝ ∞ fun y => fderiv ℝ (U t) y v := fun v =>
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hDb : ∀ v y, ‖fderiv ℝ (U t) y v‖ ≤ K * ‖v‖ * (√(1 - t) + ‖y‖)⁻¹ ^ 2 := fun v y => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ K * (√(1 - t) + ‖y‖)⁻¹ ^ 2 * ‖v‖ := by gcongr; exact h.b1 ht y
      _ = _ := by ring
  have hV := profileCut_avg_contDiff (ρ := L) hφ.smooth hu
  have n1 : 0 ≤ κ * K * profileCut_J₁ := by positivity
  have n2 : 0 ≤ κ * K * profileCut_J := by positivity
  have n3 : 0 ≤ κ' * K * profileCut_J := by positivity
  interval_cases m
  · rw [norm_iteratedFDeriv_zero, zero_add, pow_one]
    refine (profileCut_avg_le_one hκ hu.continuous hs hL hK.le (h.b0 ht) x).trans ?_
    gcongr
    linarith
  · rw [norm_iteratedFDeriv_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [profileCut_avg_fderiv hφ.smooth hu]
    refine (profileCut_avg_le_sq hκ (hD v).continuous hs hL (by positivity) (hDb v) x).trans ?_
    calc _ = κ * K * profileCut_J * L⁻¹ ^ (1 + 1) * ‖v‖ := by ring
      _ ≤ _ := by gcongr; linarith
  · rw [profileCut_norm_two]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hd : DifferentiableAt ℝ (fderiv ℝ (profileCut_avg φ L (U t))) x :=
      (hV.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have h1 : fderiv ℝ (fderiv ℝ (profileCut_avg φ L (U t))) x w v
        = profileCut_avg φ L (fun y => fderiv ℝ (fun y => fderiv ℝ (U t) y v) y w) x := by
      rw [← profileCut_avg_fderiv hφ.smooth (hD v),
        ← show (fun y => fderiv ℝ (profileCut_avg φ L (U t)) y v)
          = profileCut_avg φ L (fun y => fderiv ℝ (U t) y v) from
            funext fun y => profileCut_avg_fderiv hφ.smooth hu y v,
        fderiv_clm_apply hd (differentiableAt_const v)]
      simp
    have h2 := profileCut_avg_parts (ρ := L) hφ (hD v) x w
    have h3 := profileCut_avg_le_sq (χ := fun z => fderiv ℝ φ z w) (κ := κ' * ‖w‖)
      (fun z => ((fderiv ℝ φ z).le_opNorm w).trans (by gcongr; exact hκ' z))
      (hD v).continuous hs hL (by positivity) (hDb v) x
    rw [← norm_neg, ← h2, norm_smul, Real.norm_of_nonneg hL.le] at h3
    rw [h1]
    calc _ = L⁻¹ * (L * ‖profileCut_avg φ L
            (fun y => fderiv ℝ (fun y => fderiv ℝ (U t) y v) y w) x‖) := by field_simp
      _ ≤ L⁻¹ * (κ' * ‖w‖ * (K * ‖v‖) * profileCut_J * L⁻¹ ^ 2) := by gcongr
      _ = κ' * K * profileCut_J * L⁻¹ ^ (2 + 1) * ‖w‖ * ‖v‖ := by ring
      _ ≤ _ := by gcongr; linarith

/-- The averages of the time derivative. -/
theorem profileCut_avg_time (h : profileCut_Crit K U p) (hk : profileCut_Kernels φ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ t < 1, ∀ L, 0 < L → ∀ x,
      ‖profileCut_avg φ L (fun y => deriv (fun s => U s y) t) x‖ ≤ C * L⁻¹ ^ 3 := by
  choose C₁ hC₁ h₁ using fun k => profileCut_avg_pressure h hk k
  obtain ⟨C₂, hC₂, h₂⟩ := profileCut_avg_lap h hk.kern
  obtain ⟨C₃, hC₃, h₃⟩ := profileCut_avg_adv h hk.kern
  have p0 := hC₁ 0
  have p1 := hC₁ 1
  have p2 := hC₁ 2
  refine ⟨C₁ 0 + C₁ 1 + C₁ 2 + 3 * C₂ + 3 * C₃, by positivity, fun t ht L hL x => ?_⟩
  have hu := h.slice ht
  have hc := hk.kern.smooth.continuous
  have hcoord : ∀ i, |profileCut_avg φ L (fun y => deriv (fun s => U s y) t) x i|
      ≤ (C₁ i + C₂ + C₃) * L⁻¹ ^ 3 := fun i => by
    have hl := profileCut_continuous_coord (profileCut_lap_contDiff hu).continuous i
    have hG := profileCut_continuous_coord (profileCut_adv_contDiff hu).continuous i
    have hp := (profileCut_partial_contDiff (h.slice_p ht) (ee i)).continuous
    have e1 : profileCut_avg φ L (fun y => deriv (fun s => U s y) t) x i
        = profileCut_avg φ L (fun y => deriv (fun s => U s y) t i) x :=
      profileCut_avg_clm (EuclideanSpace.proj i : E →L[ℝ] ℝ) hc (h.time_contDiff ht).continuous x
    have e2 : profileCut_avg φ L (fun y => deriv (fun s => U s y) t i) x
        = profileCut_avg φ L (fun y => lap (U t) y i) x
          - profileCut_avg φ L (fun y => adv (U t) (U t) y i) x
          - profileCut_avg φ L (fun y => fderiv ℝ (p t) y (ee i)) x := by
      rw [← profileCut_avg_sub hc hl hG, ← profileCut_avg_sub hc
        (g := fun y => lap (U t) y i - adv (U t) (U t) y i) (hl.sub hG) hp]
      congr 1
      funext y
      have e3 : deriv (fun s => U s y) t
          = lap (U t) y - adv (U t) (U t) y - gradient (p t) y := by
        rw [h.gradient_eq ht y]; abel
      rw [← profileCut_gradient_apply, e3]
      rfl
    rw [e1, e2]
    have b1 := abs_le.1 (h₁ i t ht x L hL)
    have b2 := abs_le.1 (h₂ t ht x L hL i)
    have b3 := abs_le.1 (h₃ t ht x L hL i)
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  refine (profileCut_norm_le_sum _).trans ?_
  linarith [hcoord 0, hcoord 1, hcoord 2]

/-- The averages of a solenoidal field are solenoidal. -/
theorem profileCut_avg_divg (hφ : profileCut_Kern φ) {L : ℝ} {u : E → E} (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, divg u x = 0) (x : E) : divg (profileCut_avg φ L u) x = 0 := by
  have hc := hφ.smooth.continuous
  have hD : ∀ i, Continuous fun y => fderiv ℝ u y (ee i) := fun i =>
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : ∀ i, fderiv ℝ (profileCut_avg φ L u) x (ee i) i
      = profileCut_avg φ L (fun y => fderiv ℝ u y (ee i) i) x := fun i => by
    rw [profileCut_avg_fderiv hφ.smooth hu]
    exact profileCut_avg_clm (EuclideanSpace.proj i : E →L[ℝ] ℝ) hc (hD i) x
  rw [divg, Finset.sum_congr rfl fun i _ => h1 i,
    ← profileCut_avg_sum hc fun i => profileCut_continuous_coord (hD i) i]
  have h2 : (fun y => ∑ i, fderiv ℝ u y (ee i) i) = fun _ => 0 := funext hdiv
  rw [h2]
  simp [profileCut_avg]

end Avg

/-! ### The potential of the averages -/

/-- The average `∫₀¹ l u(lx) dl`. -/
def profileCut_rad (u : E → E) : E → E :=
  profileCut_op volume (Icc (0 : ℝ) 1) (fun l => l • ContinuousLinearMap.id ℝ E) (fun l => l)
    (fun _ => 0) u

theorem profileCut_radWeight_contDiff :
    ContDiff ℝ ∞ fun l : ℝ => l • ContinuousLinearMap.id ℝ E :=
  contDiff_id.smul contDiff_const

theorem profileCut_radWeight_norm {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ‖l • ContinuousLinearMap.id ℝ E‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg hl.1]
  calc l * ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 * 1 := by
        gcongr
        · exact hl.2
        · exact ContinuousLinearMap.norm_id_le
    _ = 1 := one_mul 1

theorem profileCut_rad_contDiff {u : E → E} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (profileCut_rad u) :=
  profileCut_op_contDiff isCompact_Icc profileCut_radWeight_contDiff contDiff_id contDiff_const hu

/-- The potential of a field in terms of its radial average. -/
theorem profileCut_pot_eq {u : E → E} (hu : Continuous u) (x : E) :
    cutoff_pot u x = cutoff_cross (profileCut_rad u x) x := by
  have hi : IntegrableOn (fun l : ℝ => l • u (l • x)) (Icc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  have h1 := ContinuousLinearMap.integral_comp_comm (cutoff_cross.flip x) hi
  have h2 : profileCut_rad u x = ∫ l in Icc (0 : ℝ) 1, l • u (l • x) := by
    simp [profileCut_rad, profileCut_op]
  rw [h2, cutoff_pot, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ h1
  refine setIntegral_congr_fun measurableSet_Icc fun l _ => ?_
  show l • cutoff_cross (u (l • x)) x = cutoff_cross (l • u (l • x)) x
  rw [map_smul]
  rfl

theorem profileCut_rad_le {u : E → E} (hu : ContDiff ℝ ∞ u) {m : ℕ} {N : ℝ}
    (hN : ∀ y, ‖iteratedFDeriv ℝ m u y‖ ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ m (profileCut_rad u) x‖ ≤ N := by
  refine (profileCut_op_iterate (κ := 1) isCompact_Icc contDiff_id contDiff_const
    (fun l hl => by rw [id, abs_of_nonneg hl.1]; exact hl.2) m E E _ u
    profileCut_radWeight_contDiff hu (fun l hl => profileCut_radWeight_norm hl) x).trans ?_
  have hci : Continuous (iteratedFDeriv ℝ m u) :=
    hu.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have h := profileCut_setIntegral_le (μ := volume) (K := Icc (0 : ℝ) 1) isCompact_Icc
    (f := fun l => ‖iteratedFDeriv ℝ m u (id l • x + 0)‖)
    ((hci.comp (by fun_prop)).norm) fun l _ => hN _
  rw [one_mul]
  simpa using h

/-! ### The potential -/

/-- The vector potential at the scale `R`. -/
def profileCut_potential (φ : E → ℝ) (R : ℝ) (u : E → E) (x : E) : E :=
  profileCut_loc φ (R / 8) u x + cutoff_pot (profileCut_avg φ (R / 8) u) x

section Main

variable {K : ℝ} {U : ℝ → E → E} {p : ℝ → E → ℝ} {φ η : E → ℝ} {R : ℝ}

/-- The curl of the potential is the field. -/
theorem profileCut_potential_curl (h : profileCut_Crit K U p) (hk : profileCut_Kernels φ η)
    {t : ℝ} (ht : t < 1) (x : E) :
    cutoff_curl (fderiv ℝ (profileCut_potential φ R (U t)) x) = U t x := by
  have hφ := hk.kern.smooth
  have hu := h.slice ht
  have hV : ContDiff ℝ ∞ (profileCut_avg φ (R / 8) (U t)) := profileCut_avg_contDiff hφ hu
  have d1 : DifferentiableAt ℝ (profileCut_loc φ (R / 8) (U t)) x :=
    (profileCut_loc_contDiff hφ hu).differentiable (by simp) x
  have d2 : DifferentiableAt ℝ (cutoff_pot (profileCut_avg φ (R / 8) (U t))) x :=
    (cutoff_hasFDerivAt_pot hV x).differentiableAt
  have e : fderiv ℝ (profileCut_potential φ R (U t)) x
      = fderiv ℝ (profileCut_loc φ (R / 8) (U t)) x
        + fderiv ℝ (cutoff_pot (profileCut_avg φ (R / 8) (U t))) x := fderiv_add d1 d2
  rw [e, map_add, profileCut_curl_loc hφ hk.one hu (h.div_free t ht),
    cutoff_curl_pot hV (profileCut_avg_divg hk.kern hu (h.div_free t ht))]
  exact sub_add_cancel _ _

/-- The potential of the averages at the scale `R`. -/
theorem profileCut_pot_Sc {u : E → E} (hu : ContDiff ℝ ∞ u) {C : ℝ} (hR : 0 < R)
    (hb : ∀ y, ∀ m ≤ 2, ‖iteratedFDeriv ℝ m u y‖ ≤ C * R⁻¹ ^ (m + 1)) {x : E} (hx : ‖x‖ ≤ R) :
    profileCut_Sc (4 * ‖cutoff_cross‖ * C * 1) R 0 (cutoff_pot u) x := by
  have hrs := profileCut_rad_contDiff hu
  have s2 : profileCut_Sc C R (0 + 1) (profileCut_rad u) x := fun m hm =>
    profileCut_rad_le hu (fun y => hb y m hm) x
  have s3 := (s2.scale hrs hR).bilin cutoff_cross (profileCut_Sc_id hR hx) (hrs.const_smul R)
    (contDiff_const_smul R⁻¹) hR
  have e : cutoff_pot u = fun y => cutoff_cross (R • profileCut_rad u y) (R⁻¹ • y) := by
    funext y
    rw [profileCut_pot_eq hu.continuous y, map_smul, map_smul]
    show _ = R⁻¹ • R • cutoff_cross (profileCut_rad u y) y
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  rw [e]
  exact s3

theorem profileCut_pot_contDiff {u : E → E} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (cutoff_pot u) := by
  rw [show cutoff_pot u = fun y => cutoff_cross (profileCut_rad u y) y from
    funext fun y => profileCut_pot_eq hu.continuous y]
  exact (cutoff_cross.contDiff.comp (profileCut_rad_contDiff hu)).clm_apply contDiff_id

/-- The time derivative of the potential of a field that depends on time. -/
theorem profileCut_pot_deriv {V : ℝ → E → E}
    (hV : ContDiffOn ℝ ∞ (fun z : ℝ × E => V z.1 z.2) (Iio 1 ×ˢ univ)) {t : ℝ} (ht : t < 1)
    {N : ℝ} (hb : ∀ y, ‖deriv (fun s => V s y) t‖ ≤ N) (x : E) :
    DifferentiableAt ℝ (fun s => cutoff_pot (V s) x) t ∧
      ‖deriv (fun s => cutoff_pot (V s) x) t‖ ≤ ‖cutoff_cross‖ * N * ‖x‖ := by
  have hd2 : HasDerivAt (fun s => profileCut_rad (V s) x)
      (profileCut_rad (fun y => deriv (fun s => V s y) t) x) t :=
    profileCut_op_deriv (μ := volume) (K := Icc (0 : ℝ) 1) isCompact_Icc
      profileCut_radWeight_contDiff contDiff_id (contDiff_const (c := (0 : E))) hV ht x
  have hd3 : HasDerivAt (fun s => cutoff_cross (profileCut_rad (V s) x) x)
      (cutoff_cross (profileCut_rad (fun y => deriv (fun s => V s y) t) x) x) t :=
    (cutoff_cross.flip x).hasFDerivAt.comp_hasDerivAt t hd2
  have e : (fun s => cutoff_pot (V s) x) =ᶠ[𝓝 t]
      fun s => cutoff_cross (profileCut_rad (V s) x) x := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    exact profileCut_pot_eq (profileCut_slice hV hs).continuous x
  have hd4 := hd3.congr_of_eventuallyEq e
  refine ⟨hd4.differentiableAt, ?_⟩
  have hVt : ContDiff ℝ ∞ fun y => deriv (fun s => V s y) t :=
    profileCut_slice (a := fun t y => deriv (fun s => V s y) t) (profileCut_contDiffOn_time hV) ht
  have hrad := profileCut_rad_le (m := 0) hVt (fun y => by
    rw [norm_iteratedFDeriv_zero]; exact hb y) x
  rw [norm_iteratedFDeriv_zero] at hrad
  rw [hd4.deriv]
  exact (cutoff_cross.le_opNorm₂ _ _).trans (by gcongr)

/-- The local potential of a field that is smooth in time and space. -/
theorem profileCut_loc_contDiffOn (hφ : ContDiff ℝ ∞ φ) (L : ℝ)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × E => U z.1 z.2) (Iio 1 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => profileCut_loc φ L (U z.1) z.2) (Iio 1 ×ˢ univ) := by
  have h1 := profileCut_op_contDiffOn (μ := (volume : Measure (E × ℝ))) (K := profileCut_box)
    (k := profileCut_locWeight φ L) (α := fun _ => (1 : ℝ)) (β := profileCut_shift L)
    profileCut_isCompact_box (profileCut_locWeight_contDiff hφ) contDiff_const
    profileCut_shift_contDiff hU
  exact h1

theorem profileCut_potential_contDiffOn (hφ : ContDiff ℝ ∞ φ) (R : ℝ)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × E => U z.1 z.2) (Iio 1 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => profileCut_potential φ R (U z.1) z.2) (Iio 1 ×ˢ univ) := by
  have h1 := profileCut_loc_contDiffOn hφ (R / 8) hU
  have h2 := cutoff_contDiffOn_pot (U := fun t => profileCut_avg φ (R / 8) (U t))
    (profileCut_avg_contDiffOn hφ hU)
  unfold profileCut_potential
  exact ContDiffOn.add h1 h2

theorem profileCut_exists_potential (h : profileCut_Crit K U p) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 0 < R → ∃ A : ℝ → E → E,
      ContDiffOn ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (Iio 1 ×ˢ univ) ∧
      (∀ t < 1, ∀ x, cutoff_curl (fderiv ℝ (A t) x) = U t x) ∧
      ∀ t < 1, ∀ x, R / 2 ≤ ‖x‖ → ‖x‖ ≤ R →
        profileCut_Sc C R 0 (A t) x ∧ ‖deriv (fun s => A s x) t‖ ≤ C * R⁻¹ ^ 2 := by
  obtain ⟨φ, η, hk⟩ := profileCut_exists_kernels
  have hφ := hk.kern.smooth
  obtain ⟨κ, hκ0, hκ⟩ := hk.kern.exists_bound
  obtain ⟨C₀, hC₀, h₀⟩ := profileCut_pressure h
  obtain ⟨C₁, hC₁, h₁⟩ := profileCut_loc_bounds h hφ hκ0 hκ hC₀ fun t ht x => (h₀ t ht x).2
  obtain ⟨C₂, hC₂, h₂⟩ := profileCut_avg_two h hk.kern
  obtain ⟨C₃, hC₃, h₃⟩ := profileCut_avg_time h hk
  have hB0 : 0 ≤ ‖cutoff_cross‖ := norm_nonneg cutoff_cross
  refine ⟨C₁ + 4 * ‖cutoff_cross‖ * (512 * C₂) * 1 + ‖cutoff_cross‖ * (512 * C₃), by positivity,
    fun R hR => ?_⟩
  have hR8 : 0 < R / 8 := by positivity
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  have hinv : (R / 8)⁻¹ = 8 * R⁻¹ := by field_simp
  refine ⟨fun t => profileCut_potential φ R (U t),
    profileCut_potential_contDiffOn hφ R h.smooth,
    fun t ht x => profileCut_potential_curl h hk ht x, fun t ht x hx hx' => ⟨?_, ?_⟩⟩
  · -- the derivatives in space
    have hu := h.slice ht
    have hV : ContDiff ℝ ∞ (profileCut_avg φ (R / 8) (U t)) := profileCut_avg_contDiff hφ hu
    have s3 := profileCut_pot_Sc (C := 512 * C₂) hV hR (fun y m hm => by
      refine (h₂ t ht (R / 8) hR8 y m hm).trans ?_
      rw [hinv, mul_pow]
      have : (8 : ℝ) ^ (m + 1) ≤ 512 := by
        calc (8 : ℝ) ^ (m + 1) ≤ 8 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 512 := by norm_num
      calc C₂ * (8 ^ (m + 1) * R⁻¹ ^ (m + 1)) ≤ C₂ * (512 * R⁻¹ ^ (m + 1)) := by gcongr
        _ = _ := by ring) hx'
    refine ((h₁ R hR t ht x hx).1.add s3 (profileCut_loc_contDiff hφ hu)
      (profileCut_pot_contDiff hV)).mono hR ?_
    have : 0 ≤ ‖cutoff_cross‖ * (512 * C₃) := by positivity
    linarith
  · -- the derivative in time
    have hlocj := profileCut_loc_contDiffOn hφ (R / 8) h.smooth
    have hVj : ContDiffOn ℝ ∞ (fun z : ℝ × E => (fun t => profileCut_avg φ (R / 8) (U t)) z.1 z.2)
        (Iio 1 ×ˢ univ) := profileCut_avg_contDiffOn hφ h.smooth
    have hd1 : DifferentiableAt ℝ (fun s => profileCut_loc φ (R / 8) (U s) x) t :=
      profileCut_path_differentiableAt (a := fun s => profileCut_loc φ (R / 8) (U s)) hlocj x ht
    obtain ⟨hd2, b2⟩ := profileCut_pot_deriv hVj ht (N := 512 * C₃ * R⁻¹ ^ 3) (fun y => by
      rw [(profileCut_avg_deriv hφ h.smooth ht y).deriv]
      refine (h₃ t ht (R / 8) hR8 y).trans (le_of_eq ?_)
      rw [hinv]
      ring) x
    have e : deriv (fun s => profileCut_potential φ R (U s) x) t
        = deriv (fun s => profileCut_loc φ (R / 8) (U s) x) t
          + deriv (fun s => cutoff_pot (profileCut_avg φ (R / 8) (U s)) x) t :=
      deriv_fun_add hd1 hd2
    show ‖deriv (fun s => profileCut_potential φ R (U s) x) t‖ ≤ _
    rw [e]
    have b3 : ‖cutoff_cross‖ * (512 * C₃ * R⁻¹ ^ 3) * ‖x‖
        ≤ ‖cutoff_cross‖ * (512 * C₃) * R⁻¹ ^ 2 := by
      calc _ ≤ ‖cutoff_cross‖ * (512 * C₃ * R⁻¹ ^ 3) * R := by gcongr
        _ = _ := by field_simp
    refine (norm_add_le _ _).trans ((add_le_add (h₁ R hR t ht x hx).2 (b2.trans b3)).trans ?_)
    have : 0 ≤ 4 * ‖cutoff_cross‖ * (512 * C₂) * 1 * R⁻¹ ^ 2 := by positivity
    linarith

end Main

end ClosedNS.Flat
