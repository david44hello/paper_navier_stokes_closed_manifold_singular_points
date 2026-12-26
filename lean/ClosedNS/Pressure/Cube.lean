-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defs

/-!
# Functions on a cube are divergences up to one bump function

A smooth function that vanishes outside a closed cube is a multiple of a fixed bump function plus
a sum of partial derivatives of smooth functions that vanish outside the same cube.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace ClosedNS

/-- The coordinate vectors. -/
abbrev pressure_v (i : Fin 3) : E := EuclideanSpace.single i (1 : ℝ)

/-- The closed cube of half side `r` about `a`. -/
def pressure_cube (a : E) (r : ℝ) : Set E := {y | ∀ i, |y i - a i| ≤ r}

/-- The point `y` with its coordinate number `i` replaced by `s`. -/
def pressure_up (i : Fin 3) (y : E) (s : ℝ) : E := y + (s - y i) • pressure_v i

theorem pressure_up_same (i : Fin 3) (y : E) (s : ℝ) : pressure_up i y s i = s := by
  simp [pressure_up]

theorem pressure_up_ne {i j : Fin 3} (h : j ≠ i) (y : E) (s : ℝ) :
    pressure_up i y s j = y j := by
  simp [pressure_up, h]

theorem pressure_up_self (i : Fin 3) (y : E) : pressure_up i y (y i) = y := by
  simp [pressure_up]

theorem pressure_up_up (i : Fin 3) (y : E) (s t : ℝ) :
    pressure_up i (pressure_up i y s) t = pressure_up i y t := by
  ext j
  by_cases h : j = i
  · subst h; simp [pressure_up_same]
  · simp [pressure_up_ne h]

theorem pressure_up_smooth (i : Fin 3) :
    ContDiff ℝ ∞ fun z : E × ℝ => pressure_up i z.1 z.2 := by
  unfold pressure_up
  fun_prop

theorem pressure_up_notMem {i j : Fin 3} (h : j ≠ i) {a y : E} {r : ℝ}
    (hy : r < |y j - a j|) (s : ℝ) : pressure_up i y s ∉ pressure_cube a r := fun hm => by
  have h1 := hm j
  rw [pressure_up_ne h] at h1
  linarith

theorem pressure_up_notMem_same {i : Fin 3} {a y : E} {r s : ℝ}
    (hs : r < |s - a i|) : pressure_up i y s ∉ pressure_cube a r := fun hm => by
  have h1 := hm i
  rw [pressure_up_same] at h1
  linarith

/-- A smooth function that vanishes outside a set. -/
structure pressure_Supp (K : Set E) (h : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  zero : ∀ y, y ∉ K → h y = 0

/-- The integral over one coordinate. -/
def pressure_avg (a : E) (r : ℝ) (i : Fin 3) (h : E → ℝ) (y : E) : ℝ :=
  ∫ s in (a i - r)..(a i + r), h (pressure_up i y s)

theorem pressure_avg_smooth (a : E) (r : ℝ) (i : Fin 3) {h : E → ℝ}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (pressure_avg a r i h) :=
  ContDiff.parametric_intervalIntegral (n := ⊤)
    (f := fun z : E × ℝ => h (pressure_up i z.1 z.2)) (hh.comp (pressure_up_smooth i))

theorem pressure_avg_up (a : E) (r : ℝ) (i : Fin 3) (h : E → ℝ)
    (y : E) (s : ℝ) :
    pressure_avg a r i h (pressure_up i y s) = pressure_avg a r i h y := by
  simp only [pressure_avg, pressure_up_up]

/-- A function with integral zero over one coordinate is a partial derivative. -/
theorem pressure_primitive {a : E} {r : ℝ} {i : Fin 3}
    {k : E → ℝ} (hk : pressure_Supp (pressure_cube a r) k)
    (h0 : ∀ y, pressure_avg a r i k y = 0) :
    ∃ g, pressure_Supp (pressure_cube a r) g ∧ ∀ y, fderiv ℝ g y (pressure_v i) = k y := by
  have hc : ∀ y, Continuous fun s => k (pressure_up i y s) := fun y =>
    hk.smooth.continuous.comp ((pressure_up_smooth i).continuous.comp (by fun_prop :
      Continuous fun s : ℝ => (y, s)))
  set g : E → ℝ := fun y => ∫ s in (a i - r)..(y i), k (pressure_up i y s) with hg
  have hg' : g = fun y => (y i - (a i - r)) *
      ∫ τ in (0 : ℝ)..1, k (pressure_up i y (a i - r + (y i - (a i - r)) * τ)) := by
    funext y
    have h1 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun s => k (pressure_up i y s)) (y i - (a i - r)) (a i - r)
    rw [smul_eq_mul] at h1
    rw [h1, hg]
    simp
  have hsm : ContDiff ℝ ∞ g := by
    rw [hg']
    have h2 : ContDiff ℝ ∞ fun y : E =>
        ∫ τ in (0 : ℝ)..1, k (pressure_up i y (a i - r + (y i - (a i - r)) * τ)) :=
      ContDiff.parametric_intervalIntegral (n := ⊤)
        (f := fun z : E × ℝ =>
          k (pressure_up i z.1 (a i - r + (z.1 i - (a i - r)) * z.2)))
        (hk.smooth.comp ((pressure_up_smooth i).comp (by fun_prop :
          ContDiff ℝ ∞ fun z : E × ℝ => (z.1, a i - r + (z.1 i - (a i - r)) * z.2))))
    exact (by fun_prop : ContDiff ℝ ∞ fun y : E => y i - (a i - r)).mul h2
  refine ⟨g, ⟨hsm, fun y hy => ?_⟩, fun y => ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, r < |y j - a j| := by
      simpa [pressure_cube] using hy
    by_cases hji : j = i
    · subst hji
      rcases lt_abs.1 hj with h1 | h1
      · have h2 : ∫ s in (a j + r)..(y j), k (pressure_up j y s) = 0 := by
          rw [intervalIntegral.integral_congr_ae (g := fun _ => 0)
            (ae_of_all _ fun s hs => hk.zero _ (pressure_up_notMem_same ?_))]
          · simp
          · rw [uIoc_of_le (by linarith)] at hs
            exact lt_abs.2 (Or.inl (by linarith [hs.1]))
        change ∫ s in (a j - r)..(y j), k (pressure_up j y s) = 0
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hc y).intervalIntegrable _ (a j + r)) ((hc y).intervalIntegrable _ _), h2, add_zero]
        exact h0 y
      · change ∫ s in (a j - r)..(y j), k (pressure_up j y s) = 0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr_Ioo_of_le
          (g := fun _ => 0) (by linarith)
          (fun s hs => hk.zero _ (pressure_up_notMem_same
            (lt_abs.2 (Or.inr (by linarith [hs.2])))))]
        simp
    · change ∫ s in (a i - r)..(y i), k (pressure_up i y s) = 0
      simp [hk.zero _ (pressure_up_notMem hji hj _)]
  · have h1 : HasDerivAt (fun c : ℝ => y + c • pressure_v i) (pressure_v i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (pressure_v i)).const_add y
    have h2 : HasDerivAt (fun c : ℝ => g (y + c • pressure_v i))
        (fderiv ℝ g y (pressure_v i)) 0 := by
      have h3 : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • pressure_v i) := by
        simpa using (hsm.differentiable (by simp) y).hasFDerivAt
      exact h3.comp_hasDerivAt 0 h1
    have h4 : (fun c : ℝ => g (y + c • pressure_v i))
        = fun c => ∫ s in (a i - r)..(y i + c), k (pressure_up i y s) := by
      funext c
      have h5 : y + c • pressure_v i = pressure_up i y (y i + c) := by simp [pressure_up]
      rw [h5, hg]
      simp only [pressure_up_same, pressure_up_up]
    have h6 : HasDerivAt (fun u => ∫ s in (a i - r)..u, k (pressure_up i y s))
        (k (pressure_up i y (y i))) (y i + 0) := by
      rw [add_zero]
      exact intervalIntegral.integral_hasDerivAt_right ((hc y).intervalIntegrable _ _)
        ((hc y).stronglyMeasurableAtFilter _ _) (hc y).continuousAt
    have h7 : HasDerivAt (fun c : ℝ => g (y + c • pressure_v i)) (k y) 0 := by
      rw [h4]
      have := h6.comp_const_add (y i) 0
      rwa [pressure_up_self] at this
    exact h2.unique h7

/-- A bump function on the line with integral one. -/
theorem pressure_bump (b : ℝ) {r : ℝ} (hr : 0 < r) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ s, 0 ≤ θ s) ∧ 0 < θ b ∧ (∀ s, r < |s - b| → θ s = 0) ∧
      ∫ s in (b - r)..(b + r), θ s = 1 := by
  let f : ContDiffBump b := ⟨r / 2, r, by linarith, by linarith⟩
  have hz : ∀ s, r ≤ |s - b| → f s = 0 := fun s hs => f.zero_of_le_dist (by
    rw [Real.dist_eq]; exact hs)
  have hpos : 0 < ∫ s in (b - r)..(b + r), f s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (f.continuous.intervalIntegrable _ _) (fun s hs => ?_) (by linarith)
    refine f.pos_of_mem_ball ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨fun s => (∫ s in (b - r)..(b + r), f s)⁻¹ * f s, contDiff_const.mul f.contDiff,
    fun s => mul_nonneg (inv_nonneg.2 hpos.le) f.nonneg,
    mul_pos (inv_pos.2 hpos) (f.pos_of_mem_ball (mem_ball_self hr)), fun s hs => ?_, ?_⟩
  · simp [hz s hs.le]
  · rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- One step: the average over one coordinate, times a bump function in this coordinate. -/
theorem pressure_step {a : E} {r : ℝ} {θ : ℝ → ℝ} (i : Fin 3)
    (hθ : ContDiff ℝ ∞ θ) (hz : ∀ s, r < |s - a i| → θ s = 0)
    (h1 : ∫ s in (a i - r)..(a i + r), θ s = 1) {h : E → ℝ}
    (hh : pressure_Supp (pressure_cube a r) h) :
    pressure_Supp (pressure_cube a r) (fun y => θ (y i) * pressure_avg a r i h y) ∧
    ∃ g, pressure_Supp (pressure_cube a r) g ∧
      ∀ y, h y = θ (y i) * pressure_avg a r i h y + fderiv ℝ g y (pressure_v i) := by
  have hP : pressure_Supp (pressure_cube a r) (fun y => θ (y i) * pressure_avg a r i h y) := by
    refine ⟨(hθ.comp (by fun_prop : ContDiff ℝ ∞ fun y : E => y i)).mul
      (pressure_avg_smooth a r i hh.smooth), fun y hy => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, r < |y j - a j| := by
      simpa [pressure_cube] using hy
    by_cases hji : j = i
    · subst hji
      simp only [hz _ hj, zero_mul]
    · have : pressure_avg a r i h y = 0 := by
        rw [pressure_avg]
        simp [hh.zero _ (pressure_up_notMem hji hj _)]
      simp only [this, mul_zero]
  refine ⟨hP, ?_⟩
  obtain ⟨g, hg, hg'⟩ := pressure_primitive (a := a) (r := r) (i := i)
    (k := fun y => h y - θ (y i) * pressure_avg a r i h y)
    ⟨hh.smooth.sub hP.smooth, fun y hy => by
      have h2 := hP.zero y hy
      simp only at h2 ⊢
      rw [hh.zero y hy, h2, sub_zero]⟩ (fun y => by
      have hc : Continuous fun s => h (pressure_up i y s) :=
        hh.smooth.continuous.comp ((pressure_up_smooth i).continuous.comp (by fun_prop :
          Continuous fun s : ℝ => (y, s)))
      rw [pressure_avg]
      simp only [pressure_up_same, pressure_avg_up]
      have h3 : ∫ s in (a i - r)..(a i + r),
          (h (pressure_up i y s) - θ s * pressure_avg a r i h y)
          = (∫ s in (a i - r)..(a i + r), h (pressure_up i y s))
            - ∫ s in (a i - r)..(a i + r), θ s * pressure_avg a r i h y :=
        intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
          ((hθ.continuous.mul continuous_const).intervalIntegrable _ _)
      rw [h3, intervalIntegral.integral_mul_const, h1, one_mul]
      exact sub_self _)
  exact ⟨g, hg, fun y => by rw [hg' y]; ring⟩

theorem pressure_cube_compact (a : E) (r : ℝ) : IsCompact (pressure_cube a r) := by
  have h1 : pressure_cube a r = (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹'
      (Set.pi univ fun i => closedBall (a i) r) := by
    ext y
    simp [pressure_cube, Real.dist_eq]
  rw [h1, Homeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun i => isCompact_closedBall _ _

theorem pressure_ball_cube (a : E) (r : ℝ) : ball a r ⊆ pressure_cube a r := by
  intro y hy i
  have h1 := EuclideanSpace.norm_eq (y - a)
  have h2 : ‖(y - a) i‖ ≤ ‖y - a‖ := PiLp.norm_apply_le (y - a) i
  rw [mem_ball, dist_eq_norm] at hy
  have h3 : ‖(y - a) i‖ = |y i - a i| := by simp
  linarith

theorem pressure_cube_ball {a : E} {r R : ℝ} (hr : 3 * r < R) :
    pressure_cube a r ⊆ ball a R := by
  intro y hy
  rw [mem_ball, dist_eq_norm]
  have h1 : y - a = ∑ i, (y i - a i) • pressure_v i := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three]
  have h2 : ‖y - a‖ ≤ ∑ i : Fin 3, |y i - a i| := by
    conv_lhs => rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp [norm_smul]
  have h3 : ∑ i : Fin 3, |y i - a i| ≤ ∑ _i : Fin 3, r := Finset.sum_le_sum fun i _ => hy i
  simp at h3
  linarith

/-- Every smooth function on the cube is a multiple of one bump function plus a sum of partial
derivatives. -/
theorem pressure_decomp (a : E) {r : ℝ} (hr : 0 < r) :
    ∃ Θ, pressure_Supp (pressure_cube a r) Θ ∧ 0 < ∫ y, Θ y ∧
      ∀ h, pressure_Supp (pressure_cube a r) h → ∃ (c : ℝ) (g : Fin 3 → E → ℝ),
        (∀ i, pressure_Supp (pressure_cube a r) (g i)) ∧
        ∀ y, h y = c * Θ y + ∑ i, fderiv ℝ (g i) y (pressure_v i) := by
  choose θ hθ hnn hpos hz h1 using fun i => pressure_bump (a i) hr
  set Θ : E → ℝ := fun y => θ 0 (y 0) * θ 1 (y 1) * θ 2 (y 2) with hΘ
  have hsm : ContDiff ℝ ∞ Θ :=
    (((hθ 0).comp (by fun_prop : ContDiff ℝ ∞ fun y : E => y 0)).mul
      ((hθ 1).comp (by fun_prop : ContDiff ℝ ∞ fun y : E => y 1))).mul
      ((hθ 2).comp (by fun_prop : ContDiff ℝ ∞ fun y : E => y 2))
  have hs : pressure_Supp (pressure_cube a r) Θ := by
    refine ⟨hsm, fun y hy => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, r < |y j - a j| := by
      simpa [pressure_cube] using hy
    have h2 := hz j _ hj
    fin_cases j <;> simp only [hΘ] <;> simp at h2 <;> simp [h2]
  have hcs : HasCompactSupport Θ := HasCompactSupport.intro (pressure_cube_compact a r) hs.zero
  refine ⟨Θ, hs, ?_, fun h hh => ?_⟩
  · refine hsm.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs
      (fun y => mul_nonneg (mul_nonneg (hnn 0 _) (hnn 1 _)) (hnn 2 _)) (x := a) ?_
    exact (mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)).ne'
  · obtain ⟨p0, g0, hg0, e0⟩ := pressure_step 0 (hθ 0) (hz 0) (h1 0) hh
    obtain ⟨p1, g1, hg1, e1⟩ := pressure_step 1 (hθ 1) (hz 1) (h1 1) p0
    obtain ⟨p2, g2, hg2, e2⟩ := pressure_step 2 (hθ 2) (hz 2) (h1 2) p1
    refine ⟨∫ s2 in (a 2 - r)..(a 2 + r), ∫ s1 in (a 1 - r)..(a 1 + r),
      ∫ s0 in (a 0 - r)..(a 0 + r), h !₂[s0, s1, s2], ![g0, g1, g2], ?_, fun y => ?_⟩
    · intro i
      fin_cases i
      exacts [hg0, hg1, hg2]
    · have hpt : ∀ s0 s1 s2 : ℝ,
          pressure_up 0 (pressure_up 1 (pressure_up 2 y s2) s1) s0 = !₂[s0, s1, s2] := by
        intro s0 s1 s2
        ext j
        fin_cases j <;> simp [pressure_up]
      rw [e0 y, e1 y, e2 y, Fin.sum_univ_three]
      simp only [pressure_avg, hpt, intervalIntegral.integral_const_mul,
        pressure_up_ne (show (0 : Fin 3) ≠ 1 by decide),
        pressure_up_ne (show (0 : Fin 3) ≠ 2 by decide),
        pressure_up_ne (show (1 : Fin 3) ≠ 2 by decide), hΘ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring

end ClosedNS
