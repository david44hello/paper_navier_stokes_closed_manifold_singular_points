-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.ProfileCut.Average

/-!
# Derivatives up to order two at a fixed scale

The derivatives of an average are bounded by averages of the derivatives. A function has size
`C R⁻ⁿ` at scale `R` at a point if its derivatives of order `m ≤ 2` there are at most `C R⁻ⁿ⁻ᵐ`.
This is stable under sums and products.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

/-- The derivatives of an average are bounded by the averages of the derivatives. -/
theorem profileCut_op_iterate {Ω : Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [FiniteDimensional ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω}
    [IsLocallyFiniteMeasure μ] {K : Set Ω} {α : Ω → ℝ} {β : Ω → E} (hK : IsCompact K)
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hα1 : ∀ ζ ∈ K, |α ζ| ≤ 1) {κ : ℝ} (n : ℕ) :
    ∀ (F F' : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
      [NormedSpace ℝ F'] (k : Ω → F →L[ℝ] F') (u : E → F), ContDiff ℝ ∞ k → ContDiff ℝ ∞ u →
      (∀ ζ ∈ K, ‖k ζ‖ ≤ κ) → ∀ x, ‖iteratedFDeriv ℝ n (profileCut_op μ K k α β u) x‖
        ≤ κ * ∫ ζ in K, ‖iteratedFDeriv ℝ n u (α ζ • x + β ζ)‖ ∂μ := by
  induction n with
  | zero =>
    intro F F' _ _ _ _ k u _ hu hκ x
    simp only [norm_iteratedFDeriv_zero]
    exact profileCut_op_norm_le hK hα.continuous hβ.continuous hκ hu.continuous x
  | succ n ih =>
    intro F F' _ _ _ _ k u hk hu hκ x
    simp only [← norm_iteratedFDeriv_fderiv]
    rw [profileCut_op_fderiv hK hk hα hβ hu]
    exact ih _ _ _ _ (profileCut_weight_contDiff hk hα) (hu.fderiv_right (by simp))
      (fun ζ hζ => profileCut_weight_norm (hκ ζ hζ) (hα1 ζ hζ)) x

section Scale

variable {F F' F'' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F''] {C C' R : ℝ} {n n' : ℕ}
  {f : E → F} {g : E → F'} {x : E}

/-- The function `f` has size `C R⁻ⁿ` at scale `R` at `x`. -/
def profileCut_Sc (C R : ℝ) (n : ℕ) (f : E → F) (x : E) : Prop :=
  ∀ m ≤ 2, ‖iteratedFDeriv ℝ m f x‖ ≤ C * R⁻¹ ^ (m + n)

theorem profileCut_Sc.mono (h : profileCut_Sc C R n f x) (hR : 0 < R) (hC : C ≤ C') :
    profileCut_Sc C' R n f x := fun m hm => (h m hm).trans (by gcongr)

theorem profileCut_Sc.add {g : E → F} (hf : profileCut_Sc C R n f x)
    (hg : profileCut_Sc C' R n g x) (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g) :
    profileCut_Sc (C + C') R n (fun y => f y + g y) x := fun m hm => by
  have h : iteratedFDeriv ℝ m (fun y => f y + g y) x
      = iteratedFDeriv ℝ m f x + iteratedFDeriv ℝ m g x :=
    iteratedFDeriv_add_apply (hfs.contDiffAt.of_le (by exact_mod_cast le_top))
      (hgs.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [h, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf m hm) (hg m hm))

theorem profileCut_Sc.bilin (B : F →L[ℝ] F' →L[ℝ] F'') (hf : profileCut_Sc C R n f x)
    (hg : profileCut_Sc C' R n' g x) (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g) (hR : 0 < R) :
    profileCut_Sc (4 * ‖B‖ * C * C') R (n + n') (fun y => B (f y) (g y)) x := fun m hm => by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hf 0 (by norm_num))
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have hC' : 0 ≤ C' := by
    have h := (norm_nonneg _).trans (hg 0 (by norm_num))
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  refine (B.norm_iteratedFDeriv_le_of_bilinear hfs hgs x (n := m)
    (by exact_mod_cast le_top)).trans ?_
  have h1 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖
      * ‖iteratedFDeriv ℝ (m - i) g x‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (C * C' * R⁻¹ ^ (m + (n + n'))) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e : R⁻¹ ^ (m + (n + n')) = R⁻¹ ^ (i + n) * R⁻¹ ^ (m - i + n') := by
      rw [← pow_add]
      congr 1
      omega
    calc _ ≤ (m.choose i : ℝ) * (C * R⁻¹ ^ (i + n)) * (C' * R⁻¹ ^ (m - i + n')) := by
          gcongr
          · exact hf i (hi'.trans hm)
          · exact hg (m - i) ((Nat.sub_le _ _).trans hm)
      _ = _ := by rw [e]; ring
  have h2 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) ≤ 4 := by
    have h3 := Nat.sum_range_choose m
    have h4 : (2 : ℕ) ^ m ≤ 4 := by
      calc 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hm
        _ = 4 := by norm_num
    exact_mod_cast h3.trans_le h4
  calc _ ≤ ‖B‖ * ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * (C * C' * R⁻¹ ^ (m + (n + n'))) := by gcongr
    _ = ‖B‖ * ((∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ))
          * (C * C' * R⁻¹ ^ (m + (n + n')))) := by rw [Finset.sum_mul]
    _ ≤ ‖B‖ * (4 * (C * C' * R⁻¹ ^ (m + (n + n')))) := by gcongr
    _ = _ := by ring

/-- A function multiplied with the scale. -/
theorem profileCut_Sc.scale (hf : profileCut_Sc C R (n + 1) f x) (hfs : ContDiff ℝ ∞ f)
    (hR : 0 < R) : profileCut_Sc C R n (fun y => R • f y) x := fun m hm => by
  have h : iteratedFDeriv ℝ m (fun y => R • f y) x = R • iteratedFDeriv ℝ m f x :=
    iteratedFDeriv_const_smul_apply (hfs.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [h, norm_smul, Real.norm_of_nonneg hR.le]
  calc _ ≤ R * (C * R⁻¹ ^ (m + (n + 1))) := by gcongr; exact hf m hm
    _ = _ := by rw [← add_assoc, pow_succ]; field_simp

/-- The position in units of the scale. -/
theorem profileCut_Sc_id (hR : 0 < R) (hx : ‖x‖ ≤ R) :
    profileCut_Sc 1 R 0 (fun y : E => R⁻¹ • y) x := fun m hm => by
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  have h1 : fderiv ℝ (fun y : E => R⁻¹ • y) = fun _ => R⁻¹ • ContinuousLinearMap.id ℝ E := by
    funext y
    exact ((hasFDerivAt_id y).const_smul R⁻¹).fderiv
  interval_cases m
  · rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg hr.le]
    simpa [inv_mul_le_iff₀ hR] using hx
  · rw [norm_iteratedFDeriv_one, h1, norm_smul, Real.norm_of_nonneg hr.le]
    simp
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, h1, fderiv_fun_const]
    simp only [norm_zero]
    positivity

/-- A fixed smooth function with compact support, seen at the scale `R`. -/
theorem profileCut_exists_Sc (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ M : ℝ, 0 < M ∧ ∀ R, 0 < R → ∀ x, profileCut_Sc M R 0 (fun y => f (R⁻¹ • y)) x := by
  have hb : ∀ m : ℕ, ∃ M : ℝ, ∀ y, ‖iteratedFDeriv ℝ m f y‖ ≤ M := fun m =>
    (hc.iteratedFDeriv m).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose M hM using hb
  refine ⟨|M 0| + |M 1| + |M 2| + 1, by positivity, fun R hR x m hm => ?_⟩
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  have h1 : iteratedFDeriv ℝ m (fun y => f (R⁻¹ • y)) x
      = R⁻¹ ^ m • iteratedFDeriv ℝ m f (R⁻¹ • x) :=
    congrFun (iteratedFDeriv_comp_const_smul R⁻¹ (hf.of_le (by exact_mod_cast le_top))) x
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm, add_zero]
  gcongr
  refine (hM m _).trans ?_
  have := abs_nonneg (M 0)
  have := abs_nonneg (M 1)
  have := abs_nonneg (M 2)
  interval_cases m
  · linarith [le_abs_self (M 0)]
  · linarith [le_abs_self (M 1)]
  · linarith [le_abs_self (M 2)]

end Scale

end ClosedNS.Flat
