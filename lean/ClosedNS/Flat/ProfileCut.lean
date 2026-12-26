-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Inputs
public import ClosedNS.Flat.Cutoff
public import ClosedNS.Flat.Glue.Whole
public import ClosedNS.Flat.ProfileCut.Regions

/-!
# The cutoff of the profile with its pressure, and pointwise bounds of second order

The bounds (4.1) of the paper for the profile, its pressure and its time derivative, and the
solenoidal cutoff with the bounds of the equation defect on the transition annulus.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS.Flat

/-- A solenoidal cutoff `a` of the field of a profile at radius `R`, and a cutoff `ϖ` of its
pressure, with the pointwise bounds (4.1), where `d = √(1-t) + ‖x‖`, and with an equation defect
of size `R⁻³`. -/
structure IsGoodCutoff (P : Profile) (C R : ℝ) (a : ℝ → E → E) (ϖ : ℝ → E → ℝ) : Prop where
  cutoff : IsCutoff P C R a
  smooth_p : ContDiffOn ℝ ∞ (fun z : ℝ × E => ϖ z.1 z.2) (Iio 1 ×ˢ univ)
  support_p : ∃ r < R, ∀ t < 1, tsupport (ϖ t) ⊆ closedBall 0 r
  bound_zero : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, ‖a t x‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹
  bound_one : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, ‖grad (a t) x‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 2
  bound_two : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x,
    ‖iteratedFDeriv ℝ 2 (a t) x‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 3
  bound_time : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x,
    ‖deriv (fun s => a s x) t‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 3
  bound_p : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, ‖gradient (ϖ t) x‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 3
  defect : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x,
    ‖deriv (fun s => a s x) t - lap (a t) x + adv (a t) (a t) x + gradient (ϖ t) x‖
      ≤ C * R⁻¹ ^ 3

/-- The second derivatives of the field of a profile, from the interior estimate. -/
theorem profile_bound_two (hPV : PineauVicol_9_1) (P : Profile) : ∃ C : ℝ, 0 < C ∧
    ∀ t < 1, ∀ x, ‖iteratedFDeriv ℝ 2 (P.U t) x‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 3 :=
  profileCut_bound_two hPV P

/-- The pressure and the time derivative of the field of a profile. -/
theorem profile_bound_pressure (hPV : PineauVicol_9_1) (hAB1 : AlpogeBuckmaster_4_1_and_4_2)
    (P : Profile) : ∃ (C : ℝ) (pr : ℝ → E → ℝ), 0 < C ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × E => pr z.1 z.2) (Iio 1 ×ˢ univ) ∧ ∀ t < 1, ∀ x,
      deriv (fun s => P.U s x) t - lap (P.U t) x + adv (P.U t) (P.U t) x + gradient (pr t) x = 0 ∧
      ‖gradient (pr t) x‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 3 ∧
      ‖deriv (fun s => P.U s x) t‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 3 := by
  obtain ⟨K, h⟩ := profileCut_exists_crit hPV P
  obtain ⟨C, hC, hb⟩ := profileCut_pressure h
  exact ⟨C, profileCut_pr P, hC, h.smooth_p, fun t ht x => ⟨h.eq t ht x, hb t ht x⟩⟩

/-- The cutoff of a profile and of its pressure exists at every radius `R ≥ 1`, with one constant. -/
theorem exists_goodCutoff (hPV : PineauVicol_9_1) (hAB1 : AlpogeBuckmaster_4_1_and_4_2)
    (P : Profile) : ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R → ∃ a ϖ, IsGoodCutoff P C R a ϖ := by
  obtain ⟨K, h⟩ := profileCut_exists_crit hPV P
  obtain ⟨C, hC, hreg⟩ := profileCut_regions h
  obtain ⟨J, hJ, htail⟩ := cutoff_tail
  have hK := h.pos
  have hJ1 : 0 ≤ J * (3 * C + 3 * K) ^ 2 := by positivity
  have hle : C ≤ 3 * C + J * (3 * C + 3 * K) ^ 2 := by linarith
  have hle3 : 3 * C ≤ 3 * C + J * (3 * C + 3 * K) ^ 2 := by linarith
  refine ⟨3 * C + J * (3 * C + 3 * K) ^ 2, by positivity, fun R hR1 => ?_⟩
  have hR : 0 < R := by linarith
  have hr : 0 < R⁻¹ := inv_pos.2 hR
  obtain ⟨a, hsm, hdiv, hsupp, hin, hb, hdef⟩ := hreg R hR
  -- a point `x ≠ 0` at any time before one
  have key : ∀ t < 1, ∀ x : E, x ≠ 0 →
      ‖a t x‖ ≤ C * ‖x‖⁻¹ ∧ ‖grad (a t) x‖ ≤ 3 * C * ‖x‖⁻¹ ^ 2 := fun t ht x hx => by
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 := (hb t ht x ‖x‖⁻¹ (inv_anti₀ hx0 (by linarith [Real.sqrt_nonneg (1 - t)]))
      fun hxR => by linarith [inv_anti₀ hx0 hxR, inv_pos.2 hx0]).1
    have h2 := h1 0 (by norm_num)
    have h3 := h1 1 (by norm_num)
    rw [norm_iteratedFDeriv_zero, zero_add, pow_one] at h2
    rw [norm_iteratedFDeriv_one] at h3
    exact ⟨h2, (cutoff_grad_le _ _).trans (by linarith)⟩
  -- a point at a time in `[0,1)`
  have key' : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : E,
      (∀ m ≤ 2, ‖iteratedFDeriv ℝ m (a t) x‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ (m + 1)) ∧
        ‖deriv (fun s => a s x) t‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 3 ∧
        ‖gradient (profileCut_press R (profileCut_pr P t)) x‖
          ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 3 := fun t ht x => by
    refine hb t ht.2 x _ le_rfl fun hxR => ?_
    have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith [ht.2])
    have hs1 : √(1 - t) ≤ 1 := Real.sqrt_le_one.2 (by linarith [ht.1])
    have h1 : (2 * R)⁻¹ ≤ (√(1 - t) + ‖x‖)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have h2 : R⁻¹ = 2 * (2 * R)⁻¹ := by field_simp
    linarith
  have hUgrad : ∀ t < 1, ∀ x : E, x ≠ 0 → ‖grad (P.U t) x‖ ≤ 3 * K * ‖x‖⁻¹ ^ 2 :=
    fun t ht x hx => by
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 : (√(1 - t) + ‖x‖)⁻¹ ≤ ‖x‖⁻¹ :=
      inv_anti₀ hx0 (by linarith [Real.sqrt_nonneg (1 - t)])
    have h2 : K * (√(1 - t) + ‖x‖)⁻¹ ^ 2 ≤ K * ‖x‖⁻¹ ^ 2 := by gcongr
    exact (cutoff_grad_le _ _).trans (by linarith [h.b1 ht x])
  have hball : closedBall (0 : E) (3 / 4 * R) ⊆ ball 0 R :=
    closedBall_subset_ball (by linarith)
  refine ⟨a, fun t => profileCut_press R (profileCut_pr P t), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hsm, fun t ht => ⟨profileCut_slice hsm ht, ?_, (hsupp t).trans hball, hdiv t ht⟩,
      ⟨3 / 4 * R, by linarith, fun t _ => hsupp t⟩, ?_, ?_, ?_⟩
    · exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hsupp t)
    · exact fun t _ x hx => hin t x (mem_closedBall_zero_iff.1 hx)
    · intro t ht x hx
      obtain ⟨h1, h2⟩ := key t ht x hx
      exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩
    · intro t ht
      refine (htail R hR _ (3 * C + 3 * K) (fun x hx => ?_) fun x hx => ?_).trans
        (ENNReal.ofReal_le_ofReal ?_)
      · have he : a t =ᶠ[𝓝 x] P.U t := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz
          exact hin t z (le_of_lt hz)
        simp only [grad, he.fderiv_eq, sub_self]
      · refine (norm_sub_le _ _).trans ?_
        linarith [(key t ht x hx).2, hUgrad t ht x hx]
      · gcongr
        linarith
  · exact profileCut_press_contDiffOn h.smooth_p R
  · exact ⟨3 / 4 * R, by linarith, fun t _ => profileCut_press_tsupport hR _⟩
  · intro t ht x
    have h1 := (key' t ht x).1 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, zero_add, pow_one] at h1
    exact h1.trans (by gcongr)
  · intro t ht x
    have h1 := (key' t ht x).1 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at h1
    refine (cutoff_grad_le _ _).trans ?_
    calc _ ≤ 3 * (C * (√(1 - t) + ‖x‖)⁻¹ ^ (1 + 1)) := by gcongr
      _ = 3 * C * (√(1 - t) + ‖x‖)⁻¹ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · exact fun t ht x => ((key' t ht x).1 2 le_rfl).trans (by gcongr)
  · exact fun t ht x => (key' t ht x).2.1.trans (by gcongr)
  · exact fun t ht x => (key' t ht x).2.2.trans (by gcongr)
  · exact fun t ht x => (hdef t ht.2 x).trans (by gcongr)

end ClosedNS.Flat
