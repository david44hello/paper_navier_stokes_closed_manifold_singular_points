-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defs

/-!
# Distances in a chart whose metric is close to a multiple of the flat one

If the metric in a chart is `ℓ² G` with `G` close to the identity, then the image of a segment is
short, and a short path that starts at the centre stays in the image of a small ball.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

/-- A matrix close to the identity gives a quadratic form close to the square of the norm. -/
theorem chart_form_bounds {B : E →L[ℝ] E} (hB : ‖B - 1‖ ≤ 1 / 4) (v : E) :
    3 / 4 * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ ∧ ⟪B v, v⟫_ℝ ≤ 5 / 4 * ‖v‖ ^ 2 := by
  have h1 : ⟪B v, v⟫_ℝ = ⟪(B - 1) v, v⟫_ℝ + ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_add_left]
    simp
  have h2 : |⟪(B - 1) v, v⟫_ℝ| ≤ 1 / 4 * ‖v‖ ^ 2 := by
    calc _ ≤ ‖(B - 1) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (1 / 4 * ‖v‖) * ‖v‖ := by
        gcongr
        exact (B - 1).le_of_opNorm_le hB v
      _ = _ := by ring
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  constructor <;> linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

omit [IsManifold (𝓡 3) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)] in
/-- The length of a tangent vector in terms of its coordinates. -/
theorem chart_norm_bounds {Φ : E → M} {G : E → E →L[ℝ] E} {ℓ : ℝ} (hℓ : 0 < ℓ) {y : E}
    (hm : ∀ v w : E, ⟪mfderiv (𝓡 3) (𝓡 3) Φ y v, mfderiv (𝓡 3) (𝓡 3) Φ y w⟫_ℝ
      = ℓ ^ 2 * ⟪G y v, w⟫_ℝ) (hs : ‖G y - 1‖ ≤ 1 / 4) (v : E) :
    ‖mfderiv (𝓡 3) (𝓡 3) Φ y v‖ ≤ 2 * ℓ * ‖v‖ ∧
      ‖v‖ ≤ 6 / 5 / ℓ * ‖mfderiv (𝓡 3) (𝓡 3) Φ y v‖ := by
  obtain ⟨h1, h2⟩ := chart_form_bounds hs v
  have h3 : ‖mfderiv (𝓡 3) (𝓡 3) Φ y v‖ ^ 2 = ℓ ^ 2 * ⟪G y v, v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hm]
  constructor
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [h3]
    calc ℓ ^ 2 * ⟪G y v, v⟫_ℝ ≤ ℓ ^ 2 * (5 / 4 * ‖v‖ ^ 2) := by gcongr
      _ ≤ (2 * ℓ * ‖v‖) ^ 2 := by nlinarith [sq_nonneg (ℓ * ‖v‖)]
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, h3]
    have h4 : (6 / 5 / ℓ) ^ 2 * (ℓ ^ 2 * ⟪G y v, v⟫_ℝ) = 36 / 25 * ⟪G y v, v⟫_ℝ := by
      field_simp
      ring
    rw [h4]
    nlinarith [sq_nonneg ‖v‖]

omit [IsManifold (𝓡 3) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)] in
/-- The image of a segment is short. -/
theorem chart_dist_le {Φ : E → M} {G : E → E →L[ℝ] E} {ℓ ρ : ℝ} (hℓ : 0 < ℓ)
    (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ (ball 0 ρ))
    (hm : ∀ y ∈ ball (0 : E) ρ, ∀ v w : E,
      ⟪mfderiv (𝓡 3) (𝓡 3) Φ y v, mfderiv (𝓡 3) (𝓡 3) Φ y w⟫_ℝ = ℓ ^ 2 * ⟪G y v, w⟫_ℝ)
    (hs : ∀ y ∈ ball (0 : E) ρ, ‖G y - 1‖ ≤ 1 / 4) {y : E} (hy : y ∈ ball (0 : E) ρ) :
    riemannianEDist (𝓡 3) (Φ 0) (Φ y) ≤ ENNReal.ofReal (2 * ℓ * ‖y‖) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ ball (0 : E) ρ := fun t ht => by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt hy
  have hη : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => t • y := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t : ℝ => Φ (t • y)) (Icc 0 1) :=
    ((hΦ.comp hη.contMDiffOn hmem).of_le (by simp))
  refine (riemannianEDist_le_pathELength hγ (by simp) (by simp) zero_le_one).trans ?_
  have hb : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => Φ (t • y)) t 1‖ₑ ≤ ENNReal.ofReal (2 * ℓ * ‖y‖) := by
    intro t ht
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => Φ (t • y)) t
        = (mfderiv (𝓡 3) (𝓡 3) Φ (t • y)) ∘L mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => t • y) t :=
      mfderiv_comp t ((hΦ.contMDiffAt (isOpen_ball.mem_nhds (hmem t ht))).mdifferentiableAt
        (by simp)) (hη.mdifferentiable (by simp) t)
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => t • y) t (1 : ℝ) = y := by
      have h3 : HasDerivAt (fun t : ℝ => t • y) ((1 : ℝ) • y) t :=
        (hasDerivAt_id t).smul_const y
      rw [h3.hasFDerivAt.hasMFDerivAt.mfderiv]
      change (1 : ℝ) • (1 : ℝ) • y = y
      rw [one_smul, one_smul]
    have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => Φ (t • y)) t 1
        = mfderiv (𝓡 3) (𝓡 3) Φ (t • y) y := by
      rw [h1]
      exact congrArg _ h2
    rw [h4, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (chart_norm_bounds hℓ (hm _ (hmem t ht)) (hs _ (hmem t ht)) y).1
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (2 * ℓ * ‖y‖) :=
        setLIntegral_mono' measurableSet_Icc hb
    _ = _ := by simp

/-- The derivative of a map to `E`, with values in `E`. -/
def chart_DE (Ψ : M → E) (q : M) : TangentSpace (𝓡 3) q →L[ℝ] E := mfderiv (𝓡 3) (𝓡 3) Ψ q

omit [IsManifold (𝓡 3) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)] in
/-- A short path from the centre stays in the image of a small ball. -/
theorem chart_mem_image [T2Space M] {Φ : E → M} {Ψ : M → E} {W : Set M} {G : E → E →L[ℝ] E}
    {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ (ball 0 ρ))
    (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ W) (hW : IsOpen W) (hΦW : ∀ y ∈ ball (0 : E) ρ, Φ y ∈ W)
    (hleft : ∀ y ∈ ball (0 : E) ρ, Ψ (Φ y) = y)
    (hopen : ∀ s ⊆ ball (0 : E) ρ, IsOpen s → IsOpen (Φ '' s))
    (hinv : ∀ y ∈ ball (0 : E) ρ, (mfderiv (𝓡 3) (𝓡 3) Φ y).IsInvertible)
    (hm : ∀ y ∈ ball (0 : E) ρ, ∀ v w : E,
      ⟪mfderiv (𝓡 3) (𝓡 3) Φ y v, mfderiv (𝓡 3) (𝓡 3) Φ y w⟫_ℝ = ℓ ^ 2 * ⟪G y v, w⟫_ℝ)
    (hs : ∀ y ∈ ball (0 : E) ρ, ‖G y - 1‖ ≤ 1 / 4) {x : M} {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (hx : riemannianEDist (𝓡 3) (Φ 0) x < ENNReal.ofReal (ℓ * r / 2)) : x ∈ Φ '' ball 0 r := by
  have hsub : closedBall (0 : E) (3 / 5 * r) ⊆ ball 0 ρ :=
    closedBall_subset_ball (by linarith)
  have hsub' : closedBall (0 : E) (3 / 5 * r) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  set u : Set M := Φ '' closedBall 0 (3 / 5 * r) with hu
  set v : Set M := Φ '' ball 0 (3 / 5 * r) with hv
  have hvu : v ⊆ u := image_mono ball_subset_closedBall
  have v_open : IsOpen v := hopen _ (ball_subset_closedBall.trans hsub) isOpen_ball
  have u_closed : IsClosed u :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hΦ.continuousOn.mono hsub)).isClosed
  have huW : u ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hΦW y (hsub hy)
  -- the derivative of the inverse is bounded
  have hbound : ∀ q ∈ u, ∀ w : TangentSpace (𝓡 3) q,
      ‖chart_DE Ψ q w‖ₑ ≤ ENNReal.ofReal (6 / 5 / ℓ) * ‖w‖ₑ := by
    rintro _ ⟨y, hy, rfl⟩ w
    have hy' := hsub hy
    obtain ⟨z, rfl⟩ : ∃ z : E, mfderiv (𝓡 3) (𝓡 3) Φ y z = w := (hinv y hy').surjective w
    have h1 : mfderiv (𝓡 3) (𝓡 3) (Ψ ∘ Φ) y
        = (mfderiv (𝓡 3) (𝓡 3) Ψ (Φ y)) ∘L mfderiv (𝓡 3) (𝓡 3) Φ y :=
      mfderiv_comp y ((hΨ.contMDiffAt (hW.mem_nhds (hΦW y hy'))).mdifferentiableAt (by simp))
        ((hΦ.contMDiffAt (isOpen_ball.mem_nhds hy')).mdifferentiableAt (by simp))
    have h2 : mfderiv (𝓡 3) (𝓡 3) (Ψ ∘ Φ) y = mfderiv (𝓡 3) (𝓡 3) (id : E → E) y := by
      refine Filter.EventuallyEq.mfderiv_eq ?_
      filter_upwards [isOpen_ball.mem_nhds hy'] with a ha using hleft a ha
    have h3 : chart_DE Ψ (Φ y) (mfderiv (𝓡 3) (𝓡 3) Φ y z) = z := by
      have h4 := congrArg (fun A => A z) (h1.symm.trans h2)
      rw [mfderiv_id] at h4
      exact h4
    rw [h3, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (chart_norm_bounds hℓ (hm y hy') (hs y hy') z).2
  rcases exists_lt_locally_constant_of_riemannianEDist_lt hx zero_lt_one
    with ⟨γ, hγx, hγy, γ_smooth, hγ, -⟩
  have h0 : (0 : E) ∈ ball (0 : E) (3 / 5 * r) := mem_ball_self (by positivity)
  let A := γ ⁻¹' u
  have zero_mem : 0 ∈ A := by
    change γ 0 ∈ u
    rw [hγx]
    exact hvu ⟨0, h0, rfl⟩
  have A_closed : IsClosed (A ∩ Icc 0 1) :=
    (u_closed.preimage γ_smooth.continuous).inter isClosed_Icc
  suffices h : Icc 0 1 ⊆ A by
    have h1 : γ 1 ∈ u := h ⟨zero_le_one, le_rfl⟩
    rw [hγy] at h1
    exact image_mono hsub' h1
  apply A_closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset zero_mem
  rintro t₁ ⟨ht₁0, ht₁1⟩ t₁_mem
  suffices γ t₁ ∈ v from
    γ_smooth.continuous.continuousWithinAt <| mem_of_superset (v_open.mem_nhds this) hvu
  let γ' : ℝ → E := Ψ ∘ γ
  have hC : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 γ' (Icc 0 t₁) :=
    (hΨ.of_le (by simp)).comp γ_smooth.contMDiffOn fun t' ht' => huW (t₁_mem ht')
  have hΨ0 : γ' 0 = 0 := by
    change Ψ (γ 0) = 0
    rw [hγx]
    exact hleft 0 (hsub (ball_subset_closedBall h0))
  have key : ‖γ' t₁ - γ' 0‖ₑ < ENNReal.ofReal (3 / 5 * r) := by
    rcases ht₁0.eq_or_lt with rfl | h't'
    · simpa using hr
    calc
      ‖γ' t₁ - γ' 0‖ₑ
    _ ≤ ∫⁻ t' in Icc 0 t₁, ‖derivWithin γ' (Icc 0 t₁) t'‖ₑ := by
      apply eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc _ ht₁0
      rwa [← contMDiffOn_iff_contDiffOn]
    _ ≤ ∫⁻ t' in Icc 0 t₁, ENNReal.ofReal (6 / 5 / ℓ)
        * ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc 0 t₁) t' 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc (fun t' ht' ↦ ?_)
      have h1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) γ' (Icc 0 t₁) t' =
          (mfderiv (𝓡 3) (𝓡 3) Ψ (γ t')) ∘L (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc 0 t₁) t') := by
        apply mfderiv_comp_mfderivWithin
        · exact (hΨ.contMDiffAt (hW.mem_nhds (huW (t₁_mem ht')))).mdifferentiableAt (by simp)
        · exact (γ_smooth.mdifferentiable one_ne_zero).mdifferentiableOn _ ht'
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc h't' _ ht'
      have h2 : derivWithin γ' (Icc 0 t₁) t' = chart_DE Ψ (γ t')
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc 0 t₁) t' 1) := by
        have h3 := congrArg (fun A => A (1 : ℝ)) h1
        rw [mfderivWithin_eq_fderivWithin] at h3
        rw [← fderivWithin_derivWithin]
        exact h3
      rw [h2]
      exact hbound _ (t₁_mem ht') _
    _ = ENNReal.ofReal (6 / 5 / ℓ) * pathELength (𝓡 3) γ 0 t₁ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          pathELength_eq_lintegral_mfderivWithin_Icc]
    _ ≤ ENNReal.ofReal (6 / 5 / ℓ) * pathELength (𝓡 3) γ 0 1 := by
      gcongr
    _ < ENNReal.ofReal (6 / 5 / ℓ) * ENNReal.ofReal (ℓ * r / 2) := by
      refine ENNReal.mul_lt_mul_right ?_ ENNReal.ofReal_ne_top hγ
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    _ = ENNReal.ofReal (3 / 5 * r) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      norm_num
  obtain ⟨y, hy, hyt⟩ := t₁_mem (right_mem_Icc.mpr ht₁0)
  refine ⟨y, ?_, hyt⟩
  have h5 : γ' t₁ = y := by
    change Ψ (γ t₁) = y
    rw [← hyt]
    exact hleft y (hsub hy)
  rw [hΨ0, sub_zero, h5, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at key
  exact mem_ball_zero_iff.2 key

end ClosedNS
