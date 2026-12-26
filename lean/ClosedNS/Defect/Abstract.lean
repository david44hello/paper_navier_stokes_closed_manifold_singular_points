-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Model
public import ClosedNS.Flat.Evolution

/-!
# A path with a small residual almost solves the integral equation

For a path in `V` that satisfies the scaled equation with a residual bounded in the norm of `H`,
the difference to the integral equation is bounded by the residual, through the bound
`t^(-1/2)` of the response.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

theorem defect_intervalIntegrable {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} {g : ℝ → ℝ}
    {s : ℝ} (hs : 0 ≤ s) (hf : ContinuousOn f (Ico 0 s)) (hg : IntervalIntegrable g volume 0 s)
    (h : ∀ σ ∈ Ico 0 s, ‖f σ‖ ≤ g σ) : IntervalIntegrable f volume 0 s := by
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le hs] at hg ⊢
  exact hg.mono' (hf.aestronglyMeasurable measurableSet_Ico)
    ((ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall h))

/-- The singular kernel at the upper end point. -/
theorem defect_kernel {p s : ℝ} (hp : p < 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    IntervalIntegrable (fun σ => (s - σ) ^ (-p)) volume 0 s ∧
      ∫ σ in (0 : ℝ)..s, (s - σ) ^ (-p) ≤ (1 - p)⁻¹ := by
  constructor
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s) (r := -p)
      (by linarith)).comp_sub_left s
    simpa using h.symm
  · rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (-p)) s, sub_self, sub_zero,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      show -p + 1 = 1 - p by ring, div_eq_mul_inv]
    have h1 : 0 < 1 - p := by linarith
    have : s ^ (1 - p) ≤ 1 := Real.rpow_le_one hs hs1 h1.le
    have h2 : 0 ≤ (1 - p)⁻¹ := (inv_pos.2 h1).le
    nlinarith

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M]

variable (𝓜 : EnergyModel M) {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V} {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V}

/-- The response to a continuous path of sources is continuous in the earlier time. -/
theorem defect_response_cont (hS : IsHeat 𝓜 S D) {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : s ≤ 1)
    {f : ℝ → 𝓜.V} (hf : ContinuousOn f (Ico 0 s)) :
    ContinuousOn (fun σ => D (ℓ ^ 2 * (s - σ)) (f σ)) (Ico 0 s) := by
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  have hmaps : MapsTo (fun σ => s - σ) (Ico 0 s) (Ioc 0 s) := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hmaps' : MapsTo (fun σ => s - σ) (Ioc 0 s) (Ico 0 s) := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have h := Flat.evolution_apply_continuousOn (a := 1) (C := (ℓ ^ 2)⁻¹)
    (K := fun r => D (ℓ ^ 2 * r)) (fun t ht => ?_) (fun z => ?_) (S := Ioc 0 s)
    (fun t ht => ⟨ht.1, ht.2.trans hs⟩) (z := fun r => f (s - r))
    (hf.comp (by fun_prop) hmaps')
  · refine (h.comp (by fun_prop) hmaps).congr fun σ _ => ?_
    simp only [Function.comp_apply, sub_sub_cancel]
  · refine (hS.D_norm _ (mul_pos hℓ2 ht.1)).trans (le_of_eq ?_)
    rw [mul_inv, Real.rpow_neg_one]
  · exact (hS.D_cont z).comp (by fun_prop) fun t ht => mul_pos hℓ2 ht.1

/-- The source map is determined by its values on smooth fields. -/
theorem defect_source_unique {Q' : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V} (h : IsSource 𝓜 Q)
    (h' : IsSource 𝓜 Q') : Q = Q' := by
  have h1 : ∀ u w : Sol M, Q (𝓜.toV u) (𝓜.toV w) = Q' (𝓜.toV u) (𝓜.toV w) := fun u w =>
    𝓜.dense_toV.eq_of_inner_right ℝ fun φ => by
      rw [real_inner_comm, h u w φ, real_inner_comm, h' u w φ]
  have h2 : ∀ u : Sol M, Q (𝓜.toV u) = Q' (𝓜.toV u) := fun u =>
    DFunLike.coe_injective (𝓜.dense_toV.equalizer (Q _).continuous (Q' _).continuous
      (funext fun w => h1 u w))
  exact DFunLike.coe_injective (𝓜.dense_toV.equalizer Q.continuous Q'.continuous
    (funext fun u => h2 u))

/-- The response to a smooth field, tested in `V`, has the singularity `t^(-1/2)`. -/
theorem defect_smooth_response (hS : IsHeat 𝓜 S D) (ψ : Sol M) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t, 0 < t → ‖D t (𝓜.toV ψ)‖ ≤ C * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨h, hh⟩ := 𝓜.strong ψ
  refine ⟨‖h‖, norm_nonneg _, fun t ht => ?_⟩
  have ht0 : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ht.le _
  set v := D t (𝓜.toV ψ) with hv
  have h1 : ‖v‖ ^ 2 ≤ ‖h‖ * t ^ (-(1 / 2) : ℝ) * ‖v‖ := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪v, v⟫_ℝ = ⟪𝓜.toV ψ, D t v⟫_ℝ := hS.D_symm t ht _ _
      _ = ⟪h, (𝓜.j ∘L D t) v⟫_ℝ := hh _
      _ ≤ ‖h‖ * ‖(𝓜.j ∘L D t) v‖ := real_inner_le_norm _ _
      _ ≤ ‖h‖ * (t ^ (-(1 / 2) : ℝ) * ‖v‖) := by
          gcongr
          exact ((𝓜.j ∘L D t).le_opNorm v).trans (by gcongr; exact hS.jD_norm t ht)
      _ = _ := by ring
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [pow_two] at h1
    exact le_of_mul_le_mul_right h1 h0

theorem defect_kernel_scale {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 ≤ t) :
    (ℓ ^ 2 * t) ^ (-(1 / 2) : ℝ) = ℓ⁻¹ * t ^ (-(1 / 2) : ℝ) := by
  rw [Real.mul_rpow (by positivity) ht, ← Real.rpow_natCast ℓ 2, ← Real.rpow_mul hℓ.le]
  norm_num
  exact Or.inl (Real.rpow_neg_one ℓ)

/-- The response to a source is integrable up to the last time. -/
theorem defect_response_integrable (hS : IsHeat 𝓜 S D) [CompactSpace M] [T2Space M]
    (hQ : IsSource 𝓜 Q) {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs0 : 0 ≤ s) (hs : s ≤ 1) {α : ℝ → 𝓜.V}
    (hα : ContinuousOn α (Icc 0 s)) :
    IntervalIntegrable (fun σ => D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ))) volume 0 s := by
  obtain ⟨Q', C, hQ', hC, hb⟩ := exists_source 𝓜 hS
  obtain rfl := defect_source_unique 𝓜 hQ hQ'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hs0⟩)
  have hQc : ContinuousOn (fun σ => Q (α σ) (α σ)) (Ico 0 s) :=
    ((Q.continuous.comp_continuousOn hα).clm_apply hα).mono Ico_subset_Icc_self
  refine defect_intervalIntegrable hs0 (defect_response_cont 𝓜 hS hℓ hs hQc)
    (((defect_kernel (p := 3 / 4) (by norm_num) hs0 hs).1).const_mul
      (C * (ℓ ^ 2) ^ (-(3 / 4) : ℝ) * B * B)) fun σ hσ => ?_
  have h1 : 0 < s - σ := by linarith [hσ.2]
  refine (hb _ (by positivity) _ _).trans ?_
  rw [Real.mul_rpow (by positivity) h1.le]
  have h2 := hB σ (Ico_subset_Icc_self hσ)
  have h3 : 0 ≤ (ℓ ^ 2) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (by positivity) _
  have h4 : 0 ≤ (s - σ) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg h1.le _
  calc _ ≤ C * ((ℓ ^ 2) ^ (-(3 / 4) : ℝ) * (s - σ) ^ (-(3 / 4) : ℝ)) * B * B := by gcongr
    _ = _ := by ring

/-- The estimate of the difference to the integral equation by the residual. -/
theorem defect_duhamel [CompactSpace M] [T2Space M] (hS : IsHeat 𝓜 S D) (hQ : IsSource 𝓜 Q)
    {ℓ B₁ B₂ : ℝ} (hℓ : 0 < ℓ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) {α β : ℝ → 𝓜.V}
    (hα : ContinuousOn α (Ico 0 1)) (hβ : ContinuousOn β (Ico 0 1))
    (hder : ∀ s ∈ Ico (0 : ℝ) 1, ∀ φ : Sol M, ⟪𝓜.j (α s), 𝓜.toH φ⟫_ℝ - ⟪𝓜.j (α 0), 𝓜.toH φ⟫_ℝ
      = ∫ σ in (0 : ℝ)..s, ⟪𝓜.j (β σ), 𝓜.toH φ⟫_ℝ)
    (hres : ∀ σ ∈ Ico (0 : ℝ) 1, ∀ φ : Sol M, |(ℓ ^ 2)⁻¹ * ⟪𝓜.j (β σ), 𝓜.toH φ⟫_ℝ
      + ⟪α σ, 𝓜.toV φ⟫_ℝ - ℓ ^ (-(1 / 2) : ℝ) * ⟪Q (α σ) (α σ), 𝓜.toV φ⟫_ℝ|
        ≤ ℓ⁻¹ * (B₁ + B₂ * (1 - σ) ^ (-(1 / 4) : ℝ)) * ‖𝓜.toH φ‖) :
    ∀ s ∈ Ico (0 : ℝ) 1, ‖α s - S (ℓ ^ 2 * s) (α 0)
      - ∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ))‖
        ≤ 4 * (B₁ + B₂) := by
  intro s hs
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  have hc : (ℓ ^ 2)⁻¹ * ℓ ^ 2 = 1 := inv_mul_cancel₀ hℓ2.ne'
  have hsub : Icc 0 s ⊆ Ico (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans_lt hs.2⟩
  -- the functional on the right side of the equation in the time `ℓ² s`
  set R : ℝ → 𝓜.V →L[ℝ] ℝ := fun σ => (ℓ ^ 2)⁻¹ • (innerSL ℝ (𝓜.j (β σ))) ∘L 𝓜.j
    + innerSL ℝ (α σ) with hR
  have hRa : ∀ σ v, R σ v = (ℓ ^ 2)⁻¹ * ⟪𝓜.j (β σ), 𝓜.j v⟫_ℝ + ⟪α σ, v⟫_ℝ := fun σ v => by
    simp [hR]
  have hRc : ContinuousOn R (Ico 0 1) := by
    have c1 : ContinuousOn (fun σ => (innerSL ℝ (𝓜.j (β σ))) ∘L 𝓜.j) (Ico 0 1) :=
      (((innerSL ℝ).continuous.comp 𝓜.j.continuous).comp_continuousOn hβ).clm_comp
        continuousOn_const
    exact ((continuous_const_smul (ℓ ^ 2)⁻¹).comp_continuousOn c1).add
      ((innerSL ℝ).continuous.comp_continuousOn hα)
  have hmaps : MapsTo (fun t => (ℓ ^ 2)⁻¹ * t) (Icc 0 (ℓ ^ 2 * s)) (Icc 0 s) := fun t ht =>
    ⟨mul_nonneg (inv_nonneg.2 hℓ2.le) ht.1, by
      rw [inv_mul_le_iff₀ hℓ2]; exact ht.2⟩
  have hcm : ContinuousOn (fun t : ℝ => (ℓ ^ 2)⁻¹ * t) (Icc 0 (ℓ ^ 2 * s)) := by fun_prop
  have hweak := (hS.weak_iff (ℓ ^ 2 * s) (fun t => α ((ℓ ^ 2)⁻¹ * t))
    (fun t => R ((ℓ ^ 2)⁻¹ * t)) (mul_nonneg hℓ2.le hs.1)
    ((hα.mono hsub).comp hcm hmaps) ((hRc.mono hsub).comp hcm hmaps)).1 (fun φ t ht => by
      have h1 := hder _ (hsub (hmaps ht)) φ
      simp only [mul_zero, hRa, add_sub_cancel_right, 𝓜.j_toV]
      rw [h1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun σ => ⟪𝓜.j (β σ), 𝓜.toH φ⟫_ℝ)
          (inv_ne_zero hℓ2.ne'), mul_zero, smul_eq_mul, inv_inv, ← mul_assoc, hc, one_mul])
  -- the residual as a bounded functional of the element of `H`
  have hdef : ∀ σ ∈ Ico (0 : ℝ) 1, ∀ v : 𝓜.V,
      |R σ v - ℓ ^ (-(1 / 2) : ℝ) * ⟪Q (α σ) (α σ), v⟫_ℝ|
        ≤ ℓ⁻¹ * (B₁ + B₂ * (1 - σ) ^ (-(1 / 4) : ℝ)) * ‖𝓜.j v‖ := by
    intro σ hσ v
    refine 𝓜.dense_toV.induction_on v ?_ fun φ => ?_
    · refine isClosed_le ?_ ?_
      · exact ((R σ).continuous.sub (continuous_const.mul
          (continuous_const.inner continuous_id))).abs
      · exact continuous_const.mul 𝓜.j.continuous.norm
    · rw [hRa, 𝓜.j_toV]
      exact hres σ hσ φ
  set X : 𝓜.V := α s - S (ℓ ^ 2 * s) (α 0)
    - ∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ)) with hX
  have hαs : ContinuousOn α (Icc 0 s) := hα.mono hsub
  have hDi := defect_response_integrable 𝓜 hS hQ hℓ hs.1 hs.2.le hαs
  have htest : ∀ ψ : Sol M, |⟪X, 𝓜.toV ψ⟫_ℝ| ≤ 4 * (B₁ + B₂) * ‖𝓜.toV ψ‖ := by
    intro ψ
    have h1 := hweak ψ (ℓ ^ 2 * s) ⟨mul_nonneg hℓ2.le hs.1, le_rfl⟩
    simp only [mul_zero, ← mul_assoc, hc, one_mul] at h1
    have h2 : ∫ τ in (0 : ℝ)..ℓ ^ 2 * s, R ((ℓ ^ 2)⁻¹ * τ) (D (ℓ ^ 2 * s - τ) (𝓜.toV ψ))
        = ∫ σ in (0 : ℝ)..s, ℓ ^ 2 * R σ (D (ℓ ^ 2 * (s - σ)) (𝓜.toV ψ)) := by
      have h3 := intervalIntegral.integral_comp_mul_left (a := 0) (b := s) (fun τ =>
        R ((ℓ ^ 2)⁻¹ * τ) (D (ℓ ^ 2 * s - τ) (𝓜.toV ψ))) hℓ2.ne'
      rw [mul_zero, smul_eq_mul] at h3
      rw [intervalIntegral.integral_const_mul]
      have h4 : ∀ σ, R ((ℓ ^ 2)⁻¹ * (ℓ ^ 2 * σ)) (D (ℓ ^ 2 * s - ℓ ^ 2 * σ) (𝓜.toV ψ))
          = R σ (D (ℓ ^ 2 * (s - σ)) (𝓜.toV ψ)) := fun σ => by
        rw [← mul_assoc, hc, one_mul, mul_sub]
      simp only [h4] at h3
      rw [h3, ← mul_assoc, mul_inv_cancel₀ hℓ2.ne', one_mul]
    obtain ⟨Cψ, hCψ, hDψ⟩ := defect_smooth_response 𝓜 hS ψ
    -- both parts of the residual are integrable
    have hi1 : IntervalIntegrable
        (fun σ => ℓ ^ 2 * R σ (D (ℓ ^ 2 * (s - σ)) (𝓜.toV ψ))) volume 0 s := by
      refine IntervalIntegrable.const_mul ?_ _
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hRc.mono hsub)
      refine defect_intervalIntegrable hs.1 ?_
        (((defect_kernel (p := 1 / 2) (by norm_num) hs.1 hs.2.le).1).const_mul
          (B * (Cψ * ℓ⁻¹))) fun σ hσ => ?_
      · exact (hRc.mono (Ico_subset_Icc_self.trans hsub)).clm_apply
          (defect_response_cont 𝓜 hS hℓ hs.2.le continuousOn_const)
      · have h5 : 0 < s - σ := by linarith [hσ.2]
        have h6 := hDψ (ℓ ^ 2 * (s - σ)) (by positivity)
        rw [defect_kernel_scale hℓ h5.le] at h6
        have h7 := hB σ (Ico_subset_Icc_self hσ)
        refine ((R σ).le_opNorm _).trans ?_
        calc _ ≤ B * (Cψ * (ℓ⁻¹ * (s - σ) ^ (-(1 / 2) : ℝ))) :=
              mul_le_mul h7 h6 (norm_nonneg _) ((norm_nonneg _).trans h7)
          _ = _ := by ring
    have hi2 : IntervalIntegrable (fun σ => ⟪ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ))
        (Q (α σ) (α σ)), 𝓜.toV ψ⟫_ℝ) volume 0 s := by
      have h5 := (hDi.smul (ℓ ^ (3 / 2 : ℝ)))
      exact ⟨h5.1.inner_const _, h5.2.inner_const _⟩
    have h3 : ⟪∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ)),
        𝓜.toV ψ⟫_ℝ = ∫ σ in (0 : ℝ)..s, ⟪ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ))
          (Q (α σ) (α σ)), 𝓜.toV ψ⟫_ℝ := by
      have h6 : IntervalIntegrable (fun σ => ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ))
          (Q (α σ) (α σ))) volume 0 s := hDi.smul (ℓ ^ (3 / 2 : ℝ))
      have h5 := (innerSL ℝ (𝓜.toV ψ)).intervalIntegral_comp_comm h6
      simp only [innerSL_apply_apply] at h5
      refine (real_inner_comm _ _).trans (h5.symm.trans ?_)
      exact intervalIntegral.integral_congr fun σ _ => real_inner_comm _ _
    have h4 : ⟪X, 𝓜.toV ψ⟫_ℝ = ∫ σ in (0 : ℝ)..s, (ℓ ^ 2 * R σ (D (ℓ ^ 2 * (s - σ)) (𝓜.toV ψ))
        - ⟪ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ)), 𝓜.toV ψ⟫_ℝ) := by
      rw [hX, inner_sub_left, inner_sub_left, h1, h2, h3, intervalIntegral.integral_sub hi1 hi2]
      ring
    rw [h4, ← Real.norm_eq_abs]
    have k1 := defect_kernel (p := 1 / 2) (by norm_num) hs.1 hs.2.le
    have k2 := defect_kernel (p := 3 / 4) (by norm_num) hs.1 hs.2.le
    have hbi : IntervalIntegrable (fun σ => ‖𝓜.toV ψ‖ * (B₁ * (s - σ) ^ (-(1 / 2) : ℝ)
        + B₂ * (s - σ) ^ (-(3 / 4) : ℝ))) volume 0 s :=
      ((k1.1.const_mul B₁).add (k2.1.const_mul B₂)).const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ hbi).trans ?_
    · have hne : ∀ᵐ σ : ℝ, σ ≠ s := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with σ hσs hσ
      have h5 : 0 < s - σ := sub_pos.2 (lt_of_le_of_ne hσ.2 hσs)
      have hσ1 : σ ∈ Ico (0 : ℝ) 1 := hsub ⟨hσ.1.le, hσ.2⟩
      have h6 : 0 < ℓ ^ 2 * (s - σ) := by positivity
      set v := D (ℓ ^ 2 * (s - σ)) (𝓜.toV ψ) with hv
      have h7 : ⟪ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ)), 𝓜.toV ψ⟫_ℝ
          = ℓ ^ 2 * (ℓ ^ (-(1 / 2) : ℝ) * ⟪Q (α σ) (α σ), v⟫_ℝ) := by
        have he : ℓ ^ 2 * ℓ ^ (-(1 / 2) : ℝ) = ℓ ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_add hℓ]; norm_num
        rw [real_inner_smul_left, hS.D_symm _ h6, ← mul_assoc, he]
      rw [h7, ← mul_sub, norm_mul, Real.norm_of_nonneg hℓ2.le]
      have h8 : ‖𝓜.j v‖ ≤ ℓ⁻¹ * (s - σ) ^ (-(1 / 2) : ℝ) * ‖𝓜.toV ψ‖ := by
        rw [← defect_kernel_scale hℓ h5.le]
        exact ((𝓜.j ∘L D (ℓ ^ 2 * (s - σ))).le_opNorm _).trans
          (by gcongr; exact hS.jD_norm _ h6)
      have h9 : (1 - σ) ^ (-(1 / 4) : ℝ) ≤ (s - σ) ^ (-(1 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos h5 (by linarith [hs.2]) (by norm_num)
      have h10 : 0 ≤ (s - σ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg h5.le _
      have h11 : 0 ≤ (1 - σ) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (by linarith [hσ1.2]) _
      have h12 : (s - σ) ^ (-(3 / 4) : ℝ)
          = (s - σ) ^ (-(1 / 4) : ℝ) * (s - σ) ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_add h5]; norm_num
      calc _ ≤ ℓ ^ 2 * (ℓ⁻¹ * (B₁ + B₂ * (1 - σ) ^ (-(1 / 4) : ℝ)) * ‖𝓜.j v‖) := by
            gcongr
            exact hdef σ hσ1 v
        _ ≤ ℓ ^ 2 * (ℓ⁻¹ * (B₁ + B₂ * (s - σ) ^ (-(1 / 4) : ℝ))
            * (ℓ⁻¹ * (s - σ) ^ (-(1 / 2) : ℝ) * ‖𝓜.toV ψ‖)) := by gcongr
        _ = _ := by rw [h12]; field_simp
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (k1.1.const_mul B₁) (k2.1.const_mul B₂), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have e1 := mul_le_mul_of_nonneg_left k1.2 hB₁
      have e2 := mul_le_mul_of_nonneg_left k2.2 hB₂
      norm_num at e1 e2 ⊢
      linarith
  -- the smooth fields are dense
  have hall : ∀ v : 𝓜.V, |⟪X, v⟫_ℝ| ≤ 4 * (B₁ + B₂) * ‖v‖ := fun v =>
    𝓜.dense_toV.induction_on v (isClosed_le (continuous_const.inner continuous_id).abs
      (continuous_const.mul continuous_norm)) htest
  have hfin := hall X
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity), pow_two] at hfin
  rcases (norm_nonneg X).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right hfin h0

end ClosedNS
