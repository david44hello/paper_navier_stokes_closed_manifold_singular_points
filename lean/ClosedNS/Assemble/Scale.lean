-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Regular
public import ClosedNS.Rates
public import ClosedNS.Interior

/-!
# Change of scale and the singular set

The norms of a multiple of a field, the integral equation and the rates in the two time variables,
and the set of singular points.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

/-- The factors of the two time variables for a rate with exponent `e`. -/
theorem assemble_rpow {T t : ℝ} (hT : 0 < T) (ht : t < T) (k e : ℝ) :
    T ^ k * (1 - t / T) ^ e = T ^ (k - e) * (T - t) ^ e := by
  have h1 : 1 - t / T = (T - t) / T := by rw [sub_div, div_self hT.ne']
  rw [h1, Real.div_rpow (sub_nonneg.2 ht.le) hT.le, Real.rpow_sub hT]
  ring

theorem assemble_scale_pow {T : ℝ} (hT : 0 < T) (n : ℕ) :
    (√T ^ (-(1 / 2) : ℝ)) ^ n = T ^ (-(n / 4) : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]
  congr 1
  ring

theorem assemble_enorm_smul_pow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 ≤ r) (v : F) (n : ℕ) :
    ‖r • v‖ₑ ^ n = ENNReal.ofReal (r ^ n) * ‖v‖ₑ ^ n := by
  rw [eNorm_smul, mul_pow, Real.eNorm_of_nonneg hr, ENNReal.ofReal_pow hr]

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M]

theorem assemble_nablaSq_smul {r : ℝ} (hr : 0 ≤ r) {u : VF M} (hu : IsSmooth u) (x : M) :
    nablaSq (r • u) x = ENNReal.ofReal (r ^ 2) * nablaSq u x := by
  simp only [nablaSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [model_nabla_smul r hu]
  exact assemble_enorm_smul_pow hr _ 2

variable [CompactSpace M] [T2Space M]

theorem assemble_ofField_smul (𝓜 : EnergyModel M) (r : ℝ) {u : VF M} (hu : u ∈ Sol M) :
    𝓜.ofField (r • u) = r • 𝓜.ofField u := by
  rw [rates_ofField 𝓜 (Submodule.smul_mem _ r hu), rates_ofField 𝓜 hu, ← map_smul]
  rfl

theorem assemble_ofField_add (𝓜 : EnergyModel M) {u v : VF M} (hu : u ∈ Sol M)
    (hv : v ∈ Sol M) : 𝓜.ofField (u + v) = 𝓜.ofField u + 𝓜.ofField v := by
  rw [rates_ofField 𝓜 (Submodule.add_mem _ hu hv), rates_ofField 𝓜 hu, rates_ofField 𝓜 hv,
    ← map_add]
  rfl

/-- The integral equation in the scaled time gives the integral equation in the time `t`. -/
theorem assemble_mild {𝓜 : EnergyModel M} {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V}
    {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V} {Z : 𝓜.V →L[ℝ] 𝓜.V} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {v : ℝ → 𝓜.V} (hvc : ContinuousOn v (Ico 0 1))
    (hv : ∀ s ∈ Ico (0 : ℝ) 1, v s = S (ℓ ^ 2 * s) (v 0)
      + ∫ σ in (0 : ℝ)..s, (ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (v σ) (v σ))
        + ℓ ^ 2 • D (ℓ ^ 2 * (s - σ)) (Z (v σ)))) :
    IsMild S D Q Z (ℓ ^ 2) (fun t => ℓ ^ (-(1 / 2) : ℝ) • v (t / ℓ ^ 2)) := by
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  have hmap : ∀ t ∈ Ico 0 (ℓ ^ 2), t / ℓ ^ 2 ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg ht.1 hℓ2.le, (div_lt_one hℓ2).2 ht.2⟩
  refine ⟨(hvc.comp (continuousOn_id.div_const _) hmap).const_smul _, fun t ht => ?_⟩
  have hs : ℓ ^ 2 * (t / ℓ ^ 2) = t := mul_div_cancel₀ t hℓ2.ne'
  set F : ℝ → 𝓜.V := fun r =>
    D (t - r) (Q (ℓ ^ (-(1 / 2) : ℝ) • v (r / ℓ ^ 2)) (ℓ ^ (-(1 / 2) : ℝ) • v (r / ℓ ^ 2))
      + Z (ℓ ^ (-(1 / 2) : ℝ) • v (r / ℓ ^ 2))) with hF
  have h1 : ℓ ^ (-(1 / 2) : ℝ) * ℓ ^ (3 / 2 : ℝ) = ℓ := by
    rw [← Real.rpow_add hℓ]
    norm_num
  have h2 : ℓ ^ (-(1 / 2) : ℝ) * ℓ ^ (-(1 / 2) : ℝ) = ℓ⁻¹ := by
    rw [← Real.rpow_add hℓ, ← Real.rpow_neg_one]
    norm_num
  have h3 : ℓ ^ 2 * ℓ⁻¹ = ℓ := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hℓ.ne', mul_one]
  have hpt : ∀ σ : ℝ, ℓ ^ (-(1 / 2) : ℝ) •
      (ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (t / ℓ ^ 2 - σ)) (Q (v σ) (v σ))
        + ℓ ^ 2 • D (ℓ ^ 2 * (t / ℓ ^ 2 - σ)) (Z (v σ))) = ℓ ^ 2 • F (ℓ ^ 2 * σ) := fun σ => by
    simp only [hF]
    rw [mul_sub, hs, mul_div_cancel_left₀ σ hℓ2.ne']
    rw [ContinuousLinearMap.map_smul₂]
    simp only [map_smul, map_add, smul_add, smul_smul]
    rw [h1, h2, h3, mul_comm (ℓ ^ 2) (ℓ ^ (-(1 / 2) : ℝ))]
  change ℓ ^ (-(1 / 2) : ℝ) • v (t / ℓ ^ 2) = S t (ℓ ^ (-(1 / 2) : ℝ) • v (0 / ℓ ^ 2))
    + ∫ s in (0 : ℝ)..t, F s
  rw [hv _ (hmap t ht), hs, smul_add, ← intervalIntegral.integral_smul, zero_div, map_smul]
  congr 1
  simp_rw [hpt]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_mul_left F hℓ2.ne', mul_zero,
    hs, smul_smul, mul_inv_cancel₀ hℓ2.ne', one_smul]

/-- The rates of the gradient and of the norm in the time `t`. -/
theorem assemble_grad_rates {T c₁ C₁ : ℝ} (hT : 0 < T) {u w : ℝ → VF M}
    (hw : ∀ s ∈ Ico (0 : ℝ) 1, IsSmooth (w s))
    (huw : ∀ t ∈ Ico 0 T, u t = √T ^ (-(1 / 2) : ℝ) • w (t / T))
    (h : ∀ s ∈ Ico (0 : ℝ) 1, ENNReal.ofReal (c₁ * (1 - s) ^ (-(1 / 2) : ℝ)) ≤ gradSq (w s) ∧
      gradSq (w s) + l2Sq (w s) ≤ ENNReal.ofReal (C₁ * (1 - s) ^ (-(1 / 2) : ℝ))) :
    ∀ t ∈ Ico 0 T, ENNReal.ofReal (c₁ * (T - t) ^ (-(1 / 2) : ℝ)) ≤ gradSq (u t) ∧
      gradSq (u t) + l2Sq (u t) ≤ ENNReal.ofReal (C₁ * (T - t) ^ (-(1 / 2) : ℝ)) := by
  intro t ht
  have hr : 0 ≤ √T ^ (-(1 / 2) : ℝ) := by positivity
  have hs : t / T ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).2 ht.2⟩
  have hk : 0 ≤ T ^ (-(1 / 2) : ℝ) := by positivity
  have hsq : (√T ^ (-(1 / 2) : ℝ)) ^ 2 = T ^ (-(1 / 2) : ℝ) := by
    rw [assemble_scale_pow hT]
    norm_num
  have hrate : ∀ C : ℝ, ENNReal.ofReal (C * (T - t) ^ (-(1 / 2) : ℝ))
      = ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (C * (1 - t / T) ^ (-(1 / 2) : ℝ)) :=
    fun C => by
      rw [← ENNReal.ofReal_mul hk, mul_left_comm, assemble_rpow hT ht.2, sub_self, Real.rpow_zero,
        one_mul]
  have h1 : gradSq (u t) = ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) * gradSq (w (t / T)) := by
    rw [huw t ht, ← hsq, gradSq, gradSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => assemble_nablaSq_smul hr (hw _ hs) x
  have h2 : l2Sq (u t) = ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) * l2Sq (w (t / T)) := by
    rw [huw t ht, ← hsq, l2Sq, l2Sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => assemble_enorm_smul_pow hr _ 2
  rw [hrate, hrate, h1, h2, ← mul_add]
  exact ⟨by gcongr; exact (h _ hs).1, by gcongr; exact (h _ hs).2⟩

/-- A velocity that is unbounded near `x` at times close to `T` has a singular point at `x`. -/
theorem assemble_singular {T : ℝ} {u : ℝ → VF M} {x : M}
    (h : ∀ O ∈ 𝓝 x, ∀ B t₀ : ℝ, t₀ < T → ∃ t ∈ Ioo t₀ T, ∃ y ∈ O, B < ‖u t y‖) :
    IsSingularAt T u x := by
  rintro r hr - ⟨B, hB⟩
  have := regular_riem (M := M)
  have hball : geoBall x r ∈ 𝓝 x :=
    eventually_riemannianEDist_lt (𝓡 3) x (ENNReal.ofReal_pos.2 hr)
  obtain ⟨t, ht, y, hy, hBy⟩ := h _ hball B (T - r ^ 2) (by nlinarith)
  exact (hB t ht y hy).not_gt hBy

/-- A velocity that stays bounded near `x` is regular at `x`. -/
theorem assemble_regular {T : ℝ} (hT : 0 < T) {u : ℝ → VF M} {x : M} {W : Set M} (hW : W ∈ 𝓝 x)
    {B : ℝ} (hB : ∀ t ∈ Ico 0 T, ∀ y ∈ W, ‖u t y‖ ≤ B) : ¬ IsSingularAt T u x := by
  intro hsing
  have := regular_riem (M := M)
  obtain ⟨c, hc, hsub⟩ := setOfPred_riemannianEDist_lt_subset_nhds (𝓡 3) hW
  have hT' : 0 < √T := Real.sqrt_pos.2 hT
  have hr : 0 < min (c : ℝ) (√T / 2) := lt_min (NNReal.coe_pos.2 hc) (half_pos hT')
  have hrT : min (c : ℝ) (√T / 2) < √T := (min_le_right _ _).trans_lt (half_lt_self hT')
  refine hsing _ hr hrT ⟨B, fun t ht y hy => hB t ⟨?_, ht.2⟩ y (hsub ?_)⟩
  · have h1 := pow_lt_pow_left₀ hrT hr.le two_ne_zero
    rw [Real.sq_sqrt hT.le] at h1
    linarith [ht.1]
  · refine lt_of_lt_of_le (b := ENNReal.ofReal (min (c : ℝ) (√T / 2))) hy ?_
    refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (le_of_eq ?_)
    exact ENNReal.ofReal_coe_nnreal

/-- The singular points are the centers. -/
theorem assemble_singular_set
    {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hc : SmoothEndo c)
    {N : ℕ} {p : Fin N → M} {T κ C₁ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hκ1 : κ < 1 / 4)
    {u w : ℝ → VF M} {q : ℝ → M → ℝ} (hcl : IsClassical c T u q)
    (hw : ∀ s ∈ Ico (0 : ℝ) 1, IsSmooth (w s))
    (huw : ∀ t ∈ Ico 0 T, u t = √T ^ (-(1 / 2) : ℝ) • w (t / T))
    (hglob : ∀ t ∈ Ico 0 T,
      gradSq (u t) + l2Sq (u t) ≤ ENNReal.ofReal (C₁ * (T - t) ^ (-(1 / 2) : ℝ)))
    (hcen : ∀ j, ∀ O ∈ 𝓝 (p j), ∀ B s₀ : ℝ, s₀ < 1 →
      ∃ s ∈ Ioo s₀ 1, 0 ≤ s ∧ ∃ x ∈ O, B < ‖w s x‖)
    (haway : ∀ x, x ∉ range p → ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∃ B : ℝ, ∀ s ∈ Ico (0 : ℝ) 1,
      ∫⁻ y in O, (nablaSq (w s) y + ‖w s y‖ₑ ^ 2) ∂(vol M)
          ≤ ENNReal.ofReal (B * (1 - s) ^ (-(1 / 2) + 2 * κ)) ∧
        ∫⁻ y in O, ‖w s y‖ₑ ^ 6 ∂(vol M)
          ≤ ENNReal.ofReal (B * (1 - s) ^ (-(3 / 2) + 6 * κ))) :
    {x | IsSingularAt T u x} = range p := by
  have hr : 0 < √T ^ (-(1 / 2) : ℝ) := by positivity
  have hs : ∀ t ∈ Ico 0 T, t / T ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).2 ht.2⟩
  refine Subset.antisymm (fun x hx => ?_) ?_
  · by_contra hxp
    obtain ⟨O, hO, hxO, B, hB⟩ := haway x hxp
    -- a bound in the time `t` with exponent `e` and a constant that depends on `T`
    have key : ∀ (n : ℕ) (e : ℝ) (t : ℝ), t ∈ Ico 0 T → ∀ I I' : ℝ≥0∞,
        I = ENNReal.ofReal ((√T ^ (-(1 / 2) : ℝ)) ^ n) * I' →
        I' ≤ ENNReal.ofReal (B * (1 - t / T) ^ e) →
        I ≤ ENNReal.ofReal (B * T ^ (-(n / 4) - e : ℝ) * (T - t) ^ e) := by
      intro n e t ht I I' h1 h2
      rw [h1]
      refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), assemble_scale_pow hT, mul_left_comm,
        assemble_rpow hT ht.2, mul_assoc]
    obtain ⟨B', h0, h1, h2⟩ : ∃ B' : ℝ, C₁ ≤ B' ∧
        B * T ^ (-((2 : ℕ) / 4) - (-(1 / 2) + 2 * κ) : ℝ) ≤ B' ∧
        B * T ^ (-((6 : ℕ) / 4) - (-(3 / 2) + 6 * κ) : ℝ) ≤ B' :=
      ⟨max C₁ (max _ _), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    have hmono : ∀ {C : ℝ} (e t : ℝ), t ∈ Ico 0 T → C ≤ B' →
        ENNReal.ofReal (C * (T - t) ^ e) ≤ ENNReal.ofReal (B' * (T - t) ^ e) :=
      fun e t ht hC => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _))
    have hloc : ∀ t ∈ Ico 0 T, ∫⁻ y in O, (nablaSq (u t) y + ‖u t y‖ₑ ^ 2) ∂(vol M)
        ≤ ENNReal.ofReal (B' * (T - t) ^ (-(1 / 2) + 2 * κ)) := fun t ht => by
      refine (key 2 _ t ht _ _ ?_ (hB _ (hs t ht)).1).trans (hmono _ t ht h1)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      rw [huw t ht, assemble_nablaSq_smul hr.le (hw _ (hs t ht)), mul_add]
      exact congrArg _ (assemble_enorm_smul_pow hr.le _ 2)
    have hloc6 : ∀ t ∈ Ico 0 T, ∫⁻ y in O, ‖u t y‖ₑ ^ 6 ∂(vol M)
        ≤ ENNReal.ofReal (B' * (T - t) ^ (-(3 / 2) + 6 * κ)) := fun t ht => by
      refine (key 6 _ t ht _ _ ?_ (hB _ (hs t ht)).2).trans (hmono _ t ht h2)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      rw [huw t ht]
      exact assemble_enorm_smul_pow hr.le _ 6
    obtain ⟨W, hW, b, hb⟩ := interior_bounded hc hT hκ hκ1 hcl
      (fun t ht => (hglob t ht).trans (hmono _ t ht h0)) hO hloc hloc6 hxO
    exact assemble_regular hT hW hb hx
  · rintro _ ⟨j, rfl⟩
    refine assemble_singular fun O hO B t₀ ht₀ => ?_
    obtain ⟨s, hs1, hs0, y, hy, hBy⟩ :=
      hcen j O hO (B / √T ^ (-(1 / 2) : ℝ)) (t₀ / T) ((div_lt_one hT).2 ht₀)
    have h1 : t₀ < T * s := by
      rw [mul_comm]
      exact (div_lt_iff₀ hT).1 hs1.1
    have h2 : T * s < T := mul_lt_of_lt_one_right hT hs1.2
    refine ⟨T * s, ⟨h1, h2⟩, y, hy, ?_⟩
    rw [huw _ ⟨by positivity, h2⟩, mul_div_cancel_left₀ s hT.ne', Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg hr.le, mul_comm]
    exact (div_lt_iff₀ hr).1 hBy

end ClosedNS
