-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Paper.Main.Linear

/-!
# The norms and the singular points under a change of the viscosity

The norms of `L^q` and `H^s` are homogeneous of degree one, the square integral of the covariant
derivative is homogeneous of degree two, and a change of the time scale moves the singular time
but not the singular points.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

set_option linter.unusedSectionVars false

theorem main_enorm_smul {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {a : ℝ}
    (ha : 0 ≤ a) (v : X) : ‖a • v‖ₑ = ENNReal.ofReal a * ‖v‖ₑ := by
  rw [eNorm_smul, Real.eNorm_eq_ofReal ha]

theorem main_sq_half {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (a ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal a := by
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg a) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq ha]

section Norms

variable [MeasurableSpace M]

theorem main_l2Sq_smul {a : ℝ} (ha : 0 ≤ a) (u : VF M) :
    l2Sq (a • u) = ENNReal.ofReal (a ^ 2) * l2Sq u := by
  rw [l2Sq, l2Sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [Pi.smul_apply, main_enorm_smul ha, mul_pow, ENNReal.ofReal_pow ha]

theorem main_gradSq_smul {a : ℝ} (ha : 0 ≤ a) {u : VF M} (hu : IsSmooth u) :
    gradSq (a • u) = ENNReal.ofReal (a ^ 2) * gradSq u := by
  rw [gradSq, gradSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [nablaSq, nablaSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : nabla (a • u) x (frame x i) = a • nabla u x (frame x i) := main_nabla_smul a (hu x) _
  rw [h, main_enorm_smul ha, mul_pow, ENNReal.ofReal_pow ha]

theorem main_lqNorm_smul {q a : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (u : VF M) :
    lqNorm q (a • u) = ENNReal.ofReal a * lqNorm q u := by
  have h : ∫⁻ x, ‖(a • u) x‖ₑ ^ q ∂(vol M)
      = ENNReal.ofReal a ^ q * ∫⁻ x, ‖u x‖ₑ ^ q ∂(vol M) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun x => ?_
    rw [Pi.smul_apply, main_enorm_smul ha, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lqNorm, h, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one, lqNorm]

theorem main_kSq_le {a : ℝ} (ha : 0 < a) (r : ℝ) (u : VF M) :
    kSq r (a • u) ≤ ENNReal.ofReal (a ^ 2) * kSq r u := by
  have h0 : ENNReal.ofReal (a ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (sq_pos_of_pos ha)).ne'
  rw [← ENNReal.inv_mul_le_iff h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun v => ?_
  rw [ENNReal.inv_mul_le_iff h0 ENNReal.ofReal_ne_top]
  refine (iInf_le _ ⟨a • v.1, main_smooth_smul a v.2⟩).trans (le_of_eq ?_)
  simp only
  rw [← smul_sub, main_l2Sq_smul ha.le, main_l2Sq_smul ha.le, main_gradSq_smul ha.le v.2]
  ring

theorem main_kSq_smul {a : ℝ} (ha : 0 < a) (r : ℝ) (u : VF M) :
    kSq r (a • u) = ENNReal.ofReal (a ^ 2) * kSq r u := by
  refine le_antisymm (main_kSq_le ha r u) ?_
  have h := main_kSq_le (inv_pos.2 ha) r (a • u)
  rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h
  refine (mul_le_mul_right h _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg a), ← mul_pow, mul_inv_cancel₀ ha.ne',
    one_pow, ENNReal.ofReal_one, one_mul]

theorem main_sobolevNorm_smul {a : ℝ} (ha : 0 < a) (s : ℝ) (u : VF M) :
    sobolevNorm s (a • u) = ENNReal.ofReal a * sobolevNorm s u := by
  rw [sobolevNorm, sobolevNorm, ← main_sq_half ha.le,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  split_ifs with hs
  · exact main_l2Sq_smul ha.le u
  · have h : ∀ r : ℝ, ENNReal.ofReal (r ^ (-1 - 2 * s)) * kSq r (a • u)
        = ENNReal.ofReal (a ^ 2) * (ENNReal.ofReal (r ^ (-1 - 2 * s)) * kSq r u) := fun r => by
      rw [main_kSq_smul ha, mul_left_comm]
    simp_rw [h]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]

end Norms

/-! ## Singular points -/

theorem main_singular_scale {a T : ℝ} (ha : 0 < a) {u : ℝ → VF M} {p : M}
    (h : IsSingularAt (a * T) u p) : IsSingularAt T (fun t => a • u (a * t)) p := by
  rintro r hr hrT ⟨B, hB⟩
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  refine h (min r (√a * r)) (lt_min hr (mul_pos hs hr)) ?_ ⟨B / a, fun t ht x hx => ?_⟩
  · rw [Real.sqrt_mul ha.le]
    exact (min_le_right _ _).trans_lt (mul_lt_mul_of_pos_left hrT hs)
  have h1 : min r (√a * r) ^ 2 ≤ a * r ^ 2 := by
    have h2 : min r (√a * r) ^ 2 ≤ (√a * r) ^ 2 :=
      pow_le_pow_left₀ (lt_min hr (mul_pos hs hr)).le (min_le_right _ _) 2
    rwa [mul_pow, Real.sq_sqrt ha.le] at h2
  have ht' : t / a ∈ Ioo (T - r ^ 2) T := by
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ ha]
      have := ht.1
      nlinarith
    · rw [div_lt_iff₀ ha]
      have := ht.2
      linarith
  have h3 := hB (t / a) ht' x (lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  simp only [mul_div_cancel₀ t ha.ne'] at h3
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha.le] at h3
  rw [le_div_iff₀ ha]
  linarith

theorem main_singular_iff {a T : ℝ} (ha : 0 < a) {u : ℝ → VF M} {p : M} :
    IsSingularAt T (fun t => a • u (a * t)) p ↔ IsSingularAt (a * T) u p := by
  refine ⟨fun h => ?_, main_singular_scale ha⟩
  have h1 : a⁻¹ * (a * T) = T := inv_mul_cancel_left₀ ha.ne' T
  have h2 := main_singular_scale (T := a * T) (inv_pos.2 ha) (u := fun t => a • u (a * t))
    (p := p) (by rwa [h1])
  have h3 : (fun t => a⁻¹ • a • u (a * (a⁻¹ * t))) = u := by
    funext t
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, mul_inv_cancel_left₀ ha.ne']
  rwa [h3] at h2

/-! ## The rate -/

theorem main_rate {ν d a : ℝ} (hν : 0 < ν) (hd : 0 < d) (ha : 0 < a) :
    (ν ^ 2 * (a * (ν * d) ^ (-(1 / 2) : ℝ))) ^ (1 / 2 : ℝ)
      = √a * ν ^ (3 / 4 : ℝ) * d ^ (-(1 / 4) : ℝ) := by
  have h1 : ν ^ 2 * (a * (ν * d) ^ (-(1 / 2) : ℝ))
      = a * (ν ^ (3 / 2 : ℝ) * d ^ (-(1 / 2) : ℝ)) := by
    have h2 : ν ^ (3 / 2 : ℝ) = ν ^ 2 * ν ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_two ν, ← Real.rpow_add hν]
      norm_num
    rw [Real.mul_rpow hν.le hd.le, h2]
    ring
  have hν1 := Real.rpow_nonneg hν.le (3 / 2 : ℝ)
  have hd1 := Real.rpow_nonneg hd.le (-(1 / 2) : ℝ)
  rw [h1, Real.mul_rpow ha.le (mul_nonneg hν1 hd1), Real.mul_rpow hν1 hd1, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hν.le, ← Real.rpow_mul hd.le, mul_assoc]
  norm_num

end ClosedNS
