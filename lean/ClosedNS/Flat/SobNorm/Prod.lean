-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.Flow.Velocity

/-!
# Products of two functions with one derivative each

The product of a function in `L³` and one in `L⁶` is square integrable, and both norms are bounded
by the norm of order one. Higher derivatives of derivatives.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivatives of the derivative of order `k`. -/
theorem sobNorm_iterated (j : ℕ) : ∀ (k : ℕ) (f : E → F) (x : E),
    ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) x‖ = ‖iteratedFDeriv ℝ (k + j) f x‖ := by
  induction j with
  | zero =>
    intro k f x
    rw [norm_iteratedFDeriv_zero, add_zero]
  | succ j ih =>
    intro k f x
    rw [← norm_iteratedFDeriv_fderiv, fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih, Nat.add_right_comm, add_assoc]

theorem sobNorm_iterated_zero (n : ℕ) : iteratedFDeriv ℝ n (fun _ : E => (0 : F)) = 0 := by
  funext x
  by_contra h
  have h1 := support_iteratedFDeriv_subset (𝕜 := ℝ) (f := fun _ : E => (0 : F)) n h
  simp [tsupport] at h1

theorem sobNorm_smooth_iterated {f : E → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedFDeriv ℝ k f) :=
  hf.iteratedFDeriv_right (m := ∞) (by exact_mod_cast le_rfl)

theorem sobNorm_meas_iterated {f : E → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    AEStronglyMeasurable (iteratedFDeriv ℝ k f) (volume : Measure E) :=
  (sobNorm_smooth_iterated hf k).continuous.aestronglyMeasurable

theorem sobNorm_eLpNorm_iterated {f : E → F} (hf : ContDiff ℝ ∞ f) (k j : ℕ) (p : ℝ≥0∞) :
    eLpNorm (iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f)) p (volume : Measure E)
      = eLpNorm (iteratedFDeriv ℝ (k + j) f) p volume :=
  eLpNorm_congr_norm_ae (sobNorm_meas_iterated (sobNorm_smooth_iterated hf k) j)
    (sobNorm_meas_iterated hf (k + j)) (ae_of_all _ fun x => sobNorm_iterated j k f x)

/-- Continuous multilinear maps on three-space with values in a finite-dimensional space. -/
theorem sobNorm_finite_multilinear [FiniteDimensional ℝ F] (k : ℕ) :
    FiniteDimensional ℝ (E [×k]→L[ℝ] F) :=
  FiniteDimensional.of_injective
    (ContinuousMultilinearMap.toMultilinearMapLinear : (E [×k]→L[ℝ] F) →ₗ[ℝ] _)
    ContinuousMultilinearMap.toMultilinearMap_injective

/-- The Sobolev inequality. -/
theorem sobNorm_six [FiniteDimensional ℝ F] : ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ ∞ u →
    HasCompactSupport u →
      eLpNorm u 6 volume ≤ C * eLpNorm (iteratedFDeriv ℝ 1 u) 2 (volume : Measure E) := by
  have hfin : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  refine ⟨SNormLESNormFDerivOfEqConst F (volume : Measure E) ((2 : ℝ≥0) : ℝ), fun u hu hc => ?_⟩
  have h1 := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure E) (u := u)
    (hu.of_le (by simp)) hc (p := 2) (p' := 6) (by norm_num)
    (by rw [hfin]; norm_num) (by rw [hfin]; norm_num)
  have h2 : eLpNorm (fderiv ℝ u) 2 (volume : Measure E)
      = eLpNorm (iteratedFDeriv ℝ 1 u) 2 volume :=
    eLpNorm_congr_norm_ae (hu.continuous_fderiv (by simp)).aestronglyMeasurable
      (sobNorm_meas_iterated hu 1) (ae_of_all _ fun x => (norm_iteratedFDeriv_one u).symm)
  rw [← h2]
  exact h1

omit [NormedSpace ℝ F] in
/-- Interpolation between `L²` and `L⁶`. -/
theorem sobNorm_interp {u : E → F} (hm : AEStronglyMeasurable u (volume : Measure E)) :
    eLpNorm u 3 volume ≤ eLpNorm u 2 volume + eLpNorm u 6 (volume : Measure E) := by
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  have : ENNReal.HolderTriple 4 12 3 := by
    refine ⟨?_⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have e2 : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 2 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq.le]
    simp only [ENNReal.toReal_ofNat]; norm_num
  have e6 : (12 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 6 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq.le]
    simp only [ENNReal.toReal_ofNat]; norm_num
  have hm' : AEStronglyMeasurable (fun x => ‖u x‖ ^ (1 / 2 : ℝ)) (volume : Measure E) :=
    (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have h1 : eLpNorm u 3 (volume : Measure E)
      ≤ eLpNorm u 2 volume ^ (1 / 2 : ℝ) * eLpNorm u 6 volume ^ (1 / 2 : ℝ) := by
    have h2 := eLpNorm_norm_rpow (p := 4) u hm hq
    have h6 := eLpNorm_norm_rpow (p := 12) u hm hq
    rw [e2] at h2
    rw [e6] at h6
    rw [← h2, ← h6]
    refine le_trans (eLpNorm_mono hm fun x => ?_) (eLpNorm_smul_le_mul_eLpNorm hm' hm')
    have h0 := norm_nonneg (u x)
    rw [Pi.smul_apply', smul_eq_mul, ← Real.rpow_add_of_nonneg h0 hq.le hq.le]
    norm_num
  refine h1.trans ?_
  set s := eLpNorm u 2 (volume : Measure E) + eLpNorm u 6 volume
  calc _ ≤ s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = s := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hq.le hq.le]
        norm_num

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The square norm of a product is bounded by the norms of order one of the factors. -/
theorem sobNorm_prod [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] : ∃ C : ℝ≥0,
    ∀ (u : E → F) (v : E → F'), ContDiff ℝ ∞ u → HasCompactSupport u → ContDiff ℝ ∞ v →
      HasCompactSupport v → eLpNorm (fun x => ‖u x‖ * ‖v x‖) 2 (volume : Measure E)
        ≤ C * (eLpNorm u 2 volume + eLpNorm (iteratedFDeriv ℝ 1 u) 2 volume)
          * eLpNorm (iteratedFDeriv ℝ 1 v) 2 volume := by
  obtain ⟨C₁, h1⟩ := sobNorm_six (F := F)
  obtain ⟨C₂, h2⟩ := sobNorm_six (F := F')
  have : ENNReal.HolderTriple 3 6 2 := by
    refine ⟨?_⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  refine ⟨(1 + C₁) * C₂, fun u v hu huc hv hvc => ?_⟩
  have hum := hu.continuous.aestronglyMeasurable (μ := (volume : Measure E))
  have hvm := hv.continuous.aestronglyMeasurable (μ := (volume : Measure E))
  have h3 : eLpNorm (fun x => ‖u x‖ * ‖v x‖) 2 (volume : Measure E)
      ≤ eLpNorm u 3 volume * eLpNorm v 6 volume := by
    rw [← eLpNorm_norm u hum, ← eLpNorm_norm v hvm]
    exact eLpNorm_smul_le_mul_eLpNorm hum.norm hvm.norm
  have h4 : eLpNorm u 3 (volume : Measure E)
      ≤ (1 + C₁ : ℝ≥0) * (eLpNorm u 2 volume + eLpNorm (iteratedFDeriv ℝ 1 u) 2 volume) := by
    refine (sobNorm_interp hum).trans ((add_le_add le_rfl (h1 u hu huc)).trans ?_)
    rw [mul_add, ENNReal.coe_add, ENNReal.coe_one]
    gcongr
    · exact le_mul_of_one_le_left zero_le le_self_add
    · exact le_add_self
  refine h3.trans ((mul_le_mul' h4 (h2 v hv hvc)).trans (le_of_eq ?_))
  rw [ENNReal.coe_mul]
  ring

omit [NormedSpace ℝ F] [NormedSpace ℝ F'] in
/-- The square norm of a product, one factor in the maximum norm. -/
theorem sobNorm_prod_sup {u : E → F} {v : E → F'} (hu : AEStronglyMeasurable u volume)
    (hv : AEStronglyMeasurable v volume) {S : ℝ≥0∞} (hS : ∀ x, ‖u x‖ₑ ≤ S) :
    eLpNorm (fun x => ‖u x‖ * ‖v x‖) 2 (volume : Measure E) ≤ S * eLpNorm v 2 volume := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (hu.norm.mul hv.norm) (ae_of_all _ fun x => ?_)
  rw [eNorm_mul, eNorm_norm, eNorm_norm]
  gcongr
  exact hS x

omit [NormedSpace ℝ F] in
/-- The square norm of a function that is bounded pointwise by a linear combination. -/
theorem sobNorm_sum_bound {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0) {u : E → F} {v : ι → E → ℝ}
    (hu : AEStronglyMeasurable u volume) (h : ∀ x, ‖u x‖ ≤ ∑ i ∈ s, c i * v i x) :
    eLpNorm u 2 (volume : Measure E) ≤ ∑ i ∈ s, c i * eLpNorm (v i) 2 volume := by
  have h1 : eLpNorm u 2 (volume : Measure E)
      ≤ eLpNorm (∑ i ∈ s, (c i : ℝ) • v i) 2 volume := by
    refine eLpNorm_mono_real hu fun x => (h x).trans (le_of_eq ?_)
    simp [Finset.sum_apply]
  refine h1.trans ((eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun i _ => ?_))
  refine eLpNorm_const_smul_le.trans (le_of_eq ?_)
  congr 1
  simp

end ClosedNS.Flat
