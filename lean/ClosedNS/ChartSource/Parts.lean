-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Model
public import ClosedNS.LevelSource.Calc

/-!
# Gradients and solenoidal fields in a ball

Functions that are smooth in a ball and zero outside a compact subset are integrable. The gradient
of such a function is orthogonal to a field that is smooth and solenoidal in the ball.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace

noncomputable section

namespace ClosedNS

theorem chartSource_integrable {W K : Set E} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f W) (h0 : ∀ y, y ∉ K → f y = 0) :
    Integrable f (volume : Measure E) :=
  (levelSource_contDiff_of hW hK.isClosed hKW hf h0).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK h0)

/-- The gradient of a function of compact support is orthogonal to a solenoidal field. -/
theorem chartSource_grad_orthogonal {W K : Set E} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g W) (h0 : ∀ y, y ∉ K → g y = 0) {v : E → E}
    (hv : ContDiffOn ℝ ∞ v W) (hd : ∀ y ∈ W, Flat.divg v y = 0) :
    ∫ y, ⟪Flat.heatPot_gradS g y, v y⟫_ℝ = 0 := by
  have hgs : ContDiff ℝ ∞ g := levelSource_contDiff_of hW hK.isClosed hKW hg h0
  obtain ⟨X, hX, hXv⟩ := levelSource_extend hW hK hKW hv
  set Y : E → E := fun y => g y • Flat.ee 0 with hY
  have hYs : ContDiff ℝ ∞ Y := hgs.smul contDiff_const
  have hYc : HasCompactSupport Y := HasCompactSupport.intro hK fun y hy => by
    rw [hY]
    simp only [h0 y hy, zero_smul]
  have hY0 : ∀ y, Y y 0 = g y := fun y => by simp [hY, Flat.ee]
  have hYd : ∀ y w, fderiv ℝ Y y w 0 = fderiv ℝ g y w := fun y w => by
    have h1 : fderiv ℝ Y y = (fderiv ℝ g y).smulRight (Flat.ee 0) :=
      ((hgs.differentiable (by simp) y).hasFDerivAt.smul_const _).fderiv
    rw [h1]
    simp [Flat.ee]
  have hP := fun i => levelSource_parts_one hX hYs hYc i i 0
  have h2 : ∀ y, ⟪Flat.heatPot_gradS g y, v y⟫_ℝ = ∑ i : Fin 3,
      (fderiv ℝ X y (Flat.ee i) i * Y y 0 + X y i * fderiv ℝ Y y (Flat.ee i) 0) := by
    intro y
    simp only [hY0, hYd, Finset.sum_add_distrib, ← Finset.sum_mul]
    by_cases hy : y ∈ K
    · have h3 : ∑ i, fderiv ℝ X y (Flat.ee i) i = 0 := by
        rw [(hXv y hy).fderiv_eq]
        exact hd y (hKW hy)
      rw [h3, zero_mul, zero_add, (hXv y hy).eq_of_nhds, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [Flat.heatPot_gradS]
    · have h4 : g =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz using h0 z hz
      have h5 : fderiv ℝ g y = 0 := by rw [h4.fderiv_eq, fderiv_const_apply]
      rw [Flat.heatPot_gradS_eq, h5, h0 y hy]
      simp
  simp_rw [h2]
  rw [integral_finsetSum _ fun i _ => (hP i).1]
  exact Finset.sum_eq_zero fun i _ => (hP i).2

end ClosedNS
