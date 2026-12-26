-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.Norm
public import ClosedNS.Defect.Residual
public import ClosedNS.Flat.Flow

/-!
# The error of the metric for a field in a ball

The difference of the curl with the metric matrix and the flat curl, and its curl, are bounded
by the field and its first and second derivatives, with a small factor.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

section Ord

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {y : E} {n : ℕ}
  {p q : ℤ} {C : ℝ}

/-- At distance one the order does not matter. -/
theorem pulse_ord_p {f : E → F} (h : defect_Ord U y 1 n p C f) : defect_Ord U y 1 n q C f :=
  ⟨h.smooth, fun i hi => (h.bound i hi).trans (by simp)⟩

end Ord

variable {ρ κ D B c : ℝ} {W : E → E →L[ℝ] E} {m : E → ℝ} {V : E → E} {y : E}

theorem pulse_ord_matrix (hW : defect_Metric ρ κ W m) (hκ : 0 ≤ κ) (hy : y ∈ ball (0 : E) ρ)
    (hyD : ‖y‖ ≤ D) (hD : 1 ≤ D) : defect_Ord (ball 0 ρ) y 1 2 0 (κ * D) fun z => W z - 1 := by
  have hder : ∀ i : ℕ, ‖iteratedFDeriv ℝ (i + 1) (fun z => W z - 1) y‖
      = ‖iteratedFDeriv ℝ (i + 1) W y‖ := fun i => by
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
    congr 2
    funext z
    exact fderiv_sub_const _
  have hκD : κ ≤ κ * D := le_mul_of_one_le_right hκ hD
  refine ⟨hW.smooth_W.sub contDiffOn_const, fun i hi => ?_⟩
  rw [one_zpow, mul_one]
  interval_cases i
  · simp only [norm_iteratedFDeriv_zero]
    exact (hW.zero y hy).trans (by gcongr)
  · rw [hder 0]
    exact (hW.one y hy).trans hκD
  · rw [hder 1]
    exact (hW.two y hy).trans hκD

/-- The part of the curl that comes from the metric. -/
def pulse_Y (W : E → E →L[ℝ] E) (V : E → E) (z : E) : E :=
  W z (Flat.curl (fun x => W x (V x)) z) - Flat.curl V z

/-- The product with the difference of the matrix and the identity. -/
theorem pulse_ord_diff (hW : defect_Metric ρ κ W m) (hκ : 0 ≤ κ) (hy : y ∈ ball (0 : E) ρ)
    (hyD : ‖y‖ ≤ D) (hD : 1 ≤ D) {n : ℕ} (hn : n ≤ 2) (hV : defect_Ord (ball 0 ρ) y 1 n 0 c V) :
    defect_Ord (ball 0 ρ) y 1 n 0 (4 * (κ * D) * c) fun z => (W z - 1) (V z) := by
  have hc := hV.nonneg one_pos
  have hid : ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h1 := defect_Ord.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) isOpen_ball hy one_pos
    ((pulse_ord_matrix hW hκ hy hyD hD).mono one_pos hn le_rfl) hV
  refine (pulse_ord_p h1).mono one_pos le_rfl ?_
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
  have hκD : 0 ≤ κ * D := by positivity
  calc _ ≤ 1 * (2 ^ 2 * (κ * D * c)) := by gcongr
    _ = _ := by ring

/-- The constant in the bound of the metric error. -/
def pulse_K (B : ℝ) : ℝ := 4 * ‖Flat.pulse_curlL‖ + 4 * (‖Flat.pulse_curlL‖ * (1 + 4 * B))

theorem pulse_K_nonneg (hB : 0 ≤ B) : 0 ≤ pulse_K B := by
  have : 0 ≤ ‖Flat.pulse_curlL‖ := norm_nonneg Flat.pulse_curlL
  unfold pulse_K
  positivity

theorem pulse_ord_Y (hW : defect_Metric ρ κ W m) (hκ : 0 ≤ κ) (hy : y ∈ ball (0 : E) ρ)
    (hyD : ‖y‖ ≤ D) (hD : 1 ≤ D) (hB : κ * D ≤ B) {n : ℕ} (hn : n ≤ 1)
    (hV : defect_Ord (ball 0 ρ) y 1 (n + 1) 0 c V) :
    defect_Ord (ball 0 ρ) y 1 n 0 (pulse_K B * (κ * D) * c) (pulse_Y W V) := by
  have hU : IsOpen (ball (0 : E) ρ) := isOpen_ball
  have hc := hV.nonneg one_pos
  have hκD : 0 ≤ κ * D := by positivity
  have hB0 : 0 ≤ B := hκD.trans hB
  have hL0 : 0 ≤ ‖Flat.pulse_curlL‖ := norm_nonneg Flat.pulse_curlL
  set L := ‖Flat.pulse_curlL‖ with hL
  set EV : E → E := fun z => (W z - 1) (V z) with hEV
  have oEV := pulse_ord_diff hW hκ hy hyD hD (show n + 1 ≤ 2 by omega) hV
  have o1 : defect_Ord (ball 0 ρ) y 1 n 0 (L * c) (Flat.curl V) := pulse_ord_p (hV.curl hU hy)
  have o2 : defect_Ord (ball 0 ρ) y 1 n 0 (L * (4 * (κ * D) * c)) (Flat.curl EV) :=
    pulse_ord_p (oEV.curl hU hy)
  have hWV : (fun x => W x (V x)) = fun x => V x + EV x := by
    funext z; simp [hEV]
  have dV : ∀ z ∈ ball (0 : E) ρ, DifferentiableAt ℝ V z := fun z hz =>
    (hV.smooth.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have dEV : ∀ z ∈ ball (0 : E) ρ, DifferentiableAt ℝ EV z := fun z hz =>
    (oEV.smooth.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  set X : E → E := Flat.curl fun x => W x (V x) with hX
  have hXeq : ∀ z ∈ ball (0 : E) ρ, X z = Flat.curl V z + Flat.curl EV z := fun z hz => by
    rw [hX, hWV]
    exact defect_curl_add (dV z hz) (dEV z hz)
  have oX : defect_Ord (ball 0 ρ) y 1 n 0 (L * (1 + 4 * B) * c) X := by
    refine ((o1.add hU hy o2).congr hU hy hXeq).mono one_pos le_rfl ?_
    calc _ = L * (1 + 4 * (κ * D)) * c := by ring
      _ ≤ _ := by gcongr
  have o3 := pulse_ord_diff hW hκ hy hyD hD (show n ≤ 2 by omega) oX
  refine ((o2.add hU hy o3).congr hU hy fun z hz => ?_).mono one_pos le_rfl (le_of_eq ?_)
  · have : W z (X z) = X z + (W z - 1) (X z) := by simp
    rw [pulse_Y, ← hX, this, hXeq z hz]
    abel
  · rw [pulse_K]; ring

/-- The order of a field at a point, from its value and its gradient. -/
theorem pulse_ord_one (hV : ContDiffOn ℝ ∞ V (ball 0 ρ)) (y : E) :
    defect_Ord (ball 0 ρ) y 1 1 0 (3 * (‖V y‖ + ‖Flat.grad V y‖)) V := by
  refine ⟨hV, fun i hi => ?_⟩
  rw [one_zpow, mul_one]
  have h1 := norm_nonneg (V y)
  have h2 := norm_nonneg (Flat.grad V y)
  interval_cases i
  · rw [norm_iteratedFDeriv_zero]; linarith
  · rw [norm_iteratedFDeriv_one]
    linarith [Flat.flow_norm_fderiv_le V y]

theorem pulse_ord_two (hV : ContDiffOn ℝ ∞ V (ball 0 ρ)) (y : E) :
    defect_Ord (ball 0 ρ) y 1 2 0
      (3 * (‖V y‖ + ‖Flat.grad V y‖ + ‖iteratedFDeriv ℝ 2 V y‖)) V := by
  refine ⟨hV, fun i hi => ?_⟩
  rw [one_zpow, mul_one]
  have h1 := norm_nonneg (V y)
  have h2 := norm_nonneg (Flat.grad V y)
  have h3 := norm_nonneg (iteratedFDeriv ℝ 2 V y)
  interval_cases i
  · rw [norm_iteratedFDeriv_zero]; linarith
  · rw [norm_iteratedFDeriv_one]
    linarith [Flat.flow_norm_fderiv_le V y]
  · linarith

theorem pulse_Y_smooth (hW : defect_Metric ρ κ W m) (hV : ContDiffOn ℝ ∞ V (ball 0 ρ)) :
    ContDiffOn ℝ ∞ (pulse_Y W V) (ball 0 ρ) := by
  have hc : ∀ {f : E → E}, ContDiffOn ℝ ∞ f (ball 0 ρ) → ContDiffOn ℝ ∞ (Flat.curl f) (ball 0 ρ) :=
    fun hf => Flat.pulse_curlL.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen isOpen_ball (by simp))
  exact (hW.smooth_W.clm_apply (hc (hW.smooth_W.clm_apply hV))).sub (hc hV)

/-- The three pointwise bounds of the metric error. -/
theorem pulse_metric_point (hW : defect_Metric ρ κ W m) (hκ : 0 ≤ κ) (hy : y ∈ ball (0 : E) ρ)
    (hyD : ‖y‖ ≤ D) (hD : 1 ≤ D) (hB : κ * D ≤ B) (hV : ContDiffOn ℝ ∞ V (ball 0 ρ)) :
    ‖pulse_Y W V y‖ ≤ 3 * pulse_K B * (κ * D) * (‖V y‖ + ‖Flat.grad V y‖) ∧
    ‖Flat.curl (pulse_Y W V) y‖ ≤ 3 * ‖Flat.pulse_curlL‖ * pulse_K B * (κ * D)
      * (‖V y‖ + ‖Flat.grad V y‖ + ‖iteratedFDeriv ℝ 2 V y‖) ∧
    ‖Flat.curl (fun z => (W z - 1) (V z)) y‖ ≤ 12 * ‖Flat.pulse_curlL‖ * (κ * D)
      * (‖V y‖ + ‖Flat.grad V y‖) := by
  have hU : IsOpen (ball (0 : E) ρ) := isOpen_ball
  have h1 := (pulse_ord_Y hW hκ hy hyD hD hB (Nat.zero_le 1) (pulse_ord_one hV y)).norm_le
  have h2 := ((pulse_ord_Y hW hκ hy hyD hD hB le_rfl (pulse_ord_two hV y)).curl hU hy).norm_le
  have h3 := ((pulse_ord_diff hW hκ hy hyD hD one_le_two (pulse_ord_one hV y)).curl hU hy).norm_le
  rw [one_zpow, mul_one] at h1 h2 h3
  exact ⟨h1.trans_eq (by ring), h2.trans_eq (by ring), h3.trans_eq (by ring)⟩

theorem pulse_W_point (hW : defect_Metric ρ κ W m) (hκ : 0 ≤ κ) (hy : y ∈ ball (0 : E) ρ)
    (hyD : ‖y‖ ≤ D) (hB : κ * D ≤ B) (v : E) :
    ‖(W y - 1) v‖ ≤ κ * D * ‖v‖ ∧ ‖W y v‖ ≤ (1 + B) * ‖v‖ := by
  have h1 : ‖(W y - 1) v‖ ≤ κ * D * ‖v‖ := by
    refine ((W y - 1).le_opNorm v).trans ?_
    gcongr
    exact (hW.zero y hy).trans (by gcongr)
  refine ⟨h1, ?_⟩
  have h2 : W y v = v + (W y - 1) v := by simp
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  have : κ * D * ‖v‖ ≤ B * ‖v‖ := by gcongr
  linarith

end ClosedNS
