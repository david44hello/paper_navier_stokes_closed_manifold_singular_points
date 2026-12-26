-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Metric

/-!
# The residual of the equation in a chart, pointwise

Fields whose derivatives are bounded by powers of a length `d`, and the difference between the
equation with the metric of the chart and the flat equation.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

variable {F F₁ F₂ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- The field `f` is smooth on `U`, and at `y` its derivatives of order `i ≤ n` are at most
`C d^(-p-i)`. -/
structure defect_Ord (U : Set E) (y : E) (d : ℝ) (n : ℕ) (p : ℤ) (C : ℝ) (f : E → F) : Prop where
  smooth : ContDiffOn ℝ ∞ f U
  bound : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f y‖ ≤ C * d ^ (-(p + i))

namespace defect_Ord

variable {U : Set E} {y : E} {d : ℝ} {n : ℕ} {p q : ℤ} {C C₁ C₂ : ℝ}

theorem nonneg {f : E → F} (h : defect_Ord U y d n p C f) (hd : 0 < d) : 0 ≤ C := by
  have h1 := (norm_nonneg _).trans (h.bound 0 (Nat.zero_le _))
  exact nonneg_of_mul_nonneg_left h1 (zpow_pos hd _)

theorem mono {f : E → F} (h : defect_Ord U y d n p C f) (hd : 0 < d) {m : ℕ} (hm : m ≤ n)
    (hC : C ≤ C₁) : defect_Ord U y d m p C₁ f :=
  ⟨h.smooth, fun i hi => (h.bound i (hi.trans hm)).trans (by gcongr)⟩

theorem add {f g : E → F} (hU : IsOpen U) (hy : y ∈ U) (h : defect_Ord U y d n p C₁ f)
    (h' : defect_Ord U y d n p C₂ g) : defect_Ord U y d n p (C₁ + C₂) fun z => f z + g z := by
  refine ⟨h.smooth.add h'.smooth, fun i hi => ?_⟩
  have h1 : ContDiffAt ℝ i f y :=
    (h.smooth.contDiffAt (hU.mem_nhds hy)).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffAt ℝ i g y :=
    (h'.smooth.contDiffAt (hU.mem_nhds hy)).of_le (by exact_mod_cast le_top)
  have he : iteratedFDeriv ℝ i (fun z => f z + g z) y
      = iteratedFDeriv ℝ i f y + iteratedFDeriv ℝ i g y := iteratedFDeriv_add_apply h1 h2
  rw [he, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.bound i hi) (h'.bound i hi))

theorem congr {f g : E → F} (hU : IsOpen U) (hy : y ∈ U) (h : defect_Ord U y d n p C f)
    (hfg : ∀ z ∈ U, g z = f z) : defect_Ord U y d n p C g := by
  refine ⟨h.smooth.congr hfg, fun i hi => ?_⟩
  have he : g =ᶠ[𝓝 y] f := by filter_upwards [hU.mem_nhds hy] with z hz using hfg z hz
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
  exact h.bound i hi

/-- A higher power of the inverse length is allowed, since `d` is bounded. -/
theorem weaken {f : E → F} (h : defect_Ord U y d n p C f) (hd : 0 < d) {D : ℝ} (hD : d ≤ D) :
    defect_Ord U y d n (p + 1) (C * D) f := by
  have hC := h.nonneg hd
  refine ⟨h.smooth, fun i hi => (h.bound i hi).trans ?_⟩
  have he : d ^ (-(p + i)) = d * d ^ (-(p + 1 + i)) := by
    rw [← zpow_one_add₀ hd.ne']
    congr 1
    ring
  rw [he, ← mul_assoc]
  have := zpow_pos hd (-(p + 1 + i))
  gcongr

theorem bilin (B : F₁ →L[ℝ] F₂ →L[ℝ] F) {f : E → F₁} {g : E → F₂} (hU : IsOpen U) (hy : y ∈ U)
    (hd : 0 < d) (h : defect_Ord U y d n p C₁ f) (h' : defect_Ord U y d n q C₂ g) :
    defect_Ord U y d n (p + q) (‖B‖ * (2 ^ n * (C₁ * C₂))) fun z => B (f z) (g z) := by
  have hC₁ := h.nonneg hd
  have hC₂ := h'.nonneg hd
  refine ⟨(B.contDiff.comp_contDiffOn h.smooth).clm_apply h'.smooth, fun i hi => ?_⟩
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear h.smooth h'.smooth hU.uniqueDiffOn hy
    (n := i) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen i hU hy] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
  have hterm : ∀ j ∈ Finset.range (i + 1),
      (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j f U y‖ * ‖iteratedFDerivWithin ℝ (i - j) g U y‖
        ≤ (i.choose j : ℝ) * (C₁ * C₂ * d ^ (-(p + q + i))) := by
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [iteratedFDerivWithin_of_isOpen j hU hy, iteratedFDerivWithin_of_isOpen (i - j) hU hy,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have he : d ^ (-(p + q + i)) = d ^ (-(p + j)) * d ^ (-(q + ((i - j : ℕ) : ℤ))) := by
      rw [← zpow_add₀ hd.ne']
      congr 1
      push_cast [hji]
      ring
    rw [he, show C₁ * C₂ * (d ^ (-(p + j)) * d ^ (-(q + ((i - j : ℕ) : ℤ))))
      = C₁ * d ^ (-(p + j)) * (C₂ * d ^ (-(q + ((i - j : ℕ) : ℤ)))) by ring]
    exact mul_le_mul (h.bound j (hji.trans hi)) (h'.bound (i - j) ((Nat.sub_le _ _).trans hi))
      (norm_nonneg _) (mul_nonneg hC₁ (zpow_nonneg hd.le _))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc (2 ^ n)]
  push_cast
  have := zpow_pos hd (-(p + q + i))
  gcongr
  norm_num

theorem curl {f : E → E} (hU : IsOpen U) (hy : y ∈ U) (h : defect_Ord U y d (n + 1) p C f) :
    defect_Ord U y d n (p + 1) (‖Flat.pulse_curlL‖ * C) (Flat.curl f) := by
  have hs : ContDiffOn ℝ ∞ (fderiv ℝ f) U := h.smooth.fderiv_of_isOpen hU (by simp)
  refine ⟨Flat.pulse_curlL.contDiff.comp_contDiffOn hs, fun i hi => ?_⟩
  have h1 := Flat.pulse_curlL.norm_iteratedFDeriv_comp_left (hs.contDiffAt (hU.mem_nhds hy))
    (n := i) (by exact_mod_cast le_top)
  refine h1.trans ?_
  rw [norm_iteratedFDeriv_fderiv, mul_assoc]
  gcongr
  refine (h.bound (i + 1) (by omega)).trans (le_of_eq ?_)
  congr 2
  push_cast
  ring

theorem norm_le {f : E → F} (h : defect_Ord U y d n p C f) : ‖f y‖ ≤ C * d ^ (-p) := by
  simpa using h.bound 0 (Nat.zero_le _)

end defect_Ord

theorem defect_curl_add {f g : E → E} {y : E} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    Flat.curl (fun z => f z + g z) y = Flat.curl f y + Flat.curl g y := by
  rw [Flat.pulse_curl_eq, Flat.pulse_curl_eq, Flat.pulse_curl_eq, ← map_add]
  exact congrArg _ (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv

theorem defect_curl_congr {f g : E → E} {U : Set E} (hU : IsOpen U) {y : E} (hy : y ∈ U)
    (h : ∀ z ∈ U, f z = g z) : Flat.curl f y = Flat.curl g y := by
  have he : f =ᶠ[𝓝 y] g := by filter_upwards [hU.mem_nhds hy] with z hz using h z hz
  rw [Flat.pulse_curl_eq, Flat.pulse_curl_eq, he.fderiv_eq]

/-- The difference of the matrix and the identity has order `-1` with a small constant. -/
theorem defect_ord_matrix {ρ κ d D : ℝ} {W : E → E →L[ℝ] E} {m : E → ℝ}
    (hW : defect_Metric ρ κ W m) (hκ : 0 ≤ κ) {y : E} (hy : y ∈ ball (0 : E) ρ) (hd : 0 < d)
    (hyd : ‖y‖ ≤ d) (hdD : d ≤ D) (hD : 1 ≤ D) :
    defect_Ord (ball 0 ρ) y d 2 (-1) (κ * D) fun z => W z - 1 := by
  have hder : ∀ i : ℕ, ‖iteratedFDeriv ℝ (i + 1) (fun z => W z - 1) y‖
      = ‖iteratedFDeriv ℝ (i + 1) W y‖ := fun i => by
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
    congr 2
    funext z
    exact fderiv_sub_const _
  have hκD : κ ≤ κ * D := le_mul_of_one_le_right hκ hD
  refine ⟨hW.smooth_W.sub contDiffOn_const, fun i hi => ?_⟩
  interval_cases i
  · have h1 := hW.zero y hy
    simp only [norm_iteratedFDeriv_zero]
    refine h1.trans ?_
    norm_num
    gcongr
  · rw [hder 0]
    refine (hW.one y hy).trans ?_
    norm_num
    exact hκD
  · rw [hder 1]
    refine (hW.two y hy).trans ?_
    norm_num
    rw [mul_assoc]
    refine le_mul_of_one_le_right hκ ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hd]
    linarith

/-- The terms of the equation in a chart, without the gradients: `W` is the matrix of the metric,
`m` is the inverse density, and `lam` is the coefficient of the term of order zero. -/
def defect_field (W : E → E →L[ℝ] E) (m : E → ℝ) (lam : ℝ) (a a' : E → E) (y : E) : E :=
  W y (a' y) + W y (Flat.curl (fun z => W z (Flat.curl (fun x => W x (a x)) z)) y)
    + lam • W y (a y) + m y • cross (Flat.curl (fun x => W x (a x)) y) (a y)

theorem defect_cross_le (v w : E) : ‖cross v w‖ ≤ ‖Flat.cutoff_cross‖ * ‖v‖ * ‖w‖ :=
  Flat.cutoff_cross.le_opNorm₂ v w

/-- The equation in a chart differs from the flat equation by an error of order two with a small
constant. -/
theorem defect_residual_bound {c B D : ℝ} (hB : 0 ≤ B) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ κ lam : ℝ) (W : E → E →L[ℝ] E) (m : E → ℝ) (a a' : E → E) (y : E) (d : ℝ),
      defect_Metric ρ κ W m → 0 ≤ κ → κ * D ≤ B → 0 ≤ lam → y ∈ ball (0 : E) ρ → 0 < d →
      ‖y‖ ≤ d → d ≤ D → defect_Ord (ball 0 ρ) y d 2 1 c a → ‖a' y‖ ≤ c * d⁻¹ ^ 3 →
      ‖defect_field W m lam a a' y
        - (a' y + Flat.curl (Flat.curl a) y + cross (Flat.curl a y) (a y))‖
          ≤ C * (κ * D + lam) * d⁻¹ ^ 2 ∧
      ‖Flat.curl (fun x => W x (a x)) y‖ ≤ C * d⁻¹ ^ 2 := by
  have hL0 : 0 ≤ ‖Flat.pulse_curlL‖ := norm_nonneg Flat.pulse_curlL
  have hX0 : 0 ≤ ‖Flat.cutoff_cross‖ := norm_nonneg Flat.cutoff_cross
  set L := ‖Flat.pulse_curlL‖ with hL
  set X := ‖Flat.cutoff_cross‖ with hX
  set c₀ := max c 0 with hc₀
  have hc0 : 0 ≤ c₀ := le_max_right _ _
  -- the constants, in the order of the proof
  set CY := L * c₀ + L * (4 * (B * c₀)) * D with hCY
  set K₁ := L * (L * (4 * c₀)) + L * (2 * CY) with hK₁
  set CK := L * (L * c₀) + B * K₁ * D with hCK
  have hCY0 : 0 ≤ CY := by positivity
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hCK0 : 0 ≤ CK := by positivity
  set C₁ := c₀ + K₁ + CK + X * CY * c₀ + X * (L * (4 * c₀)) * c₀ with hC₁
  set C₂ := c₀ * D + 4 * (B * c₀) * D ^ 2 with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂ + CY + 1, by positivity, ?_⟩
  intro ρ κ lam W m a a' y d hW hκ hκB hlam hy hd hyd hdD ha ha'
  have hc : 0 ≤ c := ha.nonneg hd
  have hcc : c₀ = c := max_eq_left hc
  rw [hcc] at hCY hK₁ hCK hC₁ hC₂
  have hU : IsOpen (ball (0 : E) ρ) := isOpen_ball
  have hD0 : 0 < D := by linarith
  set e := κ * D with he
  have he0 : 0 ≤ e := by positivity
  have hκe : κ ≤ e := le_mul_of_one_le_right hκ hD
  set δ := d⁻¹ with hδ
  have hδ0 : 0 < δ := inv_pos.2 hd
  have hdδ : d * δ = 1 := mul_inv_cancel₀ hd.ne'
  have hDδ : 1 ≤ D * δ := by
    rw [← hdδ]; gcongr
  -- the field `E a` with `E = W - 1`
  set Ea : E → E := fun z => (W z - 1) (a z) with hEa
  have hid : ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have oE := defect_ord_matrix hW hκ hy hd hyd hdD hD
  have oEa : defect_Ord (ball 0 ρ) y d 2 0 (4 * (e * c)) Ea := by
    refine (defect_Ord.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hU hy hd oE ha).mono hd
      le_rfl ?_
    calc _ ≤ 1 * (2 ^ 2 * (e * c)) := by gcongr
      _ = _ := by ring
  have hWa : ∀ z, W z (a z) = a z + Ea z := fun z => by simp [hEa]
  have da : ∀ z ∈ ball (0 : E) ρ, DifferentiableAt ℝ a z := fun z hz =>
    (ha.smooth.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have dEa : ∀ z ∈ ball (0 : E) ρ, DifferentiableAt ℝ Ea z := fun z hz =>
    (oEa.smooth.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  -- the curl `Y` of `W a`
  set Y : E → E := Flat.curl fun x => W x (a x) with hY
  have hYeq : ∀ z ∈ ball (0 : E) ρ, Y z = Flat.curl a z + Flat.curl Ea z := fun z hz => by
    rw [hY, show (fun x => W x (a x)) = fun x => a x + Ea x from funext hWa]
    exact defect_curl_add (da z hz) (dEa z hz)
  have o1 : defect_Ord (ball 0 ρ) y d 1 2 (L * c) (Flat.curl a) := ha.curl hU hy
  have o2 : defect_Ord (ball 0 ρ) y d 1 1 (L * (4 * (e * c))) (Flat.curl Ea) := oEa.curl hU hy
  have oY : defect_Ord (ball 0 ρ) y d 1 2 CY Y := by
    refine ((o1.add hU hy (o2.weaken hd hdD)).congr hU hy hYeq).mono hd le_rfl ?_
    rw [hCY]
    gcongr
  -- the field `E Y`
  set EY : E → E := fun z => (W z - 1) (Y z) with hEY
  have oEY : defect_Ord (ball 0 ρ) y d 1 1 (2 * (e * CY)) EY := by
    refine (defect_Ord.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hU hy hd
      (oE.mono hd one_le_two le_rfl) oY).mono hd le_rfl ?_
    calc _ ≤ 1 * (2 ^ 1 * (e * CY)) := by gcongr
      _ = _ := by ring
  have hWY : ∀ z, W z (Y z) = Y z + EY z := fun z => by simp [hEY]
  have dd : ∀ {n : ℕ} {q : ℤ} {b : ℝ} {f : E → E}, defect_Ord (ball 0 ρ) y d n q b f →
      DifferentiableAt ℝ f y := fun h =>
    (h.smooth.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  set K : E := Flat.curl (fun z => W z (Y z)) y with hK
  have hKeq : K = Flat.curl (Flat.curl a) y + Flat.curl (Flat.curl Ea) y + Flat.curl EY y := by
    rw [hK, show (fun x => W x (Y x)) = fun x => Y x + EY x from funext hWY,
      defect_curl_add (dd oY) (dd oEY), defect_curl_congr hU hy hYeq,
      defect_curl_add (dd o1) (dd o2)]
  have z2 : d ^ (-(2 : ℤ)) = δ ^ 2 := by rw [zpow_neg, hδ, inv_pow]; norm_cast
  have z3 : d ^ (-(3 : ℤ)) = δ ^ 3 := by rw [zpow_neg, hδ, inv_pow]; norm_cast
  have z1 : d ^ (-(1 : ℤ)) = δ := by rw [zpow_neg, zpow_one]
  have n1 : ‖Flat.curl (Flat.curl a) y‖ ≤ L * (L * c) * δ ^ 3 := by
    have := (o1.curl hU hy).norm_le
    rwa [show (-(2 + 1) : ℤ) = -3 by norm_num, z3] at this
  have n2 : ‖Flat.curl (Flat.curl Ea) y‖ ≤ L * (L * (4 * (e * c))) * δ ^ 2 := by
    have := (o2.curl hU hy).norm_le
    rwa [show (-(1 + 1) : ℤ) = -2 by norm_num, z2] at this
  have n3 : ‖Flat.curl EY y‖ ≤ L * (2 * (e * CY)) * δ ^ 2 := by
    have := (oEY.curl hU hy).norm_le
    rwa [show (-(1 + 1) : ℤ) = -2 by norm_num, z2] at this
  have n4 : ‖Y y‖ ≤ CY * δ ^ 2 := by
    have := oY.norm_le
    rwa [z2] at this
  have n5 : ‖a y‖ ≤ c * δ := by
    have := ha.norm_le
    rwa [z1] at this
  have n6 : ‖Flat.curl Ea y‖ ≤ L * (4 * (e * c)) * δ := by
    have := o2.norm_le
    rwa [z1] at this
  have n7 : ‖Ea y‖ ≤ 4 * (e * c) := by
    have := oEa.norm_le
    simpa using this
  have hE : ∀ v : E, ‖(W y - 1) v‖ ≤ e * d * ‖v‖ := fun v => by
    refine ((W y - 1).le_opNorm v).trans ?_
    gcongr
    exact (hW.zero y hy).trans (by gcongr)
  -- the difference of the double curls
  have k1 : ‖Flat.curl (Flat.curl Ea) y + Flat.curl EY y‖ ≤ e * K₁ * δ ^ 2 := by
    refine (norm_add_le _ _).trans ((add_le_add n2 n3).trans (le_of_eq ?_))
    rw [hK₁]; ring
  have k2 : ‖K‖ ≤ CK * δ ^ 3 := by
    rw [hKeq, add_assoc]
    refine (norm_add_le _ _).trans ((add_le_add n1 k1).trans ?_)
    have : e * K₁ * δ ^ 2 ≤ B * K₁ * D * δ ^ 3 := by
      calc e * K₁ * δ ^ 2 = e * K₁ * δ ^ 2 * 1 := by ring
        _ ≤ B * K₁ * δ ^ 2 * (D * δ) := by gcongr
        _ = _ := by ring
    rw [hCK]
    linarith [this]
  refine ⟨?_, n4.trans ?_⟩
  swap
  · gcongr
    linarith
  have hsum : defect_field W m lam a a' y
      - (a' y + Flat.curl (Flat.curl a) y + cross (Flat.curl a y) (a y))
      = (W y - 1) (a' y) + (Flat.curl (Flat.curl Ea) y + Flat.curl EY y) + (W y - 1) K
        + lam • (a y + Ea y) + (m y - 1) • cross (Y y) (a y) + cross (Flat.curl Ea y) (a y) := by
    have hcr : cross (Y y) (a y) = cross (Flat.curl a y) (a y) + cross (Flat.curl Ea y) (a y) := by
      rw [hYeq y hy]
      exact Flat.cutoff_cross.map_add₂ _ _ _
    have hE1 : ∀ v : E, (W y - 1) v = W y v - v := fun v => by simp
    have hKW : W y K = K + (W y - 1) K := by simp
    have : defect_field W m lam a a' y
        = W y (a' y) + W y K + lam • W y (a y) + m y • cross (Y y) (a y) := rfl
    rw [this, hKW, hWa y, sub_smul, one_smul, hcr, hKeq]
    simp only [hE1]
    abel
  have t1 : ‖(W y - 1) (a' y)‖ ≤ e * c * δ ^ 2 := by
    calc _ ≤ e * d * (c * δ ^ 3) := (hE _).trans (by gcongr)
      _ = e * c * δ ^ 2 * (d * δ) := by ring
      _ = _ := by rw [hdδ, mul_one]
  have t3 : ‖(W y - 1) K‖ ≤ e * CK * δ ^ 2 := by
    calc _ ≤ e * d * (CK * δ ^ 3) := (hE _).trans (by gcongr)
      _ = e * CK * δ ^ 2 * (d * δ) := by ring
      _ = _ := by rw [hdδ, mul_one]
  have t4 : ‖lam • (a y + Ea y)‖ ≤ lam * C₂ * δ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hlam, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ((add_le_add n5 n7).trans ?_)) hlam
    have q1 : c * δ ≤ c * D * δ ^ 2 := by
      calc c * δ = c * δ * 1 := by ring
        _ ≤ c * δ * (D * δ) := by gcongr
        _ = _ := by ring
    have q2 : 4 * (e * c) ≤ 4 * (B * c) * D ^ 2 * δ ^ 2 := by
      calc 4 * (e * c) = 4 * (e * c) * 1 ^ 2 := by ring
        _ ≤ 4 * (B * c) * (D * δ) ^ 2 := by gcongr
        _ = _ := by ring
    rw [hC₂]
    linarith
  have t5 : ‖(m y - 1) • cross (Y y) (a y)‖ ≤ e * (X * CY * c) * δ ^ 2 := by
    rw [norm_smul]
    calc _ ≤ (e * d) * (X * (CY * δ ^ 2) * (c * δ)) := by
          refine mul_le_mul ((hW.dens y hy).trans (by gcongr))
            ((defect_cross_le _ _).trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = e * (X * CY * c) * δ ^ 2 * (d * δ) := by ring
      _ = _ := by rw [hdδ, mul_one]
  have t6 : ‖cross (Flat.curl Ea y) (a y)‖ ≤ e * (X * (L * (4 * c)) * c) * δ ^ 2 := by
    calc _ ≤ X * (L * (4 * (e * c)) * δ) * (c * δ) := (defect_cross_le _ _).trans (by gcongr)
      _ = _ := by ring
  rw [hsum]
  have hfin : e * c * δ ^ 2 + e * K₁ * δ ^ 2 + e * CK * δ ^ 2 + lam * C₂ * δ ^ 2
      + e * (X * CY * c) * δ ^ 2 + e * (X * (L * (4 * c)) * c) * δ ^ 2
      = (C₁ * e + C₂ * lam) * δ ^ 2 := by rw [hC₁]; ring
  refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add t1 k1)) t3)) t4)) t5)) t6) ?_)
  rw [hfin]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_add]
  refine add_le_add ?_ ?_ <;> · gcongr; linarith

end ClosedNS
