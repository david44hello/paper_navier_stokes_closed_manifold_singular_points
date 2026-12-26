-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Metric
public import ClosedNS.Flat.HeatBridge.Joint

/-!
# The time derivative of the shrinking field

The time derivative of a jointly smooth family of solenoidal fields with a common support is
again such a family.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- A family of solenoidal fields, jointly smooth before time one, with supports in one ball. -/
structure defect_Family (r : ℝ) (a : ℝ → E → E) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × E => a z.1 z.2) (Iio 1 ×ˢ univ)
  off : ∀ t < 1, ∀ x ∉ closedBall (0 : E) r, a t x = 0
  div_free : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, Flat.divg (a t) x = 0

variable {r : ℝ} {a : ℝ → E → E}

theorem defect_isOpen : IsOpen (Iio (1 : ℝ) ×ˢ (univ : Set E)) := isOpen_Iio.prod isOpen_univ

theorem defect_mem_nhds {t : ℝ} (ht : t < 1) (x : E) :
    Iio (1 : ℝ) ×ˢ (univ : Set E) ∈ 𝓝 (t, x) :=
  defect_isOpen.mem_nhds (mk_mem_prod ht (mem_univ x))

namespace defect_Family

theorem slice (h : defect_Family r a) {t : ℝ} (ht : t < 1) : ContDiff ℝ ∞ (a t) :=
  contDiffOn_univ.1 (h.smooth.comp (contDiff_prodMk_right t).contDiffOn fun x _ => ⟨ht, mem_univ x⟩)

theorem tsupport_le (h : defect_Family r a) {t : ℝ} (ht : t < 1) :
    tsupport (a t) ⊆ closedBall 0 r :=
  closure_minimal (fun x hx => by_contra fun hx' => hx (h.off t ht x hx')) isClosed_closedBall

theorem test (h : defect_Family r a) {ρ : ℝ} (hr : r < ρ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Flat.IsTestField (ball 0 ρ) (a t) :=
  ⟨h.slice ht.2, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (h.tsupport_le ht.2), (h.tsupport_le ht.2).trans (closedBall_subset_ball hr), h.div_free t ht⟩

theorem cont (h : defect_Family r a) :
    ContinuousOn (fun z : ℝ × E => a z.1 z.2) (Iio 1 ×ˢ univ) := h.smooth.continuousOn

/-- The derivative in space is the partial derivative of the joint function. -/
theorem fderiv_eq (h : defect_Family r a) {t : ℝ} (ht : t < 1) (x : E) :
    fderiv ℝ (a t) x
      = (fderiv ℝ (fun z : ℝ × E => a z.1 z.2) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have h1 : HasFDerivAt (fun z : ℝ × E => a z.1 z.2)
      (fderiv ℝ (fun z : ℝ × E => a z.1 z.2) (t, x)) (t, x) :=
    ((h.smooth.contDiffAt (defect_mem_nhds ht x)).differentiableAt
      (by simp)).hasFDerivAt
  exact (h1.comp x (hasFDerivAt_prodMk_right t x)).fderiv

theorem cont_fderiv (h : defect_Family r a) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ (a z.1) z.2) (Iio 1 ×ˢ univ) := by
  have h1 := (h.smooth.fderiv_of_isOpen (m := ∞) defect_isOpen (by simp)).continuousOn
  have h2 : ContinuousOn (fun z : ℝ × E => (fderiv ℝ (fun z : ℝ × E => a z.1 z.2) z).comp
      (ContinuousLinearMap.inr ℝ ℝ E)) (Iio 1 ×ˢ univ) := h1.clm_comp continuousOn_const
  exact h2.congr fun z hz => h.fderiv_eq hz.1 z.2

theorem hasDerivAt (h : defect_Family r a) {t : ℝ} (ht : t < 1) (x : E) :
    HasDerivAt (fun s => a s x) (deriv (fun s => a s x) t) t := by
  have h1 : DifferentiableAt ℝ (fun z : ℝ × E => a z.1 z.2) (t, x) :=
    (h.smooth.contDiffAt (defect_mem_nhds ht x)).differentiableAt (by simp)
  exact (h1.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).differentiableAt.hasDerivAt

theorem deriv_smooth (h : defect_Family r a) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => deriv (fun s => a s z.2) z.1) (Iio 1 ×ˢ univ) := by
  have h1 := (h.smooth.fderiv_of_isOpen (m := ∞) defect_isOpen (by simp)).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : E))))
  refine h1.congr fun z hz => ?_
  have h2 : DifferentiableAt ℝ (fun z : ℝ × E => a z.1 z.2) (z.1, z.2) :=
    (h.smooth.contDiffAt (defect_isOpen.mem_nhds hz)).differentiableAt (by simp)
  exact (h2.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

theorem deriv_off (h : defect_Family r a) {t : ℝ} (ht : t < 1) {x : E}
    (hx : x ∉ closedBall (0 : E) r) : deriv (fun s => a s x) t = 0 := by
  have : (fun s => a s x) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs using h.off s hs x hx
  rw [this.deriv_eq, deriv_const]

/-- The time derivative is again a family of solenoidal fields. -/
theorem deriv (h : defect_Family r a) :
    defect_Family r fun t x => _root_.deriv (fun s => a s x) t := by
  refine ⟨h.deriv_smooth, fun t ht x hx => h.deriv_off ht hx, fun t ht x => ?_⟩
  set b : ℝ → E → E := fun t x => _root_.deriv (fun s => a s x) t with hb
  obtain ⟨c, htc, hc1⟩ := exists_between ht.2
  have hc0 : 0 < c := ht.1.trans_lt htc
  have hsub : Icc 0 c ⊆ Iio (1 : ℝ) := fun s hs => hs.2.trans_lt hc1
  have hslice : ∀ s < 1, ContDiff ℝ ∞ (b s) := fun s hs =>
    contDiffOn_univ.1 (h.deriv_smooth.comp (contDiff_prodMk_right s).contDiffOn
      fun x _ => ⟨hs, mem_univ x⟩)
  have hfd : ∀ s < 1, ∀ x, fderiv ℝ (b s) x
      = (fderiv ℝ (fun z : ℝ × E => b z.1 z.2) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    intro s hs x
    have h1 : HasFDerivAt (fun z : ℝ × E => b z.1 z.2)
        (fderiv ℝ (fun z : ℝ × E => b z.1 z.2) (s, x)) (s, x) :=
      ((h.deriv_smooth.contDiffAt (defect_mem_nhds hs x)).differentiableAt
        (by simp)).hasFDerivAt
    exact (h1.comp x (hasFDerivAt_prodMk_right s x)).fderiv
  have hcf : ContinuousOn (fun z : ℝ × E => fderiv ℝ (b z.1) z.2) (Iio 1 ×ˢ univ) := by
    have h1 := (h.deriv_smooth.fderiv_of_isOpen (m := ∞) defect_isOpen (by simp)).continuousOn
    have h2 : ContinuousOn (fun z : ℝ × E => (fderiv ℝ (fun z : ℝ × E => b z.1 z.2) z).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) (Iio 1 ×ˢ univ) := h1.clm_comp continuousOn_const
    exact h2.congr fun z hz => hfd z.1 hz.1 z.2
  have hj : Flat.bridge_Joint (Icc 0 c) 1 b :=
    ⟨h.deriv_smooth.continuousOn.mono (prod_mono hsub Subset.rfl),
      fun s hs => (hslice s (hsub hs)).differentiable (by simp),
      hcf.mono (prod_mono hsub Subset.rfl)⟩
  have hkey := Flat.bridge_hasDeriv_fderiv (b := c) (A := a) (B := b)
    (fun s hs => (h.slice (hsub hs)).differentiable (by simp)) hj
    (fun s hs x => (h.hasDerivAt (hsub hs) x).hasDerivWithinAt) t ⟨ht.1, htc.le⟩ x
  have hdiv := Flat.heatPot_divL.hasFDerivAt.comp_hasDerivWithinAt t hkey
  have hzero : HasDerivWithinAt (fun s => Flat.heatPot_divL (fderiv ℝ (a s) x)) 0 (Icc 0 c) t := by
    refine (hasDerivWithinAt_const t (Icc 0 c) (0 : ℝ)).congr (fun s hs => ?_) ?_
    · rw [← Flat.heatPot_divg_eq]; exact h.div_free s ⟨hs.1, hsub hs⟩ x
    · rw [← Flat.heatPot_divg_eq]; exact h.div_free t ht x
  rw [Flat.heatPot_divg_eq]
  exact (uniqueDiffOn_Icc hc0 t ⟨ht.1, htc.le⟩).eq_deriv _ hdiv hzero

end defect_Family

end ClosedNS
