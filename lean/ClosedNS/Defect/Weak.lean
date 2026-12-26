-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Residual
public import ClosedNS.Defect.ByParts

/-!
# The weak form of the equation in a chart

All derivatives are moved to the shrinking field. The result is the pairing of the test field with
the residual, and the residual is the equation defect in flat space up to a small error.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- For a solenoidal field the double curl is minus the Laplacian. -/
theorem defect_curl_curl {a : E → E} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hdiv : ∀ x, Flat.divg a x = 0) (x : E) : Flat.curl (Flat.curl a) x = - Flat.lap a x := by
  rw [Flat.heatPot_curl_curl ⟨ha, hc⟩ x, show Flat.divg a = fun _ => 0 from funext hdiv]
  have h1 : Flat.heatPot_gradS (fun _ : E => (0 : ℝ)) x = 0 := by
    rw [Flat.heatPot_gradS_eq]; simp
  have h2 : Flat.heatPot_lap a x = Flat.lap a x := rfl
  rw [h1, h2, zero_add, neg_one_smul]

/-- The transport term is the rotation term plus a gradient. -/
theorem defect_adv_eq {a : E → E} (ha : ContDiff ℝ ∞ a) (x : E) :
    Flat.adv a a x = cross (Flat.curl a x) (a x)
      + Flat.heatPot_gradS (fun z => ‖a z‖ ^ 2 / 2) x := by
  have hd := (ha.differentiable (by simp) x).hasFDerivAt
  have hg : ∀ v, fderiv ℝ (fun z => ‖a z‖ ^ 2 / 2) x v = ⟪a x, fderiv ℝ a x v⟫_ℝ := by
    intro v
    have h1 := (hd.norm_sq).mul_const (1 / 2 : ℝ)
    have h2 : (fun z => ‖a z‖ ^ 2 / 2) = fun z => ‖a z‖ ^ 2 * (1 / 2 : ℝ) := by
      funext z; ring
    rw [h2, h1.fderiv]
    simp
  have hs : a x = a x 0 • Flat.ee 0 + a x 1 • Flat.ee 1 + a x 2 • Flat.ee 2 := by
    ext i; fin_cases i <;> simp [Flat.ee]
  have hadv : Flat.adv a a x = a x 0 • fderiv ℝ a x (Flat.ee 0)
      + a x 1 • fderiv ℝ a x (Flat.ee 1) + a x 2 • fderiv ℝ a x (Flat.ee 2) := by
    rw [Flat.adv]
    conv_lhs => rw [hs]
    simp only [map_add, map_smul]
  rw [hadv]
  ext k
  have hgk : ∀ k : Fin 3, Flat.heatPot_gradS (fun z => ‖a z‖ ^ 2 / 2) x k
      = a x 0 * fderiv ℝ a x (Flat.ee k) 0 + a x 1 * fderiv ℝ a x (Flat.ee k) 1
        + a x 2 * fderiv ℝ a x (Flat.ee k) 2 := fun k => by
    rw [Flat.heatPot_gradS]
    change fderiv ℝ (fun z => ‖a z‖ ^ 2 / 2) x (Flat.ee k) = _
    rw [hg]
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have hk : (cross (Flat.curl a x) (a x) + Flat.heatPot_gradS (fun z => ‖a z‖ ^ 2 / 2) x) k
      = cross (Flat.curl a x) (a x) k + Flat.heatPot_gradS (fun z => ‖a z‖ ^ 2 / 2) x k := rfl
  rw [hk, hgk]
  fin_cases k <;> simp [cross, Flat.curl] <;> ring

/-- The residual of the equation in a chart, with the gradients of the pressure and of the kinetic
energy. -/
def defect_res (W : E → E →L[ℝ] E) (m : E → ℝ) (lam : ℝ) (a a' : E → E) (ϖ : E → ℝ) (y : E) : E :=
  defect_field W m lam a a' y + Flat.heatPot_gradS ϖ y
    + Flat.heatPot_gradS (fun z => ‖a z‖ ^ 2 / 2) y

theorem defect_res_sub {W : E → E →L[ℝ] E} {m : E → ℝ} {lam : ℝ} {a a' : E → E} {ϖ : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hdiv : ∀ x, Flat.divg a x = 0) (y : E) :
    defect_res W m lam a a' ϖ y
      = (a' y - Flat.lap a y + Flat.adv a a y + gradient ϖ y) + (defect_field W m lam a a' y
        - (a' y + Flat.curl (Flat.curl a) y + cross (Flat.curl a y) (a y))) := by
  rw [defect_res, defect_curl_curl ha hc hdiv, defect_adv_eq ha, defect_gradS_eq]
  abel

/-- A function that is continuous in a ball and zero off a compact subset is integrable. -/
theorem defect_integrableOn {F : Type*} [NormedAddCommGroup F] {f : E → F} {ρ : ℝ} {K : Set E}
    (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hf : ContinuousOn f (ball 0 ρ))
    (h0 : ∀ x ∉ K, f x = 0) : IntegrableOn f (ball (0 : E) ρ) :=
  ((hf.mono hKρ).integrableOn_compact hK).of_forall_sdiff_eq_zero measurableSet_ball
    fun x hx => h0 x hx.2

section

variable {ρ κ lam : ℝ} {W : E → E →L[ℝ] E} {m : E → ℝ} {a a' ph : E → E} {ϖ : E → ℝ} {K : Set E}

theorem defect_curl_zero {f : E → E} {x : E} (hx : x ∉ tsupport f) : Flat.curl f x = 0 := by
  have : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with z hz
      using image_eq_zero_of_notMem_tsupport hz
  rw [Flat.pulse_curl_eq, this.fderiv_eq]
  simp

theorem defect_gradS_zero {q : E → ℝ} {x : E} (hx : x ∉ tsupport q) :
    Flat.heatPot_gradS q x = 0 := by
  have : q =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport q).isOpen_compl.mem_nhds hx] with z hz
      using image_eq_zero_of_notMem_tsupport hz
  rw [Flat.heatPot_gradS_eq, this.fderiv_eq]
  simp

theorem defect_tsupport_le {F : Type*} [Zero F] {f : E → F} (hK : IsClosed K) (h0 : ∀ x ∉ K, f x = 0) : tsupport f ⊆ K :=
  closure_minimal (fun x hx => by_contra fun hx' => hx (h0 x hx')) hK

theorem defect_smooth_curl_mat (hW : defect_Metric ρ κ W m) {f : E → E}
    (hf : ContDiffOn ℝ ∞ f (ball 0 ρ)) :
    ContDiffOn ℝ ∞ (Flat.curl fun x => W x (f x)) (ball 0 ρ) :=
  Flat.pulse_curlL.contDiff.comp_contDiffOn
    ((hW.smooth_W.clm_apply hf).fderiv_of_isOpen isOpen_ball (by simp))

/-- The weak form of the equation in a chart is the pairing with the residual. -/
theorem defect_weak (hW : defect_Metric ρ κ W m) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ)
    (ha : ContDiff ℝ ∞ a) (ha0 : ∀ x ∉ K, a x = 0) (ha' : Continuous a') (ha0' : ∀ x ∉ K, a' x = 0)
    (hϖ : ContDiff ℝ ∞ ϖ) (hϖ0 : ∀ x ∉ K, ϖ x = 0) (hph : ContDiffOn ℝ ∞ ph (ball 0 ρ))
    (hdiv : ∀ x ∈ ball (0 : E) ρ, Flat.divg ph x = 0) :
    (∫ y in ball (0 : E) ρ, ⟪W y (a' y), ph y⟫_ℝ)
      + (∫ y in ball (0 : E) ρ, ⟪W y (Flat.curl (fun x => W x (a x)) y),
          Flat.curl (fun x => W x (ph x)) y⟫_ℝ)
      + lam * (∫ y in ball (0 : E) ρ, ⟪W y (a y), ph y⟫_ℝ)
      + (∫ y in ball (0 : E) ρ, m y * ⟪cross (Flat.curl (fun x => W x (a x)) y) (a y), ph y⟫_ℝ)
      = ∫ y in ball (0 : E) ρ, ⟪defect_res W m lam a a' ϖ y, ph y⟫_ℝ := by
  have hKc := hK.isClosed
  set Y : E → E := Flat.curl fun x => W x (a x) with hY
  set ψ : E → E := fun x => W x (Y x) with hψ
  have hYs : ContDiffOn ℝ ∞ Y (ball 0 ρ) := defect_smooth_curl_mat hW ha.contDiffOn
  have hY0 : ∀ x ∉ K, Y x = 0 := fun x hx => defect_curl_zero fun hx' =>
    hx (defect_tsupport_le (f := fun x => W x (a x)) hKc
      (fun z hz => by simp only [ha0 z hz, map_zero]) hx')
  have hψs : ContDiff ℝ ∞ ψ := defect_smooth_of_supp isOpen_ball hKc hKρ
    (hW.smooth_W.clm_apply hYs) fun x hx => by rw [hψ]; simp only [hY0 x hx, map_zero]
  have hψt : tsupport ψ ⊆ K := defect_tsupport_le hKc fun x hx => by
    rw [hψ]; simp only [hY0 x hx, map_zero]
  have hψc : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport _) hψt
  have hZ0 : ∀ x ∉ K, Flat.curl ψ x = 0 := fun x hx => defect_curl_zero fun hx' => hx (hψt hx')
  have hZs : ContDiff ℝ ∞ (Flat.curl ψ) := Flat.pulse_contDiff_curl hψs
  have hq : ContDiff ℝ ∞ fun z => ‖a z‖ ^ 2 / 2 := (ha.norm_sq ℝ).div_const _
  have hqt : tsupport (fun z => ‖a z‖ ^ 2 / 2) ⊆ K := defect_tsupport_le hKc fun x hx => by
    simp [ha0 x hx]
  have hϖt : tsupport ϖ ⊆ K := defect_tsupport_le hKc hϖ0
  have cW := hW.smooth_W.continuousOn
  have cp := hph.continuousOn
  -- the five parts of the residual are integrable against the test field
  have key : ∀ f : E → E, ContinuousOn f (ball 0 ρ) → (∀ x ∉ K, f x = 0) →
      IntegrableOn (fun y => ⟪f y, ph y⟫_ℝ) (ball (0 : E) ρ) := fun f hf h0 =>
    defect_integrableOn hK hKρ (ContinuousOn.inner (𝕜 := ℝ) hf cp) fun x hx => by
      rw [h0 x hx, inner_zero_left]
  have i1 := key (fun y => W y (a' y)) (cW.clm_apply ha'.continuousOn) fun x hx => by
    rw [ha0' x hx, map_zero]
  have i2 := key (fun y => W y (Flat.curl ψ y)) (cW.clm_apply hZs.continuous.continuousOn)
    fun x hx => by rw [hZ0 x hx, map_zero]
  have i3 := key (fun y => lam • W y (a y))
    ((cW.clm_apply ha.continuous.continuousOn).const_smul lam) fun x hx => by
      rw [ha0 x hx, map_zero, smul_zero]
  have i4 := key (fun y => m y • cross (Y y) (a y))
    (hW.smooth_m.continuousOn.smul ((Flat.cutoff_cross.continuous.comp_continuousOn
      hYs.continuousOn).clm_apply ha.continuous.continuousOn)) fun x hx => by
      rw [ha0 x hx, defect_cross_eq, map_zero, smul_zero]
  have hgs : ∀ q : E → ℝ, ContDiff ℝ ∞ q → tsupport q ⊆ K →
      IntegrableOn (fun y => ⟪Flat.heatPot_gradS q y, ph y⟫_ℝ) (ball (0 : E) ρ) := fun q hq hqt =>
    key _ (Flat.heatPot_gradL.continuous.comp (hq.continuous_fderiv (by simp))).continuousOn
      fun x hx => defect_gradS_zero fun hx' => hx (hqt hx')
  have i5 := hgs ϖ hϖ hϖt
  have i6 := hgs _ hq hqt
  have hg : ∀ q : E → ℝ, ContDiff ℝ ∞ q → tsupport q ⊆ K →
      ∫ y in ball (0 : E) ρ, ⟪Flat.heatPot_gradS q y, ph y⟫_ℝ = 0 := fun q hq hqt =>
    defect_grad_ball hq (hK.of_isClosed_subset (isClosed_tsupport _) hqt) (hqt.trans hKρ) hph hdiv
  have e2 : ∫ y in ball (0 : E) ρ, ⟪W y (Y y), Flat.curl (fun x => W x (ph x)) y⟫_ℝ
      = ∫ y in ball (0 : E) ρ, ⟪W y (Flat.curl ψ y), ph y⟫_ℝ := by
    refine (defect_curl_ball hψs hψc (hψt.trans hKρ) (hW.smooth_W.clm_apply hph)).trans ?_
    exact setIntegral_congr_fun (s := ball (0 : E) ρ) measurableSet_ball fun y hy =>
      (hW.symm y hy _ _).symm
  have e3 : lam * ∫ y in ball (0 : E) ρ, ⟪W y (a y), ph y⟫_ℝ
      = ∫ y in ball (0 : E) ρ, ⟪lam • W y (a y), ph y⟫_ℝ := by
    rw [← integral_const_mul]
    simp only [real_inner_smul_left]
  have e4 : ∫ y in ball (0 : E) ρ, m y * ⟪cross (Y y) (a y), ph y⟫_ℝ
      = ∫ y in ball (0 : E) ρ, ⟪m y • cross (Y y) (a y), ph y⟫_ℝ := by
    simp only [real_inner_smul_left]
  rw [e2, e3, e4]
  have hsum : ∀ y, ⟪defect_res W m lam a a' ϖ y, ph y⟫_ℝ = ⟪W y (a' y), ph y⟫_ℝ
      + ⟪W y (Flat.curl ψ y), ph y⟫_ℝ + ⟪lam • W y (a y), ph y⟫_ℝ
      + ⟪m y • cross (Y y) (a y), ph y⟫_ℝ + ⟪Flat.heatPot_gradS ϖ y, ph y⟫_ℝ
      + ⟪Flat.heatPot_gradS (fun z => ‖a z‖ ^ 2 / 2) y, ph y⟫_ℝ := fun y => by
    simp only [← inner_add_left]
    rfl
  simp only [hsum]
  have a1 := integral_add i1 i2
  have a2 := integral_add (i1.add i2) i3
  have a3 := integral_add ((i1.add i2).add i3) i4
  have a4 := integral_add (((i1.add i2).add i3).add i4) i5
  have a5 := integral_add ((((i1.add i2).add i3).add i4).add i5) i6
  simp only [Pi.add_apply] at a1 a2 a3 a4 a5
  rw [a5, a4, a3, a2, a1, hg ϖ hϖ hϖt, hg _ hq hqt, add_zero, add_zero]

end

end ClosedNS
