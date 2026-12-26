-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartCalc

/-!
# The vector field on the manifold defined by a field in the chart

On the image of the chart the field `push V` is a combination of the coordinate fields with
smooth coefficients. It is zero outside the image of the support of `V`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

omit [IsManifold (𝓡 3) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)] in
/-- The value of `push V` at a point of the image of the chart. -/
theorem chartInt_push_apply (h : IsScaledChart p ℓ ρ A Φ G) (V : E → E) {y : E}
    (hy : y ∈ ball 0 ρ) : push ℓ ρ Φ G V (Φ y)
      = (ℓ ^ (-(3 / 2) : ℝ) * (dens G y)⁻¹) • chartCalc_D Φ y (V y) := by
  have h1 : Function.invFunOn Φ (ball 0 ρ) (Φ y) = y := h.injOn.leftInvOn_invFunOn hy
  have h2 : push ℓ ρ Φ G V (Φ y) = (((ℓ ^ (-(3 / 2) : ℝ) *
      (dens G (Function.invFunOn Φ (ball 0 ρ) (Φ y)))⁻¹) •
      (mfderiv (𝓡 3) (𝓡 3) Φ (Function.invFunOn Φ (ball 0 ρ) (Φ y))
        (V (Function.invFunOn Φ (ball 0 ρ) (Φ y))) : E) : E)) :=
    ite_eq_left (mem_image_of_mem Φ hy)
  rw [h2, h1]
  rfl

omit [IsManifold (𝓡 3) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)] in
/-- Outside the image of the support the field is zero. -/
theorem chartInt_push_zero (h : IsScaledChart p ℓ ρ A Φ G) (V : E → E) {x : M}
    (hx : x ∉ Φ '' tsupport V) : push ℓ ρ Φ G V x = 0 := by
  by_cases h1 : x ∈ Φ '' ball 0 ρ
  · obtain ⟨y, hy, rfl⟩ := h1
    have h2 : V y = 0 := image_eq_zero_of_notMem_tsupport fun h3 => hx (mem_image_of_mem Φ h3)
    rw [chartInt_push_apply h V hy, h2, map_zero, smul_zero]
  · exact ite_eq_right h1

theorem chartInt_push_hat (h : IsScaledChart p ℓ ρ A Φ G) (V : E → E) {y : E}
    (hy : y ∈ ball 0 ρ) : hat ℓ Φ G (push ℓ ρ Φ G V) y = V y := by
  have h1 := (Real.rpow_pos_of_pos h.scale_pos (3 / 2)).ne'
  have h2 := (chartCalc_dens_pos h hy).ne'
  have h3 : chartCalc_Di Φ y (chartCalc_D Φ y (V y)) = V y := chartCalc_Di_D h hy (V y)
  have h4 : chartPull Φ (push ℓ ρ Φ G V) y
      = (ℓ ^ (-(3 / 2) : ℝ) * (dens G y)⁻¹) • V y := by
    rw [chartPull, chartInt_push_apply h V hy, map_smul]
    exact congrArg _ h3
  rw [hat, h4, smul_smul, Real.rpow_neg h.scale_pos.le]
  have h5 : ℓ ^ (3 / 2 : ℝ) * dens G y * ((ℓ ^ (3 / 2 : ℝ))⁻¹ * (dens G y)⁻¹) = 1 := by
    field_simp
  rw [h5, one_smul]

/-- On the image of the chart the field is smooth. -/
theorem chartInt_push_smoothAt (h : IsScaledChart p ℓ ρ A Φ G) {V : E → E}
    (hV : ContDiff ℝ ∞ V) {y : E} (hy : y ∈ ball 0 ρ) :
    smooth_At (push ℓ ρ Φ G V) (Φ y) := by
  set c : Fin 3 → E → ℝ := fun i z => ℓ ^ (-(3 / 2) : ℝ) * (dens G z)⁻¹ * V z i with hc
  have hcs : ∀ i, smooth_FunAt (fun x => c i (chartCalc_inv ρ Φ x)) (Φ y) := by
    intro i
    have h1 : ContDiffAt ℝ ∞ (dens G) y :=
      (chartCalc_dens_smooth h).contDiffAt (isOpen_ball.mem_nhds hy)
    have h2 : ContDiffAt ℝ ∞ (fun z => V z i) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).contDiff.comp hV).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (c i) y :=
      (contDiffAt_const.mul (h1.inv (chartCalc_dens_pos h hy).ne')).mul h2
    have h4 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c i) (chartCalc_inv ρ Φ (Φ y)) := by
      rw [chartCalc_inv_left h hy]
      exact contMDiffAt_iff_contDiffAt.2 h3
    exact h4.comp (Φ y) (chartCalc_inv_smoothAt h hy)
  refine smooth_at_congr (smooth_at_sum (s := Finset.univ)
    (u := fun i x => c i (chartCalc_inv ρ Φ x) • chartCalc_e ρ Φ (Flat.ee i) x) fun i _ =>
      smooth_at_smul (hcs i) (chartCalc_e_smoothAt h hy _)) ?_
  refine chartCalc_eventually h hy ?_
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  rw [chartInt_push_apply h V hz]
  simp only [chartCalc_inv_left h hz, chartCalc_e_apply h hz]
  conv_lhs => rw [← chartCalc_sum_ee (V z), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_smul]

variable [T2Space M]

omit [IsManifold (𝓡 3) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)] in
/-- Near a point outside the image of the support the field is zero. -/
theorem chartInt_push_near (h : IsScaledChart p ℓ ρ A Φ G) {V : E → E} (hc : HasCompactSupport V)
    (hs : tsupport V ⊆ ball 0 ρ) {x : M} (hx : x ∉ Φ '' tsupport V) :
    ∀ᶠ z in 𝓝 x, push ℓ ρ Φ G V z = 0 := by
  have h1 : IsCompact (Φ '' tsupport V) :=
    IsCompact.image_of_continuousOn hc (h.smooth.continuousOn.mono hs)
  filter_upwards [h1.isClosed.isOpen_compl.mem_nhds hx] with z hz
  exact chartInt_push_zero h V hz

theorem chartInt_push_smooth (h : IsScaledChart p ℓ ρ A Φ G) {V : E → E}
    (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) (hs : tsupport V ⊆ ball 0 ρ) :
    IsSmooth (push ℓ ρ Φ G V) := by
  refine smooth_at_iff.2 fun x => ?_
  by_cases hx : x ∈ Φ '' tsupport V
  · obtain ⟨y, hy, rfl⟩ := hx
    exact chartInt_push_smoothAt h hV (hs hy)
  · refine smooth_at_congr (smooth_at_sum (s := (∅ : Finset (Fin 3)))
      (u := fun _ => push ℓ ρ Φ G V) fun i hi => by simp at hi) ?_
    filter_upwards [chartInt_push_near h hc hs hx] with z hz
    rw [hz, Finset.sum_empty]

/-- The divergence of a field that comes from a solenoidal field in the chart is zero. -/
theorem chartInt_push_divg (h : IsScaledChart p ℓ ρ A Φ G) {V : E → E}
    (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) (hs : tsupport V ⊆ ball 0 ρ)
    (hd : ∀ y, Flat.divg V y = 0) (x : M) : divg (push ℓ ρ Φ G V) x = 0 := by
  have hsm := chartInt_push_smooth h hV hc hs
  by_cases hx : x ∈ Φ '' tsupport V
  · obtain ⟨y, hy', rfl⟩ := hx
    have hy := hs hy'
    have h1 := chart_hat_divg h hsm hy
    have h2 : hat ℓ Φ G (push ℓ ρ Φ G V) =ᶠ[𝓝 y] V := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using chartInt_push_hat h V hz
    have h3 : Flat.divg (hat ℓ Φ G (push ℓ ρ Φ G V)) y = 0 := by
      rw [Flat.divg, h2.fderiv_eq]
      exact hd y
    rw [h3] at h1
    refine (mul_eq_zero.1 h1.symm).resolve_left (mul_pos ?_ (chartCalc_dens_pos h hy)).ne'
    exact Real.rpow_pos_of_pos h.scale_pos _
  · have h1 : nabla (push ℓ ρ Φ G V) x = 0 :=
      (smooth_nabla_congr (v := (0 : VF M)) (hsm x) (chartInt_push_near h hc hs hx)).trans
        (volume_nabla_zero x)
    simp [divg, h1]

end ClosedNS
