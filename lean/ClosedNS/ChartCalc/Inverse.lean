-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Chart
public import ClosedNS.Volume

/-!
# The inverse of a scaled chart

A chart `Φ` on a ball is given as a map from the ball to the manifold. Its inverse is smooth on
the image, by the inverse function theorem, and its derivative is the inverse of the derivative
of `Φ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- The inverse of the chart `Φ` on the ball of radius `ρ`. -/
def chartCalc_inv (ρ : ℝ) (Φ : E → M) : M → E := Function.invFunOn Φ (ball 0 ρ)

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem chartCalc_inv_left (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    chartCalc_inv ρ Φ (Φ y) = y :=
  h.injOn.leftInvOn_invFunOn hy

theorem chartCalc_smoothAt (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ y :=
  h.smooth.contMDiffAt (isOpen_ball.mem_nhds hy)

theorem chartCalc_mdiffAt (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    MDifferentiableAt (𝓡 3) (𝓡 3) Φ y :=
  (chartCalc_smoothAt h hy).mdifferentiableAt (by simp)

/-- The image under the chart of a neighbourhood of `y` is a neighbourhood of `Φ y`. -/
theorem chartCalc_image_nhds (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    {s : Set E} (hs : s ∈ 𝓝 y) : Φ '' (s ∩ ball 0 ρ) ∈ 𝓝 (Φ y) := by
  have h1 : interior s ∩ ball 0 ρ ⊆ ball 0 ρ := inter_subset_right
  refine mem_of_superset ((h.isOpen_image _ h1 (isOpen_interior.inter isOpen_ball)).mem_nhds
    (mem_image_of_mem _ ⟨mem_interior_iff_mem_nhds.2 hs, hy⟩)) ?_
  exact image_mono (inter_subset_inter_left _ interior_subset)

/-- A property that holds in the chart near `y` holds on the manifold near `Φ y`. -/
theorem chartCalc_eventually (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    {P : M → Prop} (hP : ∀ᶠ z in 𝓝 y, P (Φ z)) : ∀ᶠ x in 𝓝 (Φ y), P x := by
  filter_upwards [chartCalc_image_nhds h hy hP] with x hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact hz.1

theorem chartCalc_inv_continuousAt (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    ContinuousAt (chartCalc_inv ρ Φ) (Φ y) := by
  rw [ContinuousAt, chartCalc_inv_left h hy]
  refine tendsto_def.2 fun s hs => ?_
  filter_upwards [chartCalc_image_nhds h hy hs] with x hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [mem_preimage, chartCalc_inv_left h hz.2]
  exact hz.1

/-- The inverse of the chart is smooth. -/
theorem chartCalc_inv_smoothAt (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartCalc_inv ρ Φ) (Φ y) := by
  have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) (Φ y)) (Φ y) := contMDiffAt_extChartAt
  set F : E → E := extChartAt (𝓡 3) (Φ y) ∘ Φ with hF
  have hFs : ContDiffAt ℝ ∞ F y :=
    contMDiffAt_iff_contDiffAt.1 (hc.comp y (chartCalc_smoothAt h hy))
  have hinv : (mfderiv (𝓡 3) (𝓡 3) F y).IsInvertible := by
    have h1 : mfderiv (𝓡 3) (𝓡 3) F y = (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (Φ y)) (Φ y)).comp
        (mfderiv (𝓡 3) (𝓡 3) Φ y) :=
      mfderiv_comp y (hc.mdifferentiableAt (by simp)) (chartCalc_mdiffAt h hy)
    rw [h1]
    exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := 𝓡 3) (Φ y))).comp
      (h.invertible y hy)
  obtain ⟨e, he⟩ := hinv
  let e' : E ≃L[ℝ] E := e
  have hd : HasFDerivAt F (e' : E →L[ℝ] E) y := by
    have h1 := (hFs.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [← he] at h1
    exact h1.hasFDerivAt
  have hstrict := hFs.hasStrictFDerivAt hd (by simp)
  have hG := hFs.to_localInverse hd (by simp)
  have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (hFs.localInverse hd (by simp) ∘ extChartAt (𝓡 3) (Φ y))
      (Φ y) := (contMDiffAt_iff_contDiffAt.2 hG).comp (Φ y) hc
  refine h2.congr_of_eventuallyEq (chartCalc_eventually h hy ?_)
  filter_upwards [hstrict.eventually_left_inverse, isOpen_ball.mem_nhds hy] with z hz hzb
  rw [chartCalc_inv_left h hzb]
  exact hz.symm

theorem chartCalc_inv_deriv (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (v : E) :
    (mfderiv (𝓡 3) (𝓡 3) (chartCalc_inv ρ Φ) (Φ y) (mfderiv (𝓡 3) (𝓡 3) Φ y v) : E) = v := by
  have h1 : (chartCalc_inv ρ Φ ∘ Φ) =ᶠ[𝓝 y] id := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact chartCalc_inv_left h hz
  have h2 := h1.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp y ((chartCalc_inv_smoothAt h hy).mdifferentiableAt (by simp))
    (chartCalc_mdiffAt h hy), mfderiv_id] at h2
  exact congrArg (fun L => L v) h2

/-- The derivative of the inverse is the inverse of the derivative. -/
theorem chartCalc_inv_mfderiv (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (v : TangentSpace (𝓡 3) (Φ y)) :
    (mfderiv (𝓡 3) (𝓡 3) (chartCalc_inv ρ Φ) (Φ y) v : E)
      = (mfderiv (𝓡 3) (𝓡 3) Φ y).inverse v := by
  obtain ⟨w, rfl⟩ := (h.invertible y hy).surjective v
  exact (chartCalc_inv_deriv h hy w).trans ((h.invertible y hy).inverse_apply_self w).symm

theorem chartCalc_inv_invertible (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    (mfderiv (𝓡 3) (𝓡 3) (chartCalc_inv ρ Φ) (Φ y)).IsInvertible := by
  obtain ⟨e, he⟩ := h.invertible y hy
  refine ⟨e.symm, ContinuousLinearMap.ext fun v => ?_⟩
  have h1 := chartCalc_inv_mfderiv h hy v
  rw [← he, ContinuousLinearMap.inverse_equiv] at h1
  exact h1.symm

end ClosedNS
