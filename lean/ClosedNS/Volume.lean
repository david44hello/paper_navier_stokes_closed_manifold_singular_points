-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Smooth
public import ClosedNS.Volume.Divergence
public import ClosedNS.Volume.Codiff

/-!
# The Riemannian volume and integration by parts

The volume is finite on a closed manifold and agrees with the volume in each preferred chart. The
integral of a divergence is zero, and the codifferential is the adjoint of the differential.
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

variable [MeasurableSpace M] [BorelSpace M]

/-- On the domain of a chart the volume is the volume in this chart. -/
theorem vol_restrict_chart [CompactSpace M] [T2Space M] (x₀ : M) :
    (vol M).restrict (extChartAt (𝓡 3) x₀).source = chartVol x₀ :=
  volume_restrict_eq x₀

theorem vol_finite [CompactSpace M] [T2Space M] : IsFiniteMeasure (vol M) :=
  volume_finite

theorem vol_open_pos [CompactSpace M] [T2Space M] : (vol M).IsOpenPosMeasure :=
  volume_open_pos

/-- The divergence theorem on a closed manifold. -/
theorem integral_divg [CompactSpace M] [T2Space M] {X : VF M} (hX : IsSmooth X) :
    ∫ x, divg X x ∂(vol M) = 0 :=
  volume_integral_divg hX

theorem integral_grad [CompactSpace M] [T2Space M] {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {X : VF M} (hX : IsSmooth X) :
    ∫ x, ⟪grad f x, X x⟫_ℝ ∂(vol M) = - ∫ x, f x * divg X x ∂(vol M) := by
  have h1 : ∀ x, ⟪grad f x, X x⟫_ℝ = divg (fun y => f y • X y) x - f x * divg X x := by
    intro x
    rw [volume_divg_smul (volume_diffAt_of_smooth hX x) ((hf x).mdifferentiableAt (by simp)),
      inner_grad]
    ring
  have hfX : IsSmooth fun y => f y • X y := ContMDiff.smul_section hf hX
  have hi : Integrable (fun x => f x * divg X x) (vol M) :=
    volume_integrable (hf.continuous.mul (divg_smooth hX).continuous)
  simp_rw [h1]
  rw [integral_sub (volume_integrable (divg_smooth hfX).continuous) hi, integral_divg hfX, zero_sub]

/-- The pointwise inner product of two two-forms, given as endomorphisms. -/
def twoInner {x : M} (A B : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) : ℝ :=
  (1 / 2) * ∑ i, ⟪A (frame x i), B (frame x i)⟫_ℝ

/-- The codifferential is the adjoint of `rot`. -/
theorem integral_codiff [CompactSpace M] [T2Space M]
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hB : SmoothEndo B)
    (hskew : ∀ x v w, ⟪B x v, w⟫_ℝ = - ⟪v, B x w⟫_ℝ) {φ : VF M} (hφ : IsSmooth φ) :
    ∫ x, ⟪codiff B x, φ x⟫_ℝ ∂(vol M) = ∫ x, twoInner (B x) (rot φ x) ∂(vol M) := by
  have h1 : ∀ x, twoInner (B x) (rot φ x)
      = ⟪codiff B x, φ x⟫_ℝ - divg (fun y => B y (φ y)) x := by
    intro x
    rw [volume_divg_endo hB hskew hφ x, twoInner]
    ring
  have hc : Continuous fun x => ⟪codiff B x, φ x⟫_ℝ :=
    (ContMDiff.inner_bundle (E := fun x : M => TangentSpace (𝓡 3) x)
      (codiff_smooth hB) hφ).continuous
  simp_rw [h1]
  rw [integral_sub (volume_integrable hc)
    (volume_integrable (divg_smooth (hB φ hφ)).continuous), integral_divg (hB φ hφ), sub_zero]

theorem divg_codiff [CompactSpace M] [T2Space M]
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hB : SmoothEndo B)
    (hskew : ∀ x v w, ⟪B x v, w⟫_ℝ = - ⟪v, B x w⟫_ℝ) (x : M) : divg (codiff B) x = 0 := by
  have hX : IsSmooth (codiff B) := codiff_smooth hB
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (divg (codiff B)) := divg_smooth hX
  have h1 : ∫ x, divg (codiff B) x * divg (codiff B) x ∂(vol M) = 0 := by
    have h2 := integral_grad hf hX
    have h3 := integral_codiff hB hskew (grad_smooth hf)
    have h4 : ∀ x, twoInner (B x) (rot (grad (divg (codiff B))) x) = 0 := by
      intro x
      simp [twoInner, rot_grad hf x]
    have h5 : ∫ x, ⟪grad (divg (codiff B)) x, codiff B x⟫_ℝ ∂(vol M)
        = ∫ x, ⟪codiff B x, grad (divg (codiff B)) x⟫_ℝ ∂(vol M) :=
      integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
    simp_rw [h4, integral_zero] at h3
    rw [h5, h3] at h2
    linarith
  have hc : Continuous fun x => divg (codiff B) x * divg (codiff B) x :=
    hf.continuous.mul hf.continuous
  have := vol_open_pos (M := M)
  have h6 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)
    (volume_integrable hc)).1 h1
  exact mul_self_eq_zero.1 (congrFun ((hc.ae_eq_iff_eq (vol M) continuous_zero).1 h6) x)

end ClosedNS
