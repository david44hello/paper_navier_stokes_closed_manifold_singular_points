-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Rates.Push
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Harmonic fields and fields that are moved from a chart

A harmonic field has no curl. In a chart its one-form is therefore a gradient, and a gradient is
orthogonal to the solenoidal fields with compact support.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- A function that is continuous near a compact set and zero outside it is integrable. -/
theorem change_integrable {U K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {f : E → ℝ}
    (hf : ContinuousOn f U) (h0 : ∀ y, y ∉ K → f y = 0) : Integrable f := by
  refine (integrableOn_iff_integrable_of_support_subset (s := K) fun y hy => ?_).1
    ((hf.mono hKU).integrableOn_compact hK)
  by_contra h
  exact hy (h0 y h)

/-- A field without curl is a gradient in a ball. -/
theorem change_exact {α : E → E} {r : ℝ} (hα : ContDiffOn ℝ ∞ α (ball 0 r))
    (hc : ∀ y ∈ ball 0 r, Flat.curl α y = 0) :
    ∃ q : E → ℝ, ∀ y ∈ ball 0 r, HasFDerivAt q (innerSL ℝ (α y)) y := by
  have hd : ∀ y ∈ ball 0 r, DifferentiableAt ℝ α y := fun y hy =>
    (hα.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have h1 : ∀ y ∈ ball 0 r, HasFDerivAt (fun y => innerSL ℝ (α y))
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) ∘L fderiv ℝ α y) y := fun y hy =>
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp y (hd y hy).hasFDerivAt
  refine Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric (convex_ball 0 r) isOpen_ball
    (fun y hy => (h1 y hy).differentiableAt.differentiableWithinAt) fun y hy v w => ?_
  rw [(h1 y hy).fderiv]
  change ⟪fderiv ℝ α y v, w⟫_ℝ = ⟪fderiv ℝ α y w, v⟫_ℝ
  have h2 := chartCalc_curl α y v w
  rw [hc y hy] at h2
  have h3 : ⟪cross (0 : E) v, w⟫_ℝ = 0 := by
    have h4 : cross (0 : E) v = 0 := by
      ext i
      fin_cases i <;> simp [cross]
    rw [h4, inner_zero_left]
  linarith

/-- A field without curl is orthogonal to the solenoidal test fields. -/
theorem change_orth {α V : E → E} {r : ℝ} (hα : ContDiffOn ℝ ∞ α (ball 0 r))
    (hc : ∀ y ∈ ball 0 r, Flat.curl α y = 0) (hV : Flat.IsTestField (ball 0 r) V) :
    ∫ y in ball 0 r, ⟪V y, α y⟫_ℝ = 0 := by
  obtain ⟨q, hq⟩ := change_exact hα hc
  have hK : IsCompact (tsupport V) := hV.compact
  have hV0 : ∀ y, y ∉ tsupport V → V y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hdV : ∀ y, DifferentiableAt ℝ V y := hV.smooth.differentiable (by simp)
  have hcomp : ∀ (i : Fin 3) y, HasFDerivAt (fun z => V z i)
      ((EuclideanSpace.proj i : E →L[ℝ] ℝ) ∘L fderiv ℝ V y) y := fun i y =>
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp y (hdV y).hasFDerivAt
  have hcV : ∀ i : Fin 3, Continuous fun z => V z i := fun i =>
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp hV.smooth.continuous
  have hdc : ∀ i : Fin 3, Continuous fun z => fderiv ℝ (fun w => V w i) z (Flat.ee i) := by
    intro i
    simp only [(hcomp i _).fderiv]
    exact (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp
      ((hV.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hd0 : ∀ (i : Fin 3) y, y ∉ tsupport V →
      fderiv ℝ (fun w => V w i) y (Flat.ee i) = 0 := by
    intro i y hy
    have h1 : fderiv ℝ V y = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hy (tsupport_fderiv_subset ℝ h)
    rw [(hcomp i y).fderiv, h1]
    simp
  have hqc : ContinuousOn q (ball 0 r) := fun y hy =>
    (hq y hy).continuousAt.continuousWithinAt
  have hqd : ∀ i : Fin 3, ContinuousOn (fun y => fderiv ℝ q y (Flat.ee i)) (ball 0 r) := by
    intro i
    have h1 : ContinuousOn (fun y => ⟪α y, Flat.ee i⟫_ℝ) (ball 0 r) :=
      hα.continuousOn.inner continuousOn_const
    refine h1.congr fun y hy => ?_
    simp only [(hq y hy).fderiv]
    rfl
  have i1 : ∀ i : Fin 3, Integrable fun y => fderiv ℝ q y (Flat.ee i) * V y i := fun i =>
    change_integrable hK hV.support ((hqd i).mul (hcV i).continuousOn) fun y hy => by
      simp [hV0 y hy]
  have i2 : ∀ i : Fin 3, Integrable fun y => q y * fderiv ℝ (fun w => V w i) y (Flat.ee i) :=
    fun i => change_integrable hK hV.support (hqc.mul (hdc i).continuousOn) fun y hy => by
      simp [hd0 i y hy]
  have i3 : ∀ i : Fin 3, Integrable fun y => q y * V y i :=
    fun i => change_integrable hK hV.support (hqc.mul (hcV i).continuousOn) fun y hy => by
      simp [hV0 y hy]
  have hts : ∀ i : Fin 3, tsupport (fun w => V w i) ⊆ tsupport V := fun i =>
    closure_mono fun y hy h => hy (by simp [h])
  have h2 : ∀ i : Fin 3, ∫ y, fderiv ℝ q y (Flat.ee i) * V y i
      = - ∫ y, q y * fderiv ℝ (fun w => V w i) y (Flat.ee i) := by
    intro i
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 i) (i2 i) (i3 i)
      (fun y hy => (hq y (hV.support (hts i hy))).differentiableAt)
      (fun y _ => (hcomp i y).differentiableAt), neg_neg]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [hV0 y fun h => hy (hV.support h), inner_zero_left]]
  have h3 : ∀ y, ⟪V y, α y⟫_ℝ = ∑ i : Fin 3, fderiv ℝ q y (Flat.ee i) * V y i := by
    intro y
    by_cases hy : y ∈ tsupport V
    · simp only [(hq y (hV.support hy)).fderiv, innerSL_apply_apply, Flat.ee, PiLp.inner_apply]
      simp
    · simp [hV0 y hy]
  simp_rw [h3]
  rw [integral_finsetSum _ fun i _ => i1 i]
  simp_rw [h2]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => i2 i, neg_eq_zero]
  have h4 : ∀ y, ∑ i : Fin 3, q y * fderiv ℝ (fun w => V w i) y (Flat.ee i) = 0 := by
    intro y
    have h5 := hV.div_free y
    rw [Flat.divg] at h5
    have h6 : ∀ i : Fin 3, fderiv ℝ (fun w => V w i) y (Flat.ee i)
        = fderiv ℝ V y (Flat.ee i) i := fun i => by
      rw [(hcomp i y).fderiv]
      rfl
    simp_rw [h6]
    rw [← Finset.mul_sum, h5, mul_zero]
  simp [h4]

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M]

variable [CompactSpace M] [T2Space M]

/-- The two-form of a harmonic field is zero. -/
theorem change_harmonic_rot {h : VF M} (hh : IsHarmonic h) (x : M) :
    twoInner (rot h x) (rot h x) = 0 := by
  have hs := hh.smooth
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (divg h) := divg_smooth hs
  have h1 := integral_codiff (rot_smooth hs) (fun x => model_rot_skew h x) hs
  have h2 := integral_grad hd hs
  have h3 : ∫ x, ⟪codiff (rot h) x, h x⟫_ℝ ∂(vol M) = ∫ x, ⟪grad (divg h) x, h x⟫_ℝ ∂(vol M) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h4 := hh.laplace x
    rw [hodgeLap, sub_eq_zero] at h4
    simp only [h4]
  have hc : Continuous fun x => twoInner (rot h x) (rot h x) := model_two_cont hs hs
  have h5 : ∫ x, twoInner (rot h x) (rot h x) ∂(vol M) = 0 := by
    refine le_antisymm ?_ (model_two_int_nonneg h)
    rw [← h1, h3, h2, neg_nonpos]
    exact integral_nonneg fun x => mul_self_nonneg _
  have := vol_open_pos (M := M)
  have h6 := (integral_eq_zero_iff_of_nonneg (fun x => model_two_nonneg _) (model_int hc)).1 h5
  exact congrFun ((hc.ae_eq_iff_eq (vol M) continuous_zero).1 h6) x

/-- In a chart the one-form of a harmonic field has no curl. -/
theorem change_harmonic_curl {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}
    (hΦ : IsScaledChart p ℓ ρ A Φ G) {h : VF M} (hh : IsHarmonic h) {y : E} (hy : y ∈ ball 0 ρ) :
    chartCurl G (hat ℓ Φ G h) y = 0 := by
  have h1 := chart_twoInner hΦ hh.smooth hh.smooth hy
  rw [change_harmonic_rot hh, mat, _root_.smul_apply, real_inner_smul_left] at h1
  have h2 := (chartCalc_inner_G_ge hΦ hy (chartCurl G (hat ℓ Φ G h) y)).1
  have h3 := chartCalc_dens_pos hΦ hy
  have h4 := hΦ.scale_pos
  have h5 : ⟪G y (chartCurl G (hat ℓ Φ G h) y), chartCurl G (hat ℓ Φ G h) y⟫_ℝ = 0 := by
    have h6 : ℓ⁻¹ ^ 3 * (dens G y)⁻¹ ≠ 0 := by positivity
    have h7 : (dens G y)⁻¹ ≠ 0 := by positivity
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left h6)).resolve_left h7
  rw [h5] at h2
  have h6 : ‖chartCurl G (hat ℓ Φ G h) y‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)

/-- Fields that are moved from a chart are orthogonal to the harmonic fields. -/
theorem change_push_harmonic {p : M} {ℓ ρ A R : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}
    (hΦ : IsScaledChart p ℓ ρ A Φ G) (hR : R ≤ ρ) {V : E → E} (hV : Flat.IsTestField (ball 0 R) V)
    {h : VF M} (hh : IsHarmonic h) : ∫ x, ⟪push ℓ ρ Φ G V x, h x⟫_ℝ ∂(vol M) = 0 := by
  have hV' : Flat.IsTestField (ball 0 ρ) V :=
    ⟨hV.smooth, hV.compact, hV.support.trans (ball_subset_ball hR), hV.div_free⟩
  obtain ⟨h1, h2, h3, -⟩ := chart_push hΦ hV'.smooth hV'.compact hV'.support
  have hc : Continuous fun x => ⟪push ℓ ρ Φ G V x, h x⟫_ℝ := model_inner_cont h1 hh.smooth
  obtain ⟨hd1, hd2⟩ := chart_dens hΦ
  have hdi : ContDiffOn ℝ ∞ (fun y => (dens G y)⁻¹) (ball 0 ρ) :=
    hd1.inv fun y hy => by have := (hd2 y hy).1; positivity
  have hα : ContDiffOn ℝ ∞ (fun y => mat G y (hat ℓ Φ G h y)) (ball 0 ρ) :=
    (hdi.smul hΦ.smooth_G).clm_apply (chart_hat_smooth hΦ hh.smooth)
  rw [chart_integral hΦ hc.measurable fun x hx => by
    rw [h2 x fun hx' => hx (image_mono hV'.support hx'), inner_zero_left]]
  have h4 : ∫ y in ball 0 ρ, ⟪push ℓ ρ Φ G V (Φ y), h (Φ y)⟫_ℝ * dens G y
      = ∫ y in ball 0 ρ, ℓ⁻¹ * ⟪V y, mat G y (hat ℓ Φ G h y)⟫_ℝ := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have hm := (chartCalc_dens_pos hΦ hy).ne'
    simp only [chart_inner hΦ _ _ hy, h3 y hy, mat, _root_.smul_apply, real_inner_smul_left,
      real_inner_smul_right, hΦ.symm y hy]
    field_simp
  rw [h4, integral_const_mul,
    change_orth hα (fun y hy => change_harmonic_curl hΦ hh hy) hV', mul_zero, mul_zero]

end ClosedNS
