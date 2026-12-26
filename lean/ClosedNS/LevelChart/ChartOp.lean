-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelChart.Cut
public import ClosedNS.Energy
public import ClosedNS.Flat.Flow.Basic

/-!
# The Hodge operator on solenoidal fields in a chart

In a chart the operator `d* d` is, up to the square of the scale, the curl of the curl with the
matrix `mat G`. The proof is by the weak form: both sides have the same integrals with all fields
that have compact support in the chart.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

namespace Flat

theorem levelChart_integral_six {a₁ a₂ a₃ a₄ a₅ a₆ : E → ℝ} (h₁ : Integrable a₁)
    (h₂ : Integrable a₂) (h₃ : Integrable a₃) (h₄ : Integrable a₄) (h₅ : Integrable a₅)
    (h₆ : Integrable a₆) :
    ∫ y, ((a₁ y - a₂ y) + (a₃ y - a₄ y) + (a₅ y - a₆ y)) = ((∫ y, a₁ y) - ∫ y, a₂ y)
      + ((∫ y, a₃ y) - ∫ y, a₄ y) + ((∫ y, a₅ y) - ∫ y, a₆ y) := by
  rw [integral_add (f := fun y => (a₁ y - a₂ y) + (a₃ y - a₄ y)) (g := fun y => a₅ y - a₆ y)
      ((h₁.sub h₂).add (h₃.sub h₄)) (h₅.sub h₆),
    integral_add (f := fun y => a₁ y - a₂ y) (g := fun y => a₃ y - a₄ y) (h₁.sub h₂) (h₃.sub h₄),
    integral_sub h₁ h₂, integral_sub h₃ h₄, integral_sub h₅ h₆]

/-- Integration by parts for the curl. -/
theorem levelChart_curl_parts {f g : E → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : ∫ y, ⟪f y, curl g y⟫_ℝ = ∫ y, ⟪curl f y, g y⟫_ℝ := by
  have hfd : ∀ i j y, fderiv ℝ (fun x => f x j) y (ee i) = fderiv ℝ f y (ee i) j := by
    intro i j y
    have h := ((EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt.comp y
      (hf.differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ (fun x => f x j) y = _ at h
    rw [h]; rfl
  have hgd : ∀ i j y, fderiv ℝ (fun x => g x j) y (ee i) = fderiv ℝ g y (ee i) j := by
    intro i j y
    have h := ((EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt.comp y
      (hg.differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ (fun x => g x j) y = _ at h
    rw [h]; rfl
  have hfc : ∀ j, ContDiff ℝ ∞ fun x => f x j := fun j =>
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.comp hf
  have hgc : ∀ j, ContDiff ℝ ∞ fun x => g x j := fun j =>
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.comp hg
  have hgs : ∀ j, HasCompactSupport fun x => g x j := fun j =>
    hc.mono fun x hx h0 => hx (by simp [h0])
  have hcf : ∀ i j, Continuous fun y => fderiv ℝ f y (ee i) j := fun i j =>
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.comp (flow_smooth_partial hf i).continuous
  have hcg : ∀ i j, Continuous fun y => fderiv ℝ g y (ee i) j := fun i j =>
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.comp (flow_smooth_partial hg i).continuous
  have hsg : ∀ i j, HasCompactSupport fun y => fderiv ℝ g y (ee i) j := fun i j =>
    (flow_compact_partial hc i).mono fun x hx h0 => hx (by
      change fderiv ℝ g x (ee i) = 0 at h0
      simp [h0])
  have hi1 : ∀ i j k, Integrable (fun y => f y k * fderiv ℝ g y (ee i) j) (volume : Measure E) :=
    fun i j k => ((hfc k).continuous.mul (hcg i j)).integrable_of_hasCompactSupport
      (hsg i j).mul_left
  have hi2 : ∀ i j k, Integrable (fun y => fderiv ℝ f y (ee i) k * g y j) (volume : Measure E) :=
    fun i j k => ((hcf i k).mul (hgc j).continuous).integrable_of_hasCompactSupport
      (hgs j).mul_left
  have hparts : ∀ i j k, ∫ y, f y k * fderiv ℝ g y (ee i) j
      = - ∫ y, fderiv ℝ f y (ee i) k * g y j := by
    intro i j k
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
      (f := fun y => f y k) (g := fun y => g y j) (v := ee i)
      (by simpa only [hfd] using hi2 i j k) (by simpa only [hgd] using hi1 i j k)
      (((hfc k).continuous.mul (hgc j).continuous).integrable_of_hasCompactSupport
        (hgs j).mul_left)
      (fun y _ => (hfc k).differentiable (by simp) y)
      (fun y _ => (hgc j).differentiable (by simp) y)
    simpa only [hfd, hgd] using h
  have e1 : ∀ y, ⟪f y, curl g y⟫_ℝ
      = (f y 0 * fderiv ℝ g y (ee 1) 2 - f y 0 * fderiv ℝ g y (ee 2) 1)
        + (f y 1 * fderiv ℝ g y (ee 2) 0 - f y 1 * fderiv ℝ g y (ee 0) 2)
        + (f y 2 * fderiv ℝ g y (ee 0) 1 - f y 2 * fderiv ℝ g y (ee 1) 0) := by
    intro y
    simp [curl, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have e2 : ∀ y, ⟪curl f y, g y⟫_ℝ
      = (fderiv ℝ f y (ee 1) 2 * g y 0 - fderiv ℝ f y (ee 2) 1 * g y 0)
        + (fderiv ℝ f y (ee 2) 0 * g y 1 - fderiv ℝ f y (ee 0) 2 * g y 1)
        + (fderiv ℝ f y (ee 0) 1 * g y 2 - fderiv ℝ f y (ee 1) 0 * g y 2) := by
    intro y
    simp [curl, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  simp_rw [e1, e2]
  rw [levelChart_integral_six (hi1 _ _ _) (hi1 _ _ _) (hi1 _ _ _) (hi1 _ _ _) (hi1 _ _ _)
      (hi1 _ _ _), levelChart_integral_six (hi2 _ _ _) (hi2 _ _ _) (hi2 _ _ _) (hi2 _ _ _)
      (hi2 _ _ _) (hi2 _ _ _)]
  simp only [hparts]
  ring

theorem levelChart_curl_congr {f g : E → E} {y : E} (h : f =ᶠ[𝓝 y] g) : curl f y = curl g y := by
  rw [heatPot_curl_eq, heatPot_curl_eq, h.fderiv_eq]

/-- Integration by parts for the curl on an open set that contains the support of one factor. -/
theorem levelChart_curl_parts_on {W : Set E} (hW : IsOpen W) {f g : E → E}
    (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ W) : ∫ y in W, ⟪f y, curl g y⟫_ℝ = ∫ y in W, ⟪curl f y, g y⟫_ℝ := by
  obtain ⟨ζ, hζ1, hζs, hζ⟩ : ∃ ζ : E → ℝ, (∀ y ∈ tsupport g, ∀ᶠ z in 𝓝 y, ζ z = 1) ∧
      tsupport ζ ⊆ W ∧ ContDiff ℝ ∞ ζ := by
    obtain ⟨ζ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
      hW.isClosed_compl (isClosed_tsupport g) (disjoint_compl_left_iff_subset.2 hs)
    refine ⟨ζ, fun x hx => h1.filter_mono (nhds_le_nhdsSet hx), fun x hx => ?_,
      contMDiff_iff_contDiff.1 ζ.contMDiff⟩
    by_contra hxO
    exact (notMem_tsupport_iff_eventuallyEq.2
      ((h0.filter_mono (nhds_le_nhdsSet hxO)).mono fun z hz => hz)) hx
  have hF : ContDiff ℝ ∞ fun y => ζ y • f y := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport ζ
    · exact hζ.contDiffAt.smul (hf.contDiffAt (hW.mem_nhds (hζs hy)))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hy] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have hcz : ∀ y, y ∉ tsupport g → curl g y = 0 := by
    intro y hy
    rw [levelChart_curl_congr (notMem_tsupport_iff_eventuallyEq.1 hy), heatPot_curl_eq]
    simp
  have h1 := levelChart_curl_parts hF hg hc
  have e1 : ∀ y, ⟪ζ y • f y, curl g y⟫_ℝ = ⟪f y, curl g y⟫_ℝ := by
    intro y
    by_cases hy : y ∈ tsupport g
    · rw [(hζ1 y hy).self_of_nhds, one_smul]
    · rw [hcz y hy, inner_zero_right, inner_zero_right]
  have e2 : ∀ y, ⟪curl (fun y => ζ y • f y) y, g y⟫_ℝ = ⟪curl f y, g y⟫_ℝ := by
    intro y
    by_cases hy : y ∈ tsupport g
    · rw [levelChart_curl_congr (g := f) ((hζ1 y hy).mono fun z hz => by rw [hz, one_smul])]
    · rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_right, inner_zero_right]
  simp_rw [e1, e2] at h1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h1,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro y hy
    rw [image_eq_zero_of_notMem_tsupport fun h => hy (hs h), inner_zero_right]
  · intro y hy
    rw [hcz y fun h => hy (hs h), inner_zero_right]

end Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem levelChart_dens_inv (h : IsScaledChart p ℓ ρ A Φ G) :
    ContDiffOn ℝ ∞ (fun y => (dens G y)⁻¹) (ball 0 ρ) :=
  (chart_dens h).1.inv fun y hy => by have := ((chart_dens h).2 y hy).1; linarith

theorem levelChart_mat_smooth (h : IsScaledChart p ℓ ρ A Φ G) :
    ContDiffOn ℝ ∞ (mat G) (ball 0 ρ) :=
  (levelChart_dens_inv h).smul h.smooth_G

theorem levelChart_mat_symm (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (v w : E) : ⟪mat G y v, w⟫_ℝ = ⟪v, mat G y w⟫_ℝ := by
  simp only [mat, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
    h.symm y hy v w]

theorem levelChart_mat_injective (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    {v : E} (hv : mat G y v = 0) : v = 0 := by
  have h1 : G y v = 0 := by
    have h2 : (dens G y)⁻¹ ≠ 0 := inv_ne_zero (by have := ((chart_dens h).2 y hy).1; linarith)
    exact (smul_eq_zero.1 (show (dens G y)⁻¹ • G y v = 0 from hv)).resolve_left h2
  have h3 : ‖(G y - 1) v‖ ≤ 1 / 4 * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact h.small y hy)
  have h4 : (G y - 1) v = -v := by simp [h1]
  rw [h4, norm_neg] at h3
  exact norm_eq_zero.1 (by linarith [norm_nonneg v])

theorem levelChart_curl_smooth {W : Set E} (hW : IsOpen W) {v : E → E}
    (hv : ContDiffOn ℝ ∞ v W) : ContDiffOn ℝ ∞ (Flat.curl v) W :=
  Flat.levelChart_clm_smooth Flat.heatPot_curlL (Flat.levelChart_fderiv_smooth hW hv)

theorem levelChart_mat_mul_smooth (h : IsScaledChart p ℓ ρ A Φ G) {v : E → E}
    (hv : ContDiffOn ℝ ∞ v (ball 0 ρ)) : ContDiffOn ℝ ∞ (fun y => mat G y (v y)) (ball 0 ρ) :=
  (levelChart_mat_smooth h).clm_apply hv

theorem levelChart_chartCurl_smooth (h : IsScaledChart p ℓ ρ A Φ G) {v : E → E}
    (hv : ContDiffOn ℝ ∞ v (ball 0 ρ)) : ContDiffOn ℝ ∞ (chartCurl G v) (ball 0 ρ) :=
  levelChart_curl_smooth isOpen_ball (levelChart_mat_mul_smooth h hv)

section Weak

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

theorem levelChart_twoInner_continuous {u φ : VF M} (hu : IsSmooth u) (hφ : IsSmooth φ) :
    Continuous fun x => twoInner (rot u x) (rot φ x) := by
  have hskew : ∀ x v w, ⟪rot u x v, w⟫_ℝ = - ⟪v, rot u x w⟫_ℝ := fun x v w => by
    simp only [rot, _root_.sub_apply, inner_sub_left, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    ring
  have h1 : (fun x => twoInner (rot u x) (rot φ x))
      = fun x => ⟪codiff (rot u) x, φ x⟫_ℝ - divg (fun y => rot u y (φ y)) x := by
    funext x
    rw [volume_divg_endo (rot_smooth hu) hskew hφ x, twoInner]
    ring
  rw [h1]
  exact (ContMDiff.inner_bundle (E := fun x : M => TangentSpace (𝓡 3) x)
    (codiff_smooth (rot_smooth hu)) hφ).continuous.sub
      (divg_smooth (rot_smooth hu φ hφ)).continuous

theorem levelChart_rot_zero {φ : VF M} (hφ : IsSmooth φ) {x : M} (h : ∀ᶠ z in 𝓝 x, φ z = 0) :
    rot φ x = 0 := by
  have h0 : volume_DiffAt (0 : VF M) x := volume_diffAt_of_smooth (Sol M).zero_mem.1 x
  have h1 : nabla φ x = nabla (0 : VF M) x :=
    volume_nabla_congr (volume_diffAt_of_smooth hφ x) h0 (h.mono fun z hz => hz)
  have h2 : ContinuousLinearMap.adjoint (0 : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) = 0 :=
    LinearIsometryEquiv.map_zero _
  rw [rot, h1, volume_nabla_zero, h2, sub_zero]

/-- The weak form in the chart. -/
theorem levelChart_weak (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} (hu : IsSmooth u) {V : E → E}
    (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) (hs : tsupport V ⊆ ball 0 ρ) :
    ℓ ^ 2 * ∫ y in ball 0 ρ, ⟪mat G y (hat ℓ Φ G (codiff (rot u)) y), V y⟫_ℝ
      = ∫ y in ball 0 ρ, ⟪mat G y (chartCurl G (hat ℓ Φ G u) y), chartCurl G V y⟫_ℝ := by
  obtain ⟨hφ, hφ0, hφh, -⟩ := chart_push h hV hc hs
  set φ := push ℓ ρ Φ G V with hφdef
  have hℓ := h.scale_pos
  have hcod : IsSmooth (codiff (rot u)) := codiff_smooth (rot_smooth hu)
  have hskew : ∀ x v w, ⟪rot u x v, w⟫_ℝ = - ⟪v, rot u x w⟫_ℝ := fun x v w => by
    simp only [rot, _root_.sub_apply, inner_sub_left, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    ring
  have h1 := integral_codiff (rot_smooth hu) hskew hφ
  have hdens : ∀ y ∈ ball (0 : E) ρ, dens G y ≠ 0 := fun y hy => by
    have := ((chart_dens h).2 y hy).1
    linarith
  have hcl : IsClosed (Φ '' tsupport V) :=
    (hc.isCompact.image_of_continuousOn ((levelChart_continuousOn h).mono hs)).isClosed
  rw [chart_integral h (ContMDiff.inner_bundle (E := fun x : M => TangentSpace (𝓡 3) x)
      hcod hφ).continuous.measurable fun x hx => by
        rw [hφ0 x fun h2 => hx (image_mono hs h2), inner_zero_right],
    chart_integral h (levelChart_twoInner_continuous hu hφ).measurable fun x hx => by
        rw [levelChart_rot_zero hφ]
        · simp [twoInner]
        · filter_upwards [hcl.isOpen_compl.mem_nhds fun h2 => hx (image_mono hs h2)] with z hz
          exact hφ0 z hz] at h1
  have e1 : ∫ y in ball 0 ρ, ⟪codiff (rot u) (Φ y), φ (Φ y)⟫_ℝ * dens G y
      = ∫ y in ball 0 ρ, ℓ⁻¹ * ⟪mat G y (hat ℓ Φ G (codiff (rot u)) y), V y⟫_ℝ := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have := hdens y hy
    rw [chart_inner h _ _ hy, hφh y hy]
    field_simp
  have e2 : ∫ y in ball 0 ρ, twoInner (rot u (Φ y)) (rot φ (Φ y)) * dens G y
      = ∫ y in ball 0 ρ, ℓ⁻¹ ^ 3
        * ⟪mat G y (chartCurl G (hat ℓ Φ G u) y), chartCurl G V y⟫_ℝ := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have := hdens y hy
    have h2 : chartCurl G (hat ℓ Φ G φ) y = chartCurl G V y := by
      refine Flat.levelChart_curl_congr ?_
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [hφh z hz]
    rw [chart_twoInner h hu hφ hy, h2]
    field_simp
  rw [e1, e2, integral_const_mul, integral_const_mul] at h1
  field_simp at h1
  linarith

/-- The operator `d* d` in the chart. -/
theorem levelChart_hat_op (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} (hu : IsSmooth u) {y₀ : E}
    (hy₀ : y₀ ∈ ball 0 ρ) : ℓ ^ 2 • hat ℓ Φ G (codiff (rot u)) y₀
      = Flat.curl (fun z => mat G z (chartCurl G (hat ℓ Φ G u) z)) y₀ := by
  have hcod : IsSmooth (codiff (rot u)) := codiff_smooth (rot_smooth hu)
  set F : E → E := fun z => mat G z (chartCurl G (hat ℓ Φ G u) z) with hF
  have hFs : ContDiffOn ℝ ∞ F (ball 0 ρ) :=
    levelChart_mat_mul_smooth h (levelChart_chartCurl_smooth h (chart_hat_smooth h hu))
  set X : E → E := fun y => ℓ ^ 2 • hat ℓ Φ G (codiff (rot u)) y - Flat.curl F y with hX
  have hXs : ContDiffOn ℝ ∞ X (ball 0 ρ) :=
    ((chart_hat_smooth h hcod).const_smul (ℓ ^ 2)).sub (levelChart_curl_smooth isOpen_ball hFs)
  set Z : E → E := fun y => mat G y (X y) with hZ
  have hZs : ContDiffOn ℝ ∞ Z (ball 0 ρ) := levelChart_mat_mul_smooth h hXs
  have weak : ∀ V : E → E, ContDiff ℝ ∞ V → HasCompactSupport V → tsupport V ⊆ ball 0 ρ →
      ∫ y in ball 0 ρ, ⟪Z y, V y⟫_ℝ = 0 := by
    intro V hV hc hs
    have h1 := levelChart_weak h hu hV hc hs
    obtain ⟨hP, hPs⟩ := Flat.levelChart_mul_mem isOpen_ball hs
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (levelChart_mat_smooth h) ⟨hV, subset_rfl⟩
    have h2 := Flat.levelChart_curl_parts_on isOpen_ball hFs hP
      (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hPs) (hPs.trans hs)
    have h3 : ∫ y in ball 0 ρ, ⟪F y, chartCurl G V y⟫_ℝ
        = ∫ y in ball 0 ρ, ⟪mat G y (Flat.curl F y), V y⟫_ℝ := by
      refine Eq.trans h2 (setIntegral_congr_fun measurableSet_ball fun y hy => ?_)
      exact (levelChart_mat_symm h hy _ _).symm
    have hint : ∀ {W : E → E}, ContDiffOn ℝ ∞ W (ball 0 ρ) →
        IntegrableOn (fun y => ⟪mat G y (W y), V y⟫_ℝ) (ball 0 ρ) := by
      intro W hW
      obtain ⟨hI, hIs⟩ := Flat.levelChart_mul_mem isOpen_ball hs (innerSL ℝ)
        (levelChart_mat_mul_smooth h hW) ⟨hV, subset_rfl⟩
      exact (hI.continuous.integrable_of_hasCompactSupport
        (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hIs)).integrableOn
    rw [h3] at h1
    have h4 : ∀ y, ⟪Z y, V y⟫_ℝ = ℓ ^ 2 * ⟪mat G y (hat ℓ Φ G (codiff (rot u)) y), V y⟫_ℝ
        - ⟪mat G y (Flat.curl F y), V y⟫_ℝ := by
      intro y
      simp only [hZ, hX, map_sub, map_smul, inner_sub_left, real_inner_smul_left]
    simp_rw [h4]
    rw [integral_sub ((hint (chart_hat_smooth h hcod)).const_mul _)
      (hint (levelChart_curl_smooth isOpen_ball hFs)), integral_const_mul, h1, sub_self]
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_ball y₀ hy₀
  let ζ : ContDiffBump y₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hζs : tsupport ζ ⊆ ball (0 : E) ρ := by
    rw [ζ.tsupport_eq]
    exact (closedBall_subset_ball (by change r / 2 < r; linarith)).trans hrs
  have hζK : IsCompact (tsupport ζ) := ζ.hasCompactSupport
  obtain ⟨hV1, hV1s⟩ := Flat.levelChart_mul_mem isOpen_ball hζs
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip hZs
    (g := (ζ : E → ℝ)) ⟨ζ.contDiff, subset_rfl⟩
  set V : E → E := fun y => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip (Z y) (ζ y)
    with hVdef
  have hVe : ∀ y, V y = ζ y • Z y := fun y => rfl
  have hVc : HasCompactSupport V := hζK.of_isClosed_subset (isClosed_tsupport _) hV1s
  have hsub : tsupport (fun y => ζ y • V y) ⊆ tsupport V := by
    refine closure_mono fun y hy h0 => hy ?_
    change V y = 0 at h0
    simp [h0]
  have h5 := weak (fun y => ζ y • V y) (ζ.contDiff.smul hV1)
    (hVc.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans (hV1s.trans hζs))
  have h6 : ∀ y, ⟪Z y, ζ y • V y⟫_ℝ = ‖V y‖ ^ 2 := by
    intro y
    rw [← real_inner_self_eq_norm_sq, hVe, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left]
  simp_rw [h6] at h5
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hy (hζs (hV1s h)), norm_zero]; norm_num] at h5
  have hcont : Continuous fun y => ‖V y‖ ^ 2 := hV1.continuous.norm.pow 2
  have h7 := (integral_eq_zero_iff_of_nonneg (fun y => by positivity)
    (hcont.integrable_of_hasCompactSupport (hVc.mono fun y hy h0 => hy (by simp [h0])))).1 h5
  have h8 : V y₀ = 0 := by
    have h9 := congrFun ((hcont.ae_eq_iff_eq volume continuous_zero).1 h7) y₀
    simpa using h9
  rw [hVe, ζ.one_of_mem_closedBall (mem_closedBall_self ζ.rIn_pos.le), one_smul] at h8
  exact sub_eq_zero.1 (levelChart_mat_injective h hy₀ h8)

end Weak

end ClosedNS
