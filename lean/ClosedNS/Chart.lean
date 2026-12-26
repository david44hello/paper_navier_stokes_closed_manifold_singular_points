-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Smooth
public import ClosedNS.Chart.Linear
public import ClosedNS.Chart.Dist
public import ClosedNS.Chart.Metric

/-!
# Charts about every point at the diffusion scale

A chart about `p` at scale `ℓ` in which the metric, divided by `ℓ²`, is close to the flat
one, with bounds that do not depend on `p`. Vector fields in such a chart are described by the
field `hat`, which includes the volume density, so that solenoidal fields stay solenoidal.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- The cross product of two vectors in three-space. -/
def cross (v w : E) : E :=
  !₂[v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

/-- The volume density `√(det G)` of a metric matrix. -/
def dens (G : E → E →L[ℝ] E) (y : E) : ℝ := √(LinearMap.det (G y : E →ₗ[ℝ] E))

/-- The metric matrix divided by the volume density. -/
def mat (G : E → E →L[ℝ] E) (y : E) : E →L[ℝ] E := (dens G y)⁻¹ • G y

/-- `Φ` is a chart about `p` at scale `ℓ`, on the ball of radius `ρ`. In this chart the metric
is `ℓ² G`, where `G` is close to the identity with constants `A` that measure the curvature. -/
structure IsScaledChart (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) : Prop where
  scale_pos : 0 < ℓ
  radius_pos : 0 < ρ
  const_pos : 0 < A
  center : Φ 0 = p
  injOn : InjOn Φ (ball 0 ρ)
  smooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ (ball 0 ρ)
  isOpen_image : ∀ s ⊆ ball 0 ρ, IsOpen s → IsOpen (Φ '' s)
  invertible : ∀ y ∈ ball 0 ρ, (mfderiv (𝓡 3) (𝓡 3) Φ y).IsInvertible
  metric : ∀ y ∈ ball 0 ρ, ∀ v w : E,
    ⟪mfderiv (𝓡 3) (𝓡 3) Φ y v, mfderiv (𝓡 3) (𝓡 3) Φ y w⟫_ℝ = ℓ ^ 2 * ⟪G y v, w⟫_ℝ
  symm : ∀ y ∈ ball 0 ρ, ∀ v w : E, ⟪G y v, w⟫_ℝ = ⟪v, G y w⟫_ℝ
  smooth_G : ContDiffOn ℝ ∞ G (ball 0 ρ)
  close : ∀ y ∈ ball 0 ρ, ‖G y - 1‖ ≤ A * ℓ * ‖y‖
  small : ∀ y ∈ ball 0 ρ, ‖G y - 1‖ ≤ 1 / 4
  deriv_one : ∀ y ∈ ball 0 ρ, ‖fderiv ℝ G y‖ ≤ A * ℓ
  deriv_two : ∀ y ∈ ball 0 ρ, ‖iteratedFDeriv ℝ 2 G y‖ ≤ A * ℓ ^ 2
  dist_le : ∀ y ∈ ball 0 ρ, riemannianEDist (𝓡 3) p (Φ y) ≤ ENNReal.ofReal (2 * ℓ * ‖y‖)
  mem_image : ∀ (x : M) (r : ℝ), 0 < r → r ≤ ρ →
    riemannianEDist (𝓡 3) p x < ENNReal.ofReal (ℓ * r / 2) → x ∈ Φ '' ball 0 r

omit [IsManifold (𝓡 3) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)] in
/-- A chart stays a chart on a smaller ball and with a larger constant. -/
theorem chart_mono {p : M} {ℓ ρ ρ' A A' : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}
    (h : IsScaledChart p ℓ ρ A Φ G) (hρ : 0 < ρ') (hρ' : ρ' ≤ ρ) (hA : A ≤ A') :
    IsScaledChart p ℓ ρ' A' Φ G := by
  have hs : ball (0 : E) ρ' ⊆ ball 0 ρ := ball_subset_ball hρ'
  have hℓ := h.scale_pos
  exact
    { scale_pos := hℓ
      radius_pos := hρ
      const_pos := h.const_pos.trans_le hA
      center := h.center
      injOn := h.injOn.mono hs
      smooth := h.smooth.mono hs
      isOpen_image := fun s hsub => h.isOpen_image s (hsub.trans hs)
      invertible := fun y hy => h.invertible y (hs hy)
      metric := fun y hy => h.metric y (hs hy)
      symm := fun y hy => h.symm y (hs hy)
      smooth_G := h.smooth_G.mono hs
      close := fun y hy => (h.close y (hs hy)).trans (by gcongr)
      small := fun y hy => h.small y (hs hy)
      deriv_one := fun y hy => (h.deriv_one y (hs hy)).trans (by gcongr)
      deriv_two := fun y hy => (h.deriv_two y (hs hy)).trans (by gcongr)
      dist_le := fun y hy => h.dist_le y (hs hy)
      mem_image := fun x r hr hrρ => h.mem_image x r hr (hrρ.trans hρ') }

/-- Charts at every scale about all points near a given point, with one constant. -/
theorem chart_exists_near [T2Space M] (x₀ : M) : ∃ r₀ A : ℝ, 0 < r₀ ∧ 0 < A ∧ ∃ V ∈ 𝓝 x₀,
    ∀ p ∈ V, ∀ ℓ : ℝ, 0 < ℓ → ∃ Φ G, IsScaledChart p ℓ (r₀ / ℓ) A Φ G := by
  set φ := extChartAt (𝓡 3) x₀ with hφ
  have hT : IsOpen φ.target := volume_target_open x₀
  have hS : IsOpen φ.source := volume_source_open x₀
  have hx₀ : x₀ ∈ φ.source := mem_extChartAt_source x₀
  obtain ⟨ε, hε, hεT⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hT.mem_nhds (φ.map_source hx₀))
  have hK : IsCompact (closedBall (φ x₀) ε) := isCompact_closedBall _ _
  -- the bounds for the metric matrix on a compact ball
  set g := chart_metric x₀ with hgdef
  have hg : ContDiffOn ℝ ∞ g φ.target := chart_metric_smooth x₀
  obtain ⟨B, hB, hB₁, hB₂⟩ := chart_deriv_bounds hT hg hK hεT
  obtain ⟨c, hc, hcg⟩ := chart_lower hK (hg.continuousOn.mono hεT)
    fun z hz v hv => chart_metric_pos x₀ (hεT hz) hv
  set Λ : ℝ := (√c)⁻¹ with hΛdef
  have hΛ : 0 < Λ := by positivity
  set A : ℝ := Λ ^ 3 * B + Λ ^ 4 * B + 1 with hAdef
  have hA : 0 < A := by positivity
  have hA3 : Λ ^ 3 * B ≤ A := by
    have : 0 ≤ Λ ^ 4 * B := by positivity
    linarith
  have hA4 : Λ ^ 4 * B ≤ A := by
    have : 0 ≤ Λ ^ 3 * B := by positivity
    linarith
  set r₀ : ℝ := min (ε / 2 / Λ) (1 / 4 / A) with hr₀def
  have hr₀ : 0 < r₀ := by positivity
  have hr1 : Λ * r₀ ≤ ε / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hΛ).1 (min_le_left _ _)
  have hr2 : A * r₀ ≤ 1 / 4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).1 (min_le_right _ _)
  refine ⟨r₀, A, hr₀, hA, φ.source ∩ φ ⁻¹' ball (φ x₀) (ε / 2), ?_, ?_⟩
  · exact inter_mem (hS.mem_nhds hx₀) ((continuousAt_extChartAt x₀).preimage_mem_nhds
      (ball_mem_nhds _ (half_pos hε)))
  rintro p ⟨hp, hpε⟩ ℓ hℓ
  obtain ⟨L, hL⟩ := chart_exists_linear x₀ (φ.map_source hp)
  have hLn : ‖(L : E →L[ℝ] E)‖ ≤ Λ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hΛ.le fun v => ?_
    have h1 := hcg (φ p) (ball_subset_closedBall (ball_subset_ball (by linarith) hpε)) (L v)
    rw [hL, real_inner_self_eq_norm_sq] at h1
    have h2 : √c * ‖L v‖ ≤ ‖v‖ := by
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
      rwa [mul_pow, Real.sq_sqrt hc.le]
    rw [hΛdef, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact h2
  -- the affine coordinates stay in the compact ball
  have hball : ∀ y ∈ ball (0 : E) (r₀ / ℓ), φ p + ℓ • L y ∈ closedBall (φ x₀) ε := by
    intro y hy
    have hy1 : ‖y‖ * ℓ < r₀ := (lt_div_iff₀ hℓ).1 (mem_ball_zero_iff.1 hy)
    have h1 : ‖ℓ • L y‖ ≤ ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hℓ.le]
      calc ℓ * ‖L y‖ ≤ ℓ * (Λ * ‖y‖) := by
            gcongr
            exact (L : E →L[ℝ] E).le_of_opNorm_le hLn y
        _ = Λ * (‖y‖ * ℓ) := by ring
        _ ≤ Λ * r₀ := by gcongr
        _ ≤ ε / 2 := hr1
    have h2 : ‖φ p - φ x₀‖ < ε / 2 := mem_ball_iff_norm.1 hpε
    rw [mem_closedBall_iff_norm]
    calc ‖φ p + ℓ • L y - φ x₀‖ = ‖(φ p - φ x₀) + ℓ • L y‖ := by congr 1; abel
      _ ≤ ‖φ p - φ x₀‖ + ‖ℓ • L y‖ := norm_add_le _ _
      _ ≤ ε := by linarith
  have hin : ∀ y ∈ ball (0 : E) (r₀ / ℓ), φ p + ℓ • L y ∈ φ.target := fun y hy =>
    hεT (hball y hy)
  have hG0 : chart_G g (φ p) ℓ L 0 = 1 := by
    refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
    rw [chart_G_inner]
    simpa using hL v w
  obtain ⟨hG, hG1, hG2, hG3⟩ := chart_G_bounds hT hg (L := L) hℓ hB hin
    (fun y hy => hB₁ _ (hball y hy)) (fun y hy => hB₂ _ (hball y hy)) hLn hG0
  have hclose : ∀ y ∈ ball (0 : E) (r₀ / ℓ), ‖chart_G g (φ p) ℓ L y - 1‖ ≤ A * ℓ * ‖y‖ :=
    fun y hy => (hG3 y hy).trans (by gcongr)
  have hsmall : ∀ y ∈ ball (0 : E) (r₀ / ℓ), ‖chart_G g (φ p) ℓ L y - 1‖ ≤ 1 / 4 := by
    intro y hy
    have hy1 : ‖y‖ * ℓ < r₀ := (lt_div_iff₀ hℓ).1 (mem_ball_zero_iff.1 hy)
    calc _ ≤ A * ℓ * ‖y‖ := hclose y hy
      _ = A * (‖y‖ * ℓ) := by ring
      _ ≤ A * r₀ := by gcongr
      _ ≤ 1 / 4 := hr2
  -- the chart and its inverse
  set Φ : E → M := fun y => φ.symm (φ p + ℓ • L y) with hΦdef
  set Ψ : M → E := fun q => L.symm (ℓ⁻¹ • (φ q - φ p)) with hΨdef
  have haff : ∀ y, HasFDerivAt (fun y => φ p + ℓ • L y) (ℓ • (L : E →L[ℝ] E)) y := fun y =>
    (ℓ • (L : E →L[ℝ] E)).hasFDerivAt.const_add (φ p)
  have haffs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y => φ p + ℓ • L y := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_const.add (ℓ • (L : E →L[ℝ] E)).contDiff
  have hΦs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ (ball 0 (r₀ / ℓ)) :=
    (volume_psi_smooth x₀).comp haffs.contMDiffOn hin
  have hΨs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ φ.source := by
    have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ fun z : E => L.symm (ℓ⁻¹ • (z - φ p)) := by
      rw [contMDiff_iff_contDiff]
      exact L.symm.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ℓ⁻¹)
    exact h1.comp_contMDiffOn fun q hq => (contMDiffAt_extChartAt' (I := 𝓡 3) (x := x₀)
      (by rwa [hφ, extChartAt_source] at hq)).contMDiffWithinAt
  have hΦW : ∀ y ∈ ball (0 : E) (r₀ / ℓ), Φ y ∈ φ.source := fun y hy => φ.map_target (hin y hy)
  have hleft : ∀ y ∈ ball (0 : E) (r₀ / ℓ), Ψ (Φ y) = y := by
    intro y hy
    simp only [hΨdef, hΦdef]
    rw [φ.right_inv (hin y hy), add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul,
      L.symm_apply_apply]
  have hright : ∀ q ∈ φ.source, Φ (Ψ q) = q := by
    intro q hq
    simp only [hΨdef, hΦdef]
    rw [L.apply_symm_apply, smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul, add_sub_cancel,
      φ.left_inv hq]
  have hopen : ∀ s ⊆ ball (0 : E) (r₀ / ℓ), IsOpen s → IsOpen (Φ '' s) := by
    intro s hs hso
    have h1 : Φ '' s = φ.source ∩ Ψ ⁻¹' s := by
      ext q
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hΦW y (hs hy), by rw [mem_preimage, hleft y (hs hy)]; exact hy⟩
      · rintro ⟨hq, hqs⟩
        exact ⟨Ψ q, hqs, hright q hq⟩
    rw [h1]
    exact hΨs.continuousOn.isOpen_inter_preimage hS hso
  -- the derivative of the chart
  have hder : ∀ y ∈ ball (0 : E) (r₀ / ℓ), mfderiv (𝓡 3) (𝓡 3) Φ y
      = (volume_D x₀ (φ p + ℓ • L y)) ∘L (ℓ • (L : E →L[ℝ] E)) := by
    intro y hy
    have h1 := mfderiv_comp y (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3)
      (g := volume_psi x₀) (f := fun y => φ p + ℓ • L y)
      ((volume_psi_smoothAt x₀ (hin y hy)).mdifferentiableAt (by simp))
      (haffs.mdifferentiable (by simp) y)
    rw [(haff y).hasMFDerivAt.mfderiv] at h1
    exact h1
  have hinv : ∀ y ∈ ball (0 : E) (r₀ / ℓ), (mfderiv (𝓡 3) (𝓡 3) Φ y).IsInvertible := by
    intro y hy
    rw [hder y hy]
    exact (volume_D_invertible x₀ (hin y hy)).comp (chart_smul_invertible L hℓ.ne')
  have hmetric : ∀ y ∈ ball (0 : E) (r₀ / ℓ), ∀ v w : E,
      ⟪mfderiv (𝓡 3) (𝓡 3) Φ y v, mfderiv (𝓡 3) (𝓡 3) Φ y w⟫_ℝ
        = ℓ ^ 2 * ⟪chart_G g (φ p) ℓ L y v, w⟫_ℝ := by
    intro y hy v w
    rw [hder y hy, chart_G_inner]
    change ⟪volume_D x₀ (φ p + ℓ • L y) (ℓ • L v), volume_D x₀ (φ p + ℓ • L y) (ℓ • L w)⟫_ℝ = _
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, hgdef,
      chart_metric_inner, ← mul_assoc, ← sq]
    rfl
  have hsymm : ∀ y v w : E, ⟪chart_G g (φ p) ℓ L y v, w⟫_ℝ = ⟪v, chart_G g (φ p) ℓ L y w⟫_ℝ := by
    intro y v w
    calc _ = ⟪volume_D x₀ (φ p + ℓ • L y) (L v), volume_D x₀ (φ p + ℓ • L y) (L w)⟫_ℝ := by
          rw [chart_G_inner, hgdef, chart_metric_inner]
          rfl
      _ = ⟪volume_D x₀ (φ p + ℓ • L y) (L w), volume_D x₀ (φ p + ℓ • L y) (L v)⟫_ℝ :=
          real_inner_comm _ _
      _ = ⟪chart_G g (φ p) ℓ L y w, v⟫_ℝ := by
          rw [chart_G_inner, hgdef, chart_metric_inner]
          rfl
      _ = _ := real_inner_comm _ _
  have hcenter : Φ 0 = p := by
    simp only [hΦdef, map_zero, smul_zero, add_zero]
    exact φ.left_inv hp
  refine ⟨Φ, chart_G g (φ p) ℓ L, ?_⟩
  exact
    { scale_pos := hℓ
      radius_pos := by positivity
      const_pos := hA
      center := hcenter
      injOn := fun y hy z hz h => by rw [← hleft y hy, ← hleft z hz, h]
      smooth := hΦs
      isOpen_image := hopen
      invertible := hinv
      metric := hmetric
      symm := fun y _ => hsymm y
      smooth_G := hG
      close := hclose
      small := hsmall
      deriv_one := fun y hy => (hG1 y hy).trans (by gcongr)
      deriv_two := fun y hy => (hG2 y hy).trans (by gcongr)
      dist_le := fun y hy => by
        rw [← hcenter]
        exact chart_dist_le hℓ hΦs hmetric hsmall hy
      mem_image := fun x r hr hrρ hx => by
        rw [← hcenter] at hx
        exact chart_mem_image hℓ hΦs hΨs hS hΦW hleft hopen hinv hmetric hsmall hr hrρ hx }

/-- Charts at every scale about every point of a closed manifold, with one constant. -/
theorem exists_scaledChart [CompactSpace M] [T2Space M] : ∃ r₀ A : ℝ, 0 < r₀ ∧ 0 < A ∧
    ∀ (p : M) (ℓ : ℝ), 0 < ℓ → ℓ ≤ 1 → ∃ Φ G, IsScaledChart p ℓ (r₀ / ℓ) A Φ G := by
  suffices h : ∃ r₀ A : ℝ, 0 < r₀ ∧ 0 < A ∧ ∀ p ∈ (univ : Set M), ∀ ℓ : ℝ, 0 < ℓ →
      ∃ Φ G, IsScaledChart p ℓ (r₀ / ℓ) A Φ G by
    obtain ⟨r₀, A, hr₀, hA, h⟩ := h
    exact ⟨r₀, A, hr₀, hA, fun p ℓ hℓ _ => h p (mem_univ p) ℓ hℓ⟩
  refine isCompact_univ.induction_on (p := fun s : Set M => ∃ r₀ A : ℝ, 0 < r₀ ∧ 0 < A ∧
    ∀ p ∈ s, ∀ ℓ : ℝ, 0 < ℓ → ∃ Φ G, IsScaledChart p ℓ (r₀ / ℓ) A Φ G) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, one_pos, one_pos, fun p hp => hp.elim⟩
  · rintro s t hst ⟨r₀, A, hr₀, hA, h⟩
    exact ⟨r₀, A, hr₀, hA, fun p hp => h p (hst hp)⟩
  · rintro s t ⟨r₁, A₁, hr₁, hA₁, h₁⟩ ⟨r₂, A₂, hr₂, hA₂, h₂⟩
    refine ⟨min r₁ r₂, max A₁ A₂, lt_min hr₁ hr₂, lt_max_of_lt_left hA₁, ?_⟩
    rintro p (hp | hp) ℓ hℓ
    · obtain ⟨Φ, G, h⟩ := h₁ p hp ℓ hℓ
      exact ⟨Φ, G, chart_mono h (div_pos (lt_min hr₁ hr₂) hℓ)
        (div_le_div_of_nonneg_right (min_le_left _ _) hℓ.le) (le_max_left _ _)⟩
    · obtain ⟨Φ, G, h⟩ := h₂ p hp ℓ hℓ
      exact ⟨Φ, G, chart_mono h (div_pos (lt_min hr₁ hr₂) hℓ)
        (div_le_div_of_nonneg_right (min_le_right _ _) hℓ.le) (le_max_right _ _)⟩
  · intro x₀ _
    obtain ⟨r₀, A, hr₀, hA, V, hV, h⟩ := chart_exists_near x₀
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, r₀, A, hr₀, hA, h⟩

end ClosedNS
