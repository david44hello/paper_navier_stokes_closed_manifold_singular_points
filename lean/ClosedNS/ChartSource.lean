-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Model
public import ClosedNS.Flat.Pieces
public import ClosedNS.Flat.Response
public import ClosedNS.ChartSource.Bound
public import ClosedNS.ChartSource.Parts
public import ClosedNS.ChartSource.Tau

/-!
# Sources in a chart

A source in a ball of the chart as an element of `V`, and the source of the equation linearized
about a solenoidal test field with support in the ball, as a map from `V` to `L^{3/2}` of the ball.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M]

variable [CompactSpace M] [T2Space M]

/-- The source `- (curl a × v + curl v × a)` in the chart, with the metric, minus the gradient of
`a · v`. In flat space it is `- (a · ∇ v + v · ∇ a)`. -/
def linSource (G : E → E →L[ℝ] E) (a v : E → E) (y : E) : E :=
  - ((dens G y)⁻¹ • (cross (chartCurl G a y) (v y) + cross (chartCurl G v y) (a y)))
    - WithLp.toLp 2 fun i => fderiv ℝ (fun z => ⟪a z, v z⟫_ℝ) y (Flat.ee i)

/-- `τ f` represents the source `f` in the ball of radius `R` of the chart. -/
def IsTau (𝓜 : EnergyModel M) (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (R : ℝ)
    (τ : Flat.L32 →L[ℝ] 𝓜.V) : Prop :=
  ∀ (f : Flat.L32) (φ : Sol M),
    ⟪τ f, 𝓜.toV φ⟫_ℝ = ∫ y in ball 0 R, ⟪f y, hat ℓ Φ G φ.1 y⟫_ℝ

/-- `Θ v` is the source linearized about `a`, for the field `v` seen in the chart. -/
def IsTheta (𝓜 : EnergyModel M) (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (a : E → E)
    (Θ : 𝓜.V →L[ℝ] Flat.L32) : Prop :=
  ∀ u : Sol M, ⇑(Θ (𝓜.toV u)) =ᵐ[volume] linSource G a (hat ℓ Φ G u.1)

variable (𝓜 : EnergyModel M) {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V}

theorem exists_tau (hS : IsHeat 𝓜 S D) : ∃ C : ℝ, 0 < C ∧ ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M)
    (G : E → E →L[ℝ] E) (R : ℝ), IsScaledChart p ℓ ρ A Φ G → 0 < R → R ≤ ρ →
    ∃ τ : Flat.L32 →L[ℝ] 𝓜.V, IsTau 𝓜 ℓ Φ G R τ ∧
      ∀ t, 0 < t → ∀ f, ‖ℓ ^ 2 • D (ℓ ^ 2 * t) (τ f)‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖f‖ :=
  chartSource_exists_tau 𝓜 hS

section Source

variable {p : M} {ℓ ρ A R : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E} {a v : E → E} {y : E}

/-- The source written with the gradient of the inner product. -/
theorem chartSource_lin_eq (G : E → E →L[ℝ] E) (a v : E → E) (y : E) : linSource G a v y
    = - ((dens G y)⁻¹ • (cross (chartCurl G a y) (v y) + cross (chartCurl G v y) (a y)))
      - Flat.heatPot_gradS (fun z => ⟪a z, v z⟫_ℝ) y := rfl

theorem chartSource_lin_L (h : IsScaledChart p ℓ ρ A Φ G) (hy : y ∈ ball 0 ρ)
    (ha : DifferentiableAt ℝ a y) (hv : DifferentiableAt ℝ v y) :
    linSource G a v y = chartSource_L G a y (fderiv ℝ v y) (v y) := by
  rw [chartSource_lin_eq, chartSource_L, chartSource_curl_eq h hy hv, chartSource_grad_eq ha hv]

theorem chartSource_curl_zero (G : E → E →L[ℝ] E) (hv : v =ᶠ[𝓝 y] 0) : chartCurl G v y = 0 := by
  have h1 : (fun z => mat G z (v z)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hv] with z hz
    rw [hz, Pi.zero_apply, map_zero]
  rw [chartCurl, Flat.heatPot_curl_eq, h1.fderiv_eq, fderiv_const_apply, map_zero]

theorem chartSource_cross_zero (w : E) : cross 0 w = 0 ∧ cross w 0 = 0 := by
  constructor
  · rw [← levelSource_cross_apply, map_zero, _root_.zero_apply]
  · rw [← levelSource_cross_apply, map_zero]

/-- The source is zero where one of the two fields is zero near the point. -/
theorem chartSource_lin_zero (G : E → E →L[ℝ] E) (h : a =ᶠ[𝓝 y] 0 ∨ v =ᶠ[𝓝 y] 0) :
    linSource G a v y = 0 := by
  have h1 : (fun z => ⟪a z, v z⟫_ℝ) =ᶠ[𝓝 y] fun _ => 0 := by
    rcases h with h | h <;> filter_upwards [h] with z hz <;> simp [hz]
  rw [chartSource_lin_eq, Flat.heatPot_gradS_eq, h1.fderiv_eq, fderiv_const_apply, map_zero,
    sub_zero]
  rcases h with h | h <;>
    simp [chartSource_curl_zero G h, h.eq_of_nhds, chartSource_cross_zero]

theorem chartSource_near_zero (hy : y ∉ tsupport a) : a =ᶠ[𝓝 y] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 hy

theorem chartSource_inner_smooth {W : Set E} (ha : ContDiffOn ℝ ∞ a W) (hv : ContDiffOn ℝ ∞ v W) :
    ContDiffOn ℝ ∞ (fun z => ⟪a z, v z⟫_ℝ) W := ha.inner ℝ hv

theorem chartSource_gradS_smooth {W : Set E} (hW : IsOpen W) {g : E → ℝ}
    (hg : ContDiffOn ℝ ∞ g W) : ContDiffOn ℝ ∞ (Flat.heatPot_gradS g) W :=
  Flat.heatPot_gradL.contDiff.comp_contDiffOn (hg.fderiv_of_isOpen hW (by simp))

theorem chartSource_lin_smooth (h : IsScaledChart p ℓ ρ A Φ G) (ha : ContDiffOn ℝ ∞ a (ball 0 ρ))
    (hv : ContDiffOn ℝ ∞ v (ball 0 ρ)) : ContDiffOn ℝ ∞ (linSource G a v) (ball 0 ρ) := by
  have h1 : ∀ {b w : E → E}, ContDiffOn ℝ ∞ b (ball 0 ρ) → ContDiffOn ℝ ∞ w (ball 0 ρ) →
      ContDiffOn ℝ ∞ (fun y => cross (chartCurl G b y) (w y)) (ball 0 ρ) := fun hb hw =>
    (levelSource_cross.contDiff.comp_contDiffOn (levelChart_chartCurl_smooth h hb)).clm_apply hw
  exact (((levelChart_dens_inv h).smul ((h1 ha hv).add (h1 hv ha))).neg).sub
    (chartSource_gradS_smooth isOpen_ball (chartSource_inner_smooth ha hv))

/-- The source is measurable and zero outside the ball. -/
theorem chartSource_lin_meas (h : IsScaledChart p ℓ ρ A Φ G) (hR : R ≤ ρ)
    (ha : Flat.IsTestField (ball 0 R) a) (hv : ContDiffOn ℝ ∞ v (ball 0 ρ)) :
    ContDiff ℝ ∞ (linSource G a v) ∧ Function.support (linSource G a v) ⊆ ball 0 R := by
  have h0 : ∀ y, y ∉ tsupport a → linSource G a v y = 0 := fun y hy =>
    chartSource_lin_zero G (.inl (chartSource_near_zero hy))
  exact ⟨levelSource_contDiff_of isOpen_ball (isClosed_tsupport a)
    (ha.support.trans (ball_subset_ball hR)) (chartSource_lin_smooth h ha.smooth.contDiffOn hv) h0,
    fun y hy => ha.support (by_contra fun h1 => hy (h0 y h1))⟩

/-- The source is linear in the second field. -/
theorem chartSource_lin_linear (h : IsScaledChart p ℓ ρ A Φ G) (hR : R ≤ ρ)
    (ha : Flat.IsTestField (ball 0 R) a) {u w : VF M} (hu : IsSmooth u) (hw : IsSmooth w) (r : ℝ) :
    linSource G a (hat ℓ Φ G (u + w))
        = linSource G a (hat ℓ Φ G u) + linSource G a (hat ℓ Φ G w) ∧
      linSource G a (hat ℓ Φ G (r • u)) = r • linSource G a (hat ℓ Φ G u) := by
  have hd : ∀ {u : VF M}, IsSmooth u → ∀ y ∈ ball (0 : E) ρ,
      DifferentiableAt ℝ (hat ℓ Φ G u) y := fun hu y hy =>
    ((chart_hat_smooth h hu).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have e1 : hat ℓ Φ G (u + w) = hat ℓ Φ G u + hat ℓ Φ G w :=
    funext fun y => chartSource_hat_add ℓ Φ G u w y
  have e2 : hat ℓ Φ G (r • u) = r • hat ℓ Φ G u :=
    funext fun y => chartSource_hat_smul ℓ Φ G r u y
  rw [e1, e2]
  constructor <;> funext y <;> by_cases hy : y ∈ tsupport a
  · have hyρ : y ∈ ball (0 : E) ρ := ball_subset_ball hR (ha.support hy)
    have hay : DifferentiableAt ℝ a y := ha.smooth.differentiable (by simp) y
    rw [Pi.add_apply, chartSource_lin_L h hyρ hay ((hd hu y hyρ).add (hd hw y hyρ)),
      chartSource_lin_L h hyρ hay (hd hu y hyρ), chartSource_lin_L h hyρ hay (hd hw y hyρ),
      fderiv_add (hd hu y hyρ) (hd hw y hyρ), Pi.add_apply, chartSource_L_add]
  · have h1 := fun v => chartSource_lin_zero (v := v) G (.inl (chartSource_near_zero hy))
    rw [Pi.add_apply, h1, h1, h1, add_zero]
  · have hyρ : y ∈ ball (0 : E) ρ := ball_subset_ball hR (ha.support hy)
    have hay : DifferentiableAt ℝ a y := ha.smooth.differentiable (by simp) y
    rw [Pi.smul_apply, chartSource_lin_L h hyρ hay ((hd hu y hyρ).const_smul r),
      chartSource_lin_L h hyρ hay (hd hu y hyρ),
      fderiv_const_smul (hd hu y hyρ), Pi.smul_apply, chartSource_L_smul]
  · have h1 := fun v => chartSource_lin_zero (v := v) G (.inl (chartSource_near_zero hy))
    rw [Pi.smul_apply, h1, h1, smul_zero]

end Source

theorem exists_theta : ∃ C : ℝ, 0 < C ∧ ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M)
    (G : E → E →L[ℝ] E) (R : ℝ), IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → 0 < R → R ≤ ρ →
    A * ℓ * R ≤ 1 → ∀ a : E → E, Flat.IsTestField (ball 0 R) a →
    ∃ Θ : 𝓜.V →L[ℝ] Flat.L32, IsTheta 𝓜 ℓ Φ G a Θ ∧ ‖Θ‖ ≤ C * (Flat.gradNorm a).toReal ∧
      (∀ v, Flat.VanishesOff (ball 0 R) (Θ v)) ∧
      ∀ s : Set M, Disjoint s (Φ '' ball 0 R) → ∀ v ∈ 𝓜.suppIn s, Θ v = 0 := by
  obtain ⟨C, hC, hb⟩ := chartSource_source_norm (M := M)
  refine ⟨C, hC, fun p ℓ ρ A Φ G R h _ hR hRρ hAR a ha => ?_⟩
  have hs : ball (0 : E) R ⊆ ball 0 ρ := ball_subset_ball hRρ
  have hg : Flat.gradNorm a ≠ ⊤ := by
    rw [chartSource_gradNorm_eq ha.smooth]
    exact (Flat.flow_memLp_grad ha 2).eLpNorm_ne_top
  have hm := fun u : Sol M => chartSource_lin_meas h hRρ ha (chart_hat_smooth h u.2.1)
  have hn : ∀ u : Sol M, eLpNorm (linSource G a (hat ℓ Φ G u.1)) (3 / 2) (volume : Measure E)
      ≤ ENNReal.ofReal (C * ‖𝓜.toV u‖) * Flat.gradNorm a := by
    intro u
    have h1 := (hm u).1.continuous.aestronglyMeasurable (μ := (volume : Measure E))
    rw [← eLpNorm_restrict_eq_of_support_subset h1 (hm u).2, ← model_norm_toV 𝓜,
      ← model_full u.2.1 u.2.2]
    refine hb p ℓ ρ A Φ G R h hR hRρ hAR a ha.smooth ha.compact u.1 u.2.1 _ h1.restrict
      fun y hy => ?_
    exact chartSource_lin_L h (hs hy) (ha.smooth.differentiable (by simp) y)
      (((chart_hat_smooth h u.2.1).contDiffAt
        (isOpen_ball.mem_nhds (hs hy))).differentiableAt (by simp))
  have hmem : ∀ u : Sol M,
      MemLp (linSource G a (hat ℓ Φ G u.1)) (3 / 2) (volume : Measure E) := fun u =>
    (hm u).1.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.intro ha.compact fun y hy =>
        chartSource_lin_zero G (.inl (chartSource_near_zero hy)))
  let T : Sol M →ₗ[ℝ] Flat.L32 :=
    { toFun := fun u => (hmem u).toLp
      map_add' := fun u w => (MemLp.toLp_congr _ ((hmem u).add (hmem w)) (ae_of_all _
        (congrFun (chartSource_lin_linear h hRρ ha u.2.1 w.2.1 0).1))).trans
          (MemLp.toLp_add _ _)
      map_smul' := fun r u => (MemLp.toLp_congr _ ((hmem u).const_smul r) (ae_of_all _
        (congrFun (chartSource_lin_linear h hRρ ha u.2.1 u.2.1 r).2))).trans
          (MemLp.toLp_const_smul _ _) }
  have hTn : ∀ u, ‖T u‖ ≤ C * (Flat.gradNorm a).toReal * ‖𝓜.toV u‖ := by
    intro u
    change ‖(hmem u).toLp‖ ≤ _
    rw [Lp.norm_toLp]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg) (hn u)).trans
      (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hC0 : 0 ≤ C * (Flat.gradNorm a).toReal := by positivity
  have hΘ : ∀ u, T.extendOfNorm 𝓜.toV (𝓜.toV u) = T u := fun u =>
    LinearMap.extendOfNorm_eq 𝓜.dense_toV ⟨_, hTn⟩ u
  have hco : ∀ u : Sol M, ⇑(T u) =ᵐ[volume] linSource G a (hat ℓ Φ G u.1) := fun u =>
    (hmem u).coeFn_toLp
  set Θ : 𝓜.V →L[ℝ] Flat.L32 := T.extendOfNorm 𝓜.toV with hΘdef
  refine ⟨Θ, fun u => ?_, LinearMap.opNorm_extendOfNorm_le 𝓜.dense_toV hC0 hTn, fun v => ?_,
    fun s hsd v hv => ?_⟩
  · rw [hΘ]
    exact hco u
  · rw [← Flat.response_vanishes_iff measurableSet_ball]
    refine 𝓜.dense_toV.induction_on (p := fun v =>
      LpToLpRestrictCLM E E ℝ volume (3 / 2) (ball (0 : E) R)ᶜ (Θ v) = 0) v
      (isClosed_eq (by fun_prop) continuous_const) fun u => ?_
    rw [Flat.response_vanishes_iff measurableSet_ball, hΘ]
    filter_upwards [hco u] with y hy hyR
    rw [hy]
    exact by_contra fun h1 => hyR ((hm u).2 h1)
  · refine closure_minimal (t := {v | Θ v = 0}) ?_ (isClosed_eq (by fun_prop) continuous_const) hv
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_ofPred_eq, hΘ]
    suffices h0 : linSource G a (hat ℓ Φ G u.1) = 0 by
      have h1 := hco u
      rw [h0] at h1
      exact Lp.ext (h1.trans (Lp.coeFn_zero _ _ _).symm)
    funext y
    rw [Pi.zero_apply]
    by_cases hy : y ∈ ball (0 : E) R
    · refine chartSource_lin_zero G (.inr ?_)
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      have h1 : u.1 (Φ z) = 0 := hu _ fun h2 => hsd.le_bot ⟨h2, mem_image_of_mem Φ hz⟩
      rw [hat, chartPull, h1, Pi.zero_apply]
      exact (congrArg _ (map_zero _)).trans (smul_zero _)
    · exact by_contra fun h1 => hy ((hm u).2 h1)

/-- The linearized source on the manifold in terms of the source in the chart. -/
theorem tau_theta {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V} (hQ : IsSource 𝓜 Q) {p : M} {ℓ ρ A R : ℝ}
    {Φ : E → M} {G : E → E →L[ℝ] E} (h : IsScaledChart p ℓ ρ A Φ G) (hR : 0 < R) (hRρ : R ≤ ρ)
    {a : E → E} (ha : Flat.IsTestField (ball 0 R) a) {τ : Flat.L32 →L[ℝ] 𝓜.V}
    (hτ : IsTau 𝓜 ℓ Φ G R τ) {Θ : 𝓜.V →L[ℝ] Flat.L32} (hΘ : IsTheta 𝓜 ℓ Φ G a Θ) (v : 𝓜.V) :
    Q (𝓜.ofField (push ℓ ρ Φ G a)) v + Q v (𝓜.ofField (push ℓ ρ Φ G a))
      = ℓ ^ (1 / 2 : ℝ) • τ (Θ v) := by
  have hℓ := h.scale_pos
  have hsρ : tsupport a ⊆ ball 0 ρ := ha.support.trans (ball_subset_ball hRρ)
  obtain ⟨hAs, hA0, hAh, hAd⟩ := chart_push h ha.smooth ha.compact hsρ
  set b : Sol M := ⟨push ℓ ρ Φ G a, hAs, hAd ha.div_free⟩ with hbdef
  have hof : 𝓜.ofField (push ℓ ρ Φ G a) = 𝓜.toV b := dite_eq_left b.2
  rw [hof]
  refine 𝓜.dense_toV.induction_on (p := fun v =>
    Q (𝓜.toV b) v + Q v (𝓜.toV b) = ℓ ^ (1 / 2 : ℝ) • τ (Θ v)) v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  refine 𝓜.dense_toV.eq_of_inner_left (𝕜 := ℝ) fun φ => ?_
  rw [inner_add_left, hQ, hQ, real_inner_smul_left, hτ]
  set w := hat ℓ Φ G u.1 with hw
  set f := hat ℓ Φ G φ.1 with hf
  have hws : ContDiffOn ℝ ∞ w (ball 0 ρ) := chart_hat_smooth h u.2.1
  have hfs : ContDiffOn ℝ ∞ f (ball 0 ρ) := chart_hat_smooth h φ.2.1
  set g : E → ℝ := fun z => ⟪a z, w z⟫_ℝ with hg
  have hgs : ContDiffOn ℝ ∞ g (ball 0 ρ) := chartSource_inner_smooth ha.smooth.contDiffOn hws
  have hg0 : ∀ y, y ∉ tsupport a → g y = 0 := fun y hy => by
    simp [hg, image_eq_zero_of_notMem_tsupport hy]
  -- the integrand on the manifold
  have hc1 := model_tri_cont b.2.1 u.2.1 φ.2.1
  have hc2 := model_tri_cont u.2.1 b.2.1 φ.2.1
  have hzero : ∀ x, x ∉ Φ '' ball 0 ρ →
      ⟪rot u.1 x (b.1 x), φ.1 x⟫_ℝ + ⟪rot b.1 x (u.1 x), φ.1 x⟫_ℝ = 0 := by
    intro x hx
    have hK : IsClosed (Φ '' tsupport a) :=
      (ha.compact.isCompact.image_of_continuousOn (h.smooth.continuousOn.mono hsρ)).isClosed
    have hxK : x ∉ Φ '' tsupport a := fun h1 => hx (image_mono hsρ h1)
    have h1 : ∀ᶠ z in 𝓝 x, b.1 z = 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with z hz using hA0 z hz
    rw [levelChart_rot_zero b.2.1 h1, h1.self_of_nhds, map_zero, _root_.zero_apply,
      inner_zero_left, add_zero]
  -- the integrand in the chart
  have hpt : ∀ y ∈ ball (0 : E) ρ,
      ℓ ^ 3 * ((⟪rot u.1 (Φ y) (b.1 (Φ y)), φ.1 (Φ y)⟫_ℝ
        + ⟪rot b.1 (Φ y) (u.1 (Φ y)), φ.1 (Φ y)⟫_ℝ) * dens G y)
      = - (ℓ ^ (1 / 2 : ℝ) * (⟪linSource G a w y, f y⟫_ℝ + ⟪Flat.heatPot_gradS g y, f y⟫_ℝ)) := by
    intro y hy
    have hd := chartCalc_dens_pos h hy
    have hb1 : hat ℓ Φ G b.1 =ᶠ[𝓝 y] a := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using hAh z hz
    have hb2 : chartCurl G (hat ℓ Φ G b.1) y = chartCurl G a y :=
      levelSource_curl_congr (hb1.mono fun z hz => congrArg (mat G z) hz)
    rw [chart_rot h u.2.1 b.1 φ.1 hy, chart_rot h b.2.1 u.1 φ.1 hy, hb2, hb1.eq_of_nhds,
      ← hw, ← hf, ← inner_add_left, chartSource_lin_eq, ← hg, sub_add_cancel, inner_neg_left,
      real_inner_smul_left, inner_add_left, ← chartCalc_scale_neg hℓ]
    field_simp
    ring
  have hi1 : Integrable (fun y => ⟪linSource G a w y, f y⟫_ℝ) (volume : Measure E) :=
    chartSource_integrable isOpen_ball ha.compact hsρ
      (chartSource_inner_smooth (chartSource_lin_smooth h ha.smooth.contDiffOn hws) hfs)
      fun y hy => by
        rw [chartSource_lin_zero G (.inl (chartSource_near_zero hy)), inner_zero_left]
  have hg1 : ∀ y, y ∉ tsupport a → Flat.heatPot_gradS g y = 0 := fun y hy => by
    have h1 : g =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hy] with z hz using hg0 z hz
    rw [Flat.heatPot_gradS_eq, h1.fderiv_eq, fderiv_const_apply, map_zero]
  have hi2 : Integrable (fun y => ⟪Flat.heatPot_gradS g y, f y⟫_ℝ) (volume : Measure E) :=
    chartSource_integrable isOpen_ball ha.compact hsρ
      (chartSource_inner_smooth (chartSource_gradS_smooth isOpen_ball hgs) hfs)
      fun y hy => by rw [hg1 y hy, inner_zero_left]
  have hI2 : ∫ y in ball (0 : E) ρ, ⟪Flat.heatPot_gradS g y, f y⟫_ℝ = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hg1 y fun h1 => hy (hsρ h1), inner_zero_left]]
    exact chartSource_grad_orthogonal isOpen_ball ha.compact hsρ hgs hg0 hfs fun y hy => by
      rw [hf, chart_hat_divg h φ.2.1 hy, φ.2.2, mul_zero]
  have hI1 : ∫ y in ball (0 : E) ρ, ⟪linSource G a w y, f y⟫_ℝ
      = ∫ y in ball 0 R, ⟪(Θ (𝓜.toV u)) y, f y⟫_ℝ := by
    have h1 : ∀ s : Set E, ball 0 R ⊆ s →
        ∫ y in s, ⟪linSource G a w y, f y⟫_ℝ = ∫ y, ⟪linSource G a w y, f y⟫_ℝ := fun s hs =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [chartSource_lin_zero G (.inl (chartSource_near_zero fun h1 => hy (hs (ha.support h1)))),
          inner_zero_left]
    rw [h1 _ (ball_subset_ball hRρ), ← h1 _ subset_rfl]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hΘ u)] with y hy
    rw [hy]
  have hI := chart_integral h (f := fun x =>
    ⟪rot u.1 x (b.1 x), φ.1 x⟫_ℝ + ⟪rot b.1 x (u.1 x), φ.1 x⟫_ℝ) (hc1.add hc2).measurable hzero
  rw [← neg_add, ← integral_add (model_int hc1) (model_int hc2), hI, ← integral_const_mul,
    setIntegral_congr_fun measurableSet_ball hpt, integral_neg, neg_neg, integral_const_mul,
    integral_add hi1.integrableOn hi2.integrableOn, hI2, add_zero, hI1]

end ClosedNS
