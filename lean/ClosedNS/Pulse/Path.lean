-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.FlatField
public import ClosedNS.Pulse.Metric
public import ClosedNS.Pulse.Test

/-!
# The localized field as a path in the energy space of the manifold

The norm in `V` of a field that is moved from the chart, the continuity in time of the element
of `V`, and the time derivative of the pairings with a fixed field.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- A solenoidal test field with support in the ball of radius `5R/2`. -/
structure pulse_In (R : ℝ) (V : E → E) : Prop where
  test : Flat.IsTestField univ V
  sub : tsupport V ⊆ closedBall 0 (5 / 2 * R)

/-- The sizes that belong to a chart and a radius `R`: the metric is `κ`-close to the flat one on
the ball of radius `ρ`, and `3 κ R` is at most `B`. -/
structure pulse_Size (ℓ ρ κ R B : ℝ) (W : E → E →L[ℝ] E) (m : E → ℝ) : Prop where
  hW : defect_Metric ρ κ W m
  hκ : 0 ≤ κ
  hR : 1 ≤ R
  hρ : 4 * R ≤ ρ
  hB : κ * (3 * R) ≤ B
  hℓ : 0 < ℓ
  hℓ1 : ℓ ≤ 1

namespace pulse_Size

variable {ℓ ρ κ R B : ℝ} {W : E → E →L[ℝ] E} {m : E → ℝ}

theorem hR0 (h : pulse_Size ℓ ρ κ R B W m) : 0 < R := by linarith [h.hR]

theorem hB0 (h : pulse_Size ℓ ρ κ R B W m) : 0 ≤ B :=
  (mul_nonneg h.hκ (by linarith [h.hR0])).trans h.hB

theorem h3 (h : pulse_Size ℓ ρ κ R B W m) : 3 * R < ρ := by linarith [h.hR0, h.hρ]

theorem hD (h : pulse_Size ℓ ρ κ R B W m) : 1 ≤ 3 * R := by linarith [h.hR]

theorem mem (h : pulse_Size ℓ ρ κ R B W m) {y : E} (hy : y ∈ ball (0 : E) (3 * R)) :
    y ∈ ball (0 : E) ρ := ball_subset_ball h.h3.le hy

theorem le (_ : pulse_Size ℓ ρ κ R B W m) {y : E} (hy : y ∈ ball (0 : E) (3 * R)) :
    ‖y‖ ≤ 3 * R := (mem_ball_zero_iff.1 hy).le

theorem closed (h : pulse_Size ℓ ρ κ R B W m) : closedBall (0 : E) (3 * R) ⊆ ball 0 ρ :=
  closedBall_subset_ball h.h3

end pulse_Size

namespace pulse_In

variable {R ρ : ℝ} {V : E → E}

theorem ball (h : pulse_In R V) (hR : 0 < R) (hρ : 4 * R ≤ ρ) :
    Flat.IsTestField (Metric.ball 0 ρ) V :=
  ⟨h.test.smooth, h.test.compact, h.sub.trans (closedBall_subset_ball (by linarith)),
    h.test.div_free⟩

theorem off (h : pulse_In R V) (hR : 0 < R) {y : E} (hy : y ∉ Metric.ball (0 : E) (3 * R)) :
    V y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hy (closedBall_subset_ball (by linarith) (h.sub h'))

/-- Near a point outside the ball the field vanishes. -/
theorem off_near (h : pulse_In R V) (hR : 0 < R) {y : E} (hy : y ∉ Metric.ball (0 : E) (3 * R)) :
    V =ᶠ[𝓝 y] fun _ => 0 := by
  have hy' : y ∉ tsupport V := fun h' => hy (closedBall_subset_ball (by linarith) (h.sub h'))
  filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hy'] with z hz
    using image_eq_zero_of_notMem_tsupport hz

theorem sub_field {V' : E → E} (h : pulse_In R V) (h' : pulse_In R V') :
    pulse_In R fun z => V z - V' z := by
  refine ⟨⟨h.test.smooth.sub h'.test.smooth, h.test.compact.sub h'.test.compact, subset_univ _,
    fun x => ?_⟩, (tsupport_sub V V').trans (union_subset h.sub h'.sub)⟩
  have h1 := h.test.smooth.differentiable (by simp) x
  have h2 := h'.test.smooth.differentiable (by simp) x
  rw [Flat.heatPot_divg_eq, fderiv_fun_sub h1 h2, map_sub, ← Flat.heatPot_divg_eq,
    ← Flat.heatPot_divg_eq, h.test.div_free, h'.test.div_free, sub_zero]

end pulse_In

theorem pulse_in_V {u : E → E} (hu : ContDiff ℝ ∞ u) {R : ℝ} (hR : 0 < R) :
    pulse_In R (Flat.pulse_V u 0 R) :=
  ⟨Flat.pulse_V_univ hu hR, Flat.pulse_V_support u hR⟩

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable (𝓜 : EnergyModel M) {p : M} {ℓ ρ A κ R B : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- The constant in the energy bound. -/
def pulse_Ce (B : ℝ) : ℝ := (1 + B) * (3 * ‖Flat.pulse_curlL‖ + 12 * ‖Flat.pulse_curlL‖ * B + 1)

theorem pulse_Ce_nonneg (hB : 0 ≤ B) : 0 ≤ pulse_Ce B := by
  have := norm_nonneg Flat.pulse_curlL
  unfold pulse_Ce
  positivity

/-- The norm in `V` of a field that is moved from the chart. -/
theorem pulse_energy (h : IsScaledChart p ℓ ρ A Φ G)
    (hs : pulse_Size ℓ ρ κ R B (mat G) fun y => (dens G y)⁻¹) {V : E → E} (hV : pulse_In R V) :
    ‖𝓜.ofField (push ℓ ρ Φ G V)‖
      ≤ pulse_Ce B * (pulse_n (3 * R) V + pulse_n (3 * R) (Flat.grad V)) := by
  have hR := hs.hR0
  have hB0 := hs.hB0
  have hT := hV.ball hR hs.hρ
  have hL := norm_nonneg Flat.pulse_curlL
  have hWc := hs.hW.smooth_W.continuousOn.mono hs.closed
  have hVc : ContinuousOn V (closedBall 0 (3 * R)) := hV.test.smooth.continuous.continuousOn
  have hgc : ContinuousOn (Flat.grad V) (closedBall 0 (3 * R)) :=
    (Flat.pulse_contDiff_grad hV.test.smooth).continuous.continuousOn
  set c := chartCurl G V with hc
  have hcc : ContinuousOn c (closedBall 0 (3 * R)) :=
    (defect_chartCurl_smooth h hV.test.smooth.contDiffOn).continuousOn.mono hs.closed
  have hc0 : ∀ y ∉ ball (0 : E) (3 * R), c y = 0 := fun y hy => defect_chartCurl_zero fun h' =>
    hy (closedBall_subset_ball (by linarith) (hV.sub h'))
  -- the curl in the chart
  have h1 : pulse_n (3 * R) c ≤ (3 * ‖Flat.pulse_curlL‖ + 12 * ‖Flat.pulse_curlL‖ * B)
      * (pulse_n (3 * R) V + pulse_n (3 * R) (Flat.grad V)) := by
    refine pulse_n_le₂ hcc hVc hgc (by positivity) fun y hy => ?_
    have hy' := hs.mem hy
    have e1 := (pulse_metric_point hs.hW hs.hκ hy' (hs.le hy) hs.hD hs.hB
      hV.test.smooth.contDiffOn).2.2
    have e2 : c y = Flat.curl V y + Flat.curl (fun z => (mat G z - 1) (V z)) y := by
      have e3 : (fun z => mat G z (V z)) = fun z => V z + (mat G z - 1) (V z) := by
        funext z; simp
      rw [hc, chartCurl, e3]
      refine defect_curl_add (hV.test.smooth.differentiable (by simp) y) ?_
      exact (((hs.hW.smooth_W.sub contDiffOn_const).clm_apply
        hV.test.smooth.contDiffOn).contDiffAt (isOpen_ball.mem_nhds hy')).differentiableAt (by simp)
    have e4 : ‖Flat.curl V y‖ ≤ ‖Flat.pulse_curlL‖ * (3 * ‖Flat.grad V y‖) := by
      rw [Flat.pulse_curl_eq]
      exact (Flat.pulse_curlL.le_opNorm _).trans (by gcongr; exact Flat.flow_norm_fderiv_le V y)
    have e5 : 12 * ‖Flat.pulse_curlL‖ * (κ * (3 * R)) * (‖V y‖ + ‖Flat.grad V y‖)
        ≤ 12 * ‖Flat.pulse_curlL‖ * B * (‖V y‖ + ‖Flat.grad V y‖) := by gcongr; exact hs.hB
    rw [e2]
    have e6 : 0 ≤ ‖Flat.pulse_curlL‖ * ‖V y‖ := by positivity
    refine (norm_add_le _ _).trans ((add_le_add e4 (e1.trans e5)).trans ?_)
    linarith
  -- the two pairings
  have h2 : ∀ f : E → E, ContinuousOn f (closedBall 0 (3 * R)) →
      (∀ y ∉ ball (0 : E) (3 * R), f y = 0) →
      ∫ y in ball (0 : E) ρ, ⟪mat G y (f y), f y⟫_ℝ ≤ (1 + B) * pulse_n (3 * R) f ^ 2 := by
    intro f hf hf0
    have hWf : ContinuousOn (fun y => mat G y (f y)) (closedBall 0 (3 * R)) := hWc.clm_apply hf
    have e1 := pulse_n_pair hs.h3 hWf hf fun y hy => by rw [hf0 y hy, map_zero]
    have e2 : pulse_n (3 * R) (fun y => mat G y (f y)) ≤ (1 + B) * pulse_n (3 * R) f :=
      pulse_n_mono hWf hf (by positivity) fun y hy =>
        (pulse_W_point hs.hW hs.hκ (hs.mem hy) (hs.le hy) hs.hB (f y)).2
    refine (le_abs_self _).trans (e1.trans ?_)
    calc _ ≤ (1 + B) * pulse_n (3 * R) f * pulse_n (3 * R) f := by
          gcongr; exact pulse_n_nonneg _
      _ = _ := by ring
  have h3 := h2 c hcc hc0
  have h4 := h2 V hVc fun y hy => hV.off hR hy
  have h5 := defect_ofField_norm 𝓜 h hT
  have n1 := pulse_n_nonneg (r := 3 * R) V
  have n2 := pulse_n_nonneg (r := 3 * R) (Flat.grad V)
  have n3 := pulse_n_nonneg (r := 3 * R) c
  set K := 3 * ‖Flat.pulse_curlL‖ + 12 * ‖Flat.pulse_curlL‖ * B with hK
  have hK0 : 0 ≤ K := by positivity
  set X := pulse_n (3 * R) V + pulse_n (3 * R) (Flat.grad V) with hX
  have hX0 : 0 ≤ X := by positivity
  refine le_of_sq_le_sq ?_ (mul_nonneg (pulse_Ce_nonneg hB0) hX0)
  have h6 : ℓ ^ 2 ≤ 1 := pow_le_one₀ hs.hℓ.le hs.hℓ1
  have h7 : pulse_n (3 * R) c ^ 2 ≤ (K * X) ^ 2 := pow_le_pow_left₀ n3 h1 2
  have h8 : pulse_n (3 * R) V ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ n1 (by linarith) 2
  have h9 : ℓ ^ 2 * ∫ y in ball (0 : E) ρ, ⟪mat G y (V y), V y⟫_ℝ ≤ 1 * ((1 + B) * X ^ 2) := by
    calc _ ≤ ℓ ^ 2 * ((1 + B) * X ^ 2) := by gcongr; exact h4.trans (by gcongr)
      _ ≤ _ := by gcongr
  calc ‖𝓜.ofField (push ℓ ρ Φ G V)‖ ^ 2 ≤ (1 + B) * (K * X) ^ 2 + 1 * ((1 + B) * X ^ 2) := by
        rw [h5]
        exact add_le_add (h3.trans (by gcongr)) h9
    _ = (1 + B) * (K ^ 2 + 1) * X ^ 2 := by ring
    _ ≤ (1 + B) ^ 2 * (K + 1) ^ 2 * X ^ 2 := by
        gcongr
        · nlinarith
        · nlinarith
    _ = _ := by rw [pulse_Ce, ← hK]; ring

/-- A family of fields with jointly continuous derivatives is a continuous path in `V`. -/
theorem pulse_path_cont (h : IsScaledChart p ℓ ρ A Φ G)
    (hs : pulse_Size ℓ ρ κ R B (mat G) fun y => (dens G y)⁻¹) {F : ℝ → E → E}
    (hF : ∀ s, pulse_In R (F s)) (hj : Flat.pulse_JC 1 F) :
    Continuous fun s => 𝓜.ofField (push ℓ ρ Φ G (F s)) := by
  have hR := hs.hR0
  have hgs : ∀ s, ContDiff ℝ ∞ (Flat.grad (F s)) := fun s =>
    Flat.pulse_contDiff_grad (hF s).test.smooth
  have hg0 : ∀ s, ∀ x ∉ closedBall (0 : E) (5 / 2 * R), Flat.grad (F s) x = 0 := fun s x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx ((hF s).sub (Flat.pulse_grad_support _ h'))
  have h0 : ∀ s, ∀ x ∉ closedBall (0 : E) (5 / 2 * R), F s x = 0 := fun s x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx ((hF s).sub h')
  have hK : IsCompact (closedBall (0 : E) (5 / 2 * R)) := isCompact_closedBall _ _
  choose a ha using fun s => Flat.pulse_exists_L2 (hF s).test.smooth.continuous (hF s).test.compact
  choose g hg using fun s => Flat.pulse_exists_L2 (hgs s).continuous
    (HasCompactSupport.intro hK (hg0 s))
  have hac : ContinuousOn a univ :=
    Flat.pulse_class_cont (Flat.pulse_JC_cont hj) hK h0 fun s _ => ha s
  have hgc : ContinuousOn g univ :=
    Flat.pulse_class_cont (Flat.pulse_JC_cont (Flat.pulse_JC_grad hj)) hK hg0 fun s _ => hg s
  rw [← continuousOn_univ]
  intro s₀ _
  have l1 := tendsto_iff_norm_sub_tendsto_zero.1 (hac s₀ (mem_univ _))
  have l2 := tendsto_iff_norm_sub_tendsto_zero.1 (hgc s₀ (mem_univ _))
  have l3 := (l1.add l2).const_mul (pulse_Ce B)
  rw [add_zero, mul_zero] at l3
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) l3)
  rw [defect_ofField_sub 𝓜 h ((hF s).ball hR hs.hρ) ((hF s₀).ball hR hs.hρ)]
  refine (pulse_energy 𝓜 h hs ((hF s).sub_field (hF s₀))).trans ?_
  have hC := pulse_Ce_nonneg hs.hB0
  gcongr
  · refine pulse_n_le_norm ?_
    filter_upwards [Lp.coeFn_sub (a s) (a s₀), ha s, ha s₀] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
  · refine pulse_n_le_norm ?_
    filter_upwards [Lp.coeFn_sub (g s) (g s₀), hg s, hg s₀] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3, Flat.pulse_grad_eq, Flat.pulse_grad_eq, Flat.pulse_grad_eq,
      fderiv_fun_sub ((hF s).test.smooth.differentiable (by simp) x)
        ((hF s₀).test.smooth.differentiable (by simp) x), map_sub]

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The pairing with a field that is continuous on the ball is an inner product of classes. -/
theorem pulse_pair_class {r ρ : ℝ} (hr : r < ρ) {g : E → E} (hg : ContinuousOn g (closedBall 0 r)) :
    ∃ k : Flat.L2, ∀ (a : Flat.L2) (V : E → E), ⇑a =ᵐ[volume] V →
      (∀ y ∉ ball (0 : E) r, V y = 0) → ⟪a, k⟫_ℝ = ∫ y in ball (0 : E) ρ, ⟪V y, g y⟫_ℝ := by
  have hm : MemLp ((ball (0 : E) r).indicator g) 2 (volume : Measure E) := by
    rw [memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
    exact (memLp_two_iff_integrable_sq_norm ((hg.mono ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball)).2 (pulse_n_int hg)
  refine ⟨hm.toLp _, fun a V ha h0 => ?_⟩
  rw [L2.inner_def, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
    (ball_subset_ball hr.le) (fun y hy => by rw [h0 y hy.2, inner_zero_left]),
    ← integral_indicator measurableSet_ball]
  refine integral_congr_ae ?_
  filter_upwards [ha, hm.coeFn_toLp] with y e1 e2
  rw [e1, e2]
  by_cases hy : y ∈ ball (0 : E) r
  · simp [indicator_of_mem hy]
  · simp [indicator_of_notMem hy]

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The time derivative of the pairing of the localized field with a fixed field. -/
theorem pulse_time_pair {CA : ℝ} {f : E → E} {A : ℝ → E → E} (hA : Flat.IsHeatPotential CA f A)
    {R ρ : ℝ} (hR : 0 < R) (hρ : 3 * R < ρ) {g : E → E}
    (hg : ContinuousOn g (closedBall 0 (3 * R))) :
    ContinuousOn (fun s => ∫ y in ball (0 : E) ρ, ⟪Flat.pulse_Vt A 0 R s y, g y⟫_ℝ) (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      (∫ y in ball (0 : E) ρ, ⟪Flat.pulse_V (A t) 0 R y, g y⟫_ℝ)
        - ∫ y in ball (0 : E) ρ, ⟪Flat.pulse_V (A s) 0 R y, g y⟫_ℝ
        = ∫ σ in s..t, ∫ y in ball (0 : E) ρ, ⟪Flat.pulse_Vt A 0 R σ y, g y⟫_ℝ := by
  have hBs := Flat.pulse_B_smooth hA
  have hK : IsCompact (closedBall (0 : E) (5 / 2 * R)) := isCompact_closedBall _ _
  have hV : ∀ s, pulse_In R (Flat.pulse_V (Flat.pulse_B A s) 0 R) := fun s => pulse_in_V (hBs s) hR
  have hVt : ∀ s, pulse_In R (Flat.pulse_Vt A 0 R s) := fun s =>
    pulse_in_V (Flat.pulse_contDiff_lap (hBs s)) hR
  have h0 : ∀ s, ∀ x ∉ closedBall (0 : E) (5 / 2 * R), Flat.pulse_V (Flat.pulse_B A s) 0 R x = 0 :=
    fun s x hx => image_eq_zero_of_notMem_tsupport fun h' => hx ((hV s).sub h')
  have h0t : ∀ s, ∀ x ∉ closedBall (0 : E) (5 / 2 * R), Flat.pulse_Vt A 0 R s x = 0 :=
    fun s x hx => image_eq_zero_of_notMem_tsupport fun h' => hx ((hVt s).sub h')
  choose a ha using fun s => Flat.pulse_exists_L2 (hV s).test.smooth.continuous (hV s).test.compact
  choose a' ha' using fun s =>
    Flat.pulse_exists_L2 (hVt s).test.smooth.continuous (hVt s).test.compact
  obtain ⟨k, hk⟩ := pulse_pair_class hρ hg
  have hjt : Continuous fun z : ℝ × E => Flat.pulse_Vt A 0 R z.1 z.2 :=
    Flat.pulse_JC_cont (n := 0) (F := Flat.pulse_Vt A 0 R) (Flat.pulse_Vt_JC hA 0 R 0)
  have hac : ContinuousOn a' (Icc 0 1) :=
    Flat.pulse_class_cont (F := Flat.pulse_Vt A 0 R) hjt hK h0t fun s _ => ha' s
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a (a' s) (Icc 0 1) s := fun s hs =>
    Flat.pulse_class_deriv (F := fun s => Flat.pulse_V (Flat.pulse_B A s) 0 R)
      (F' := Flat.pulse_Vt A 0 R) hjt hK h0 h0t
      (fun r hr x => (Flat.pulse_V_deriv hA 0 R hr.1 x).mono Icc_subset_Ici_self)
      (fun r _ => ha r) (fun r _ => ha' r) hs
  have e1 : ∀ s, ⟪a' s, k⟫_ℝ = ∫ y in ball (0 : E) ρ, ⟪Flat.pulse_Vt A 0 R s y, g y⟫_ℝ := fun s =>
    hk _ _ (ha' s) fun y hy => (hVt s).off hR hy
  have e2 : ∀ s ∈ Icc (0 : ℝ) 1, ⟪a s, k⟫_ℝ
      = ∫ y in ball (0 : E) ρ, ⟪Flat.pulse_V (A s) 0 R y, g y⟫_ℝ := fun s hs => by
    rw [hk _ _ (ha s) fun y hy => (hV s).off hR hy, Flat.pulse_B_eq A hs.1]
  have hc : ContinuousOn (fun s => ⟪a' s, k⟫_ℝ) (Icc 0 1) :=
    ContinuousOn.inner (𝕜 := ℝ) hac continuousOn_const
  refine ⟨hc.congr fun s _ => (e1 s).symm, fun s hs t ht hst => ?_⟩
  rw [← e2 s hs, ← e2 t ht]
  simp only [← e1]
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1 ht.2
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => ⟪a s, k⟫_ℝ) ⟪a' r, k⟫_ℝ (Icc 0 1) r :=
    fun r hr => by
      have := (hder r hr).inner ℝ (hasDerivWithinAt_const r (Icc 0 1) k)
      simpa using this
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (fun r hr => ((hd r (hsub hr)).continuousWithinAt).mono hsub) (fun r hr => ?_) ?_
  · exact (hd r (hsub (Ioo_subset_Icc_self hr))).hasDerivAt
      (Icc_mem_nhds (hs.1.trans_lt hr.1) (hr.2.trans_le ht.2))
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hst]
    exact hc.mono hsub

end ClosedNS
