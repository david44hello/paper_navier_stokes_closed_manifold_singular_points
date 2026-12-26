-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pressure.Local

/-!
# The potential near a point of the manifold

Near every point there is a function, smooth in time and space, whose gradient is the field and
that represents the functional `f ↦ - ⟪F, S f⟫` on functions with support near the point. Two such
functions agree where both are defined.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- The gradient of a function of the chart. -/
theorem pressure_grad_chart (x₀ : M) {F : VF M} {g : E → ℝ} {y : E}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (hg : HasFDerivAt g (pressure_oneform (pressure_form x₀ F) y) y) :
    F (volume_psi x₀ y) = grad (fun x => g (extChartAt (𝓡 3) x₀ x)) (volume_psi x₀ y) := by
  have hs : volume_psi x₀ y ∈ (extChartAt (𝓡 3) x₀).source := (extChartAt (𝓡 3) x₀).map_target hy
  have hr : extChartAt (𝓡 3) x₀ (volume_psi x₀ y) = y := (extChartAt (𝓡 3) x₀).right_inv hy
  refine ext_inner_right ℝ fun v => ?_
  have hg' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (extChartAt (𝓡 3) x₀ (volume_psi x₀ y)) := by
    rw [hr]
    exact hg.differentiableAt.mdifferentiableAt
  have h1 := mvfderiv_comp_apply (volume_psi x₀ y) hg'
    ((volume_phi_smoothAt x₀ hs).mdifferentiableAt (by simp)) v
  have h2 := volume_c_sum x₀ (ext v) hy
  rw [ext, FiberBundle.extend_apply_self] at h2
  rw [inner_grad]
  refine Eq.trans ?_ h1.symm
  rw [mvfderiv_eq_fderiv, hr, hg.fderiv]
  refine Eq.trans ?_ (pressure_oneform_apply _ _ _).symm
  conv_lhs => rw [h2, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right, mul_comm, pressure_form, volume_c, FiberBundle.extend_apply_self]
  rfl

theorem pressure_cont_mul {W : Set M} (hW : IsOpen W) {q f : M → ℝ} (hq : ContinuousOn q W)
    (hf : Continuous f) (hfW : tsupport f ⊆ W) : Continuous fun x => q x * f x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ W
  · exact (hq.continuousAt (hW.mem_nhds hx)).mul hf.continuousAt
  · have h1 : (fun x => q x * f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds fun h => hx (hfW h)] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    exact continuousAt_const.congr h1.symm

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- A function on the manifold as a function in the chart. -/
theorem pressure_pull (x₀ : M) {A : Set E} (hA : A ⊆ (extChartAt (𝓡 3) x₀).target) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfA : tsupport f ⊆ (extChartAt (𝓡 3) x₀).source ∩ extChartAt (𝓡 3) x₀ ⁻¹' A) :
    ∃ g, pressure_Supp A g ∧ pressure_fun x₀ g = f ∧ ∀ y ∈ (extChartAt (𝓡 3) x₀).target,
      g y = chartDensity x₀ y * f (volume_psi x₀ y) := by
  set g : E → ℝ := (extChartAt (𝓡 3) x₀).target.indicator
    fun y => chartDensity x₀ y * f (volume_psi x₀ y) with hg
  have hgt : ∀ y ∈ (extChartAt (𝓡 3) x₀).target, g y = chartDensity x₀ y * f (volume_psi x₀ y) :=
    fun y hy => indicator_of_mem hy _
  have hK : IsCompact (extChartAt (𝓡 3) x₀ '' tsupport f) :=
    (isClosed_tsupport f).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt x₀).mono fun x hx => (hfA hx).1)
  have hKA : extChartAt (𝓡 3) x₀ '' tsupport f ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hfA hx).2
  have h0 : ∀ y, y ∉ extChartAt (𝓡 3) x₀ '' tsupport f → g y = 0 := by
    intro y hy
    by_cases hyt : y ∈ (extChartAt (𝓡 3) x₀).target
    · rw [hgt y hyt, image_eq_zero_of_notMem_tsupport (f := f) fun h =>
        hy ⟨_, h, (extChartAt (𝓡 3) x₀).right_inv hyt⟩, mul_zero]
    · exact indicator_of_notMem hyt _
  have hsm : ContDiffOn ℝ ∞ g (extChartAt (𝓡 3) x₀).target := by
    have h1 : ContDiffOn ℝ ∞ (fun y => f (volume_psi x₀ y)) (extChartAt (𝓡 3) x₀).target :=
      fun y hy => (contMDiffAt_iff_contDiffAt.1
        ((hf _).comp y (volume_psi_smoothAt x₀ hy))).contDiffWithinAt
    exact ((volume_density_smooth x₀).mul h1).congr hgt
  have h2 := pressure_contDiff_of (volume_target_open x₀) hK.isClosed (hKA.trans hA) hsm h0
  refine ⟨g, ⟨h2.smooth, fun y hy => h0 y fun h => hy (hKA h)⟩, ?_, hgt⟩
  funext x
  by_cases hx : x ∈ (extChartAt (𝓡 3) x₀).source
  · have hy := (extChartAt (𝓡 3) x₀).map_source hx
    have hl : volume_psi x₀ (extChartAt (𝓡 3) x₀ x) = x := (extChartAt (𝓡 3) x₀).left_inv hx
    rw [pressure_fun, pressure_lift_mem x₀ _ hx, hgt _ hy, hl,
      mul_div_cancel_left₀ _ (volume_density_pos x₀ hy).ne']
  · rw [pressure_fun, pressure_lift_notMem x₀ _ hx,
      image_eq_zero_of_notMem_tsupport fun h => hx (hfA h).1]

omit [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)] in
/-- A function of time and the chart, as a function of time and the manifold. -/
theorem pressure_comp_chart (x₀ : M) {J : Set ℝ} {B : Set E} {G : ℝ → E → ℝ}
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × E => G z.1 z.2) (J ×ˢ B)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => G z.1 (extChartAt (𝓡 3) x₀ z.2))
      (J ×ˢ ((extChartAt (𝓡 3) x₀).source ∩ extChartAt (𝓡 3) x₀ ⁻¹' B)) := by
  intro z hz
  have h1 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × E) ∞
      (fun z : ℝ × M => (z.1, extChartAt (𝓡 3) x₀ z.2))
      (J ×ˢ ((extChartAt (𝓡 3) x₀).source ∩ extChartAt (𝓡 3) x₀ ⁻¹' B)) z :=
    ContMDiffWithinAt.prodMk_space contMDiffWithinAt_fst
      (ContMDiffAt.comp z (volume_phi_smoothAt x₀ hz.2.1) contMDiffAt_snd).contMDiffWithinAt
  exact ContMDiffWithinAt.comp (g := fun z : ℝ × E => G z.1 z.2) (t := J ×ˢ B) z
    (hG (z.1, extChartAt (𝓡 3) x₀ z.2) ⟨hz.1, hz.2.2⟩).contMDiffWithinAt h1
    fun w hw => ⟨hw.1, hw.2.2⟩

/-- The constant that is added to the potential in the chart. -/
def pressure_cst (x₀ : M) (F : VF M) (S : (M → ℝ) →ₗ[ℝ] VF M) (a : E) (Θ : E → ℝ) : ℝ :=
  (- l2In F (S (pressure_fun x₀ Θ)) - ∫ y, pressure_pot x₀ F a y * Θ y) / ∫ y, Θ y

theorem pressure_cst_smooth (x₀ : M) {T : ℝ} {F : ℝ → VF M} (hF : JointSmooth (Ico 0 T) F)
    {S : (M → ℝ) →ₗ[ℝ] VF M} (hS : ∀ f, IsSmooth (S f)) {a : E} {R : ℝ}
    (hR : ball a R ⊆ (extChartAt (𝓡 3) x₀).target) {K : Set E} (hK : IsCompact K)
    (hKR : K ⊆ ball a R) {Θ : E → ℝ} (hΘ : pressure_Supp K Θ) :
    ContDiffOn ℝ ∞ (fun t => pressure_cst x₀ (F t) S a Θ) (Ico 0 T) := by
  have h1 : ContDiffOn ℝ ∞ (fun t => ∫ y, pressure_pot x₀ (F t) a y * Θ y) (Ico 0 T) := by
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × E => pressure_pot x₀ (F z.1) a z.2 * Θ z.2)
        (Ico 0 T ×ˢ ball a R) :=
      (pressure_pot_joint x₀ hF hR).mul (hΘ.smooth.comp contDiff_snd).contDiffOn
    refine (pressure_param (μ := (volume : Measure E)) (convex_Ico 0 T) (uniqueDiffOn_Ico 0 T)
      isOpen_ball.uniqueDiffOn hK hKR h2).congr fun t _ => ?_
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hΘ.zero y hy, mul_zero]).symm
  exact ((pressure_pair_smooth hF (hS _)).neg.sub h1).div_const _

/-- The potential near a point represents the functional. -/
theorem pressure_represent (x₀ : M) {F : VF M} (hF : IsSmooth F)
    (h : ∀ φ : Sol M, l2In F φ.1 = 0) {S : (M → ℝ) →ₗ[ℝ] VF M}
    (hS : ∀ f, IsSmooth (S f)) (hS' : ∀ X : VF M, IsSmooth X → divg (S (divg X)) = divg X)
    {a : E} {R r : ℝ} (hR : ball a R ⊆ (extChartAt (𝓡 3) x₀).target) (hr : 3 * r < R)
    (hp : ContDiffOn ℝ ∞ (pressure_pot x₀ F a) (ball a R)) {Θ : E → ℝ}
    (hΘ : pressure_Supp (pressure_cube a r) Θ) (hΘ0 : 0 < ∫ y, Θ y)
    (hdec : ∀ g, pressure_Supp (pressure_cube a r) g → ∃ (c : ℝ) (k : Fin 3 → E → ℝ),
      (∀ i, pressure_Supp (pressure_cube a r) (k i)) ∧
        ∀ y, g y = c * Θ y + ∑ i, fderiv ℝ (k i) y (pressure_v i))
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfW : tsupport f ⊆ (extChartAt (𝓡 3) x₀).source ∩ extChartAt (𝓡 3) x₀ ⁻¹' ball a r)
    {q : M → ℝ} (hq : Continuous fun x => q x * f x)
    (hq' : ∀ x, q x = pressure_pot x₀ F a (extChartAt (𝓡 3) x₀ x) + pressure_cst x₀ F S a Θ) :
    - l2In F (S f) = ∫ x, q x * f x ∂(vol M) := by
  have hrt : ball a r ⊆ (extChartAt (𝓡 3) x₀).target :=
    ((pressure_ball_cube a r).trans (pressure_cube_ball hr)).trans hR
  obtain ⟨g, hg, hgf, hgt⟩ := pressure_pull x₀ hrt hf hfW
  have hg' : pressure_Supp (pressure_cube a r) g :=
    ⟨hg.smooth, fun y hy => hg.zero y fun h => hy (pressure_ball_cube a r h)⟩
  have h1 := pressure_fnl_eq x₀ hF h hS hS' hR hr hp hΘ hΘ0 hg' (hdec g hg')
  rw [hgf] at h1
  refine Eq.trans h1 ?_
  rw [volume_integral_chart x₀ hq fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hfW h).1, mul_zero]]
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (extChartAt (𝓡 3) x₀).target) fun y hy => by
      rw [hg.zero y fun h => hy (hrt h), mul_zero]).symm ?_
  refine setIntegral_congr_fun (volume_target_open x₀).measurableSet fun y hy => ?_
  simp only [hq', hgt y hy]
  rw [(extChartAt (𝓡 3) x₀).right_inv hy]
  change (_ + pressure_cst x₀ F S a Θ) * _ = _
  ring

/-- The potential near a point. -/
theorem pressure_near (x₀ : M) {T : ℝ} {F : ℝ → VF M} (hF : JointSmooth (Ico 0 T) F)
    (h : ∀ t ∈ Ico 0 T, ∀ φ : Sol M, l2In (F t) φ.1 = 0) {S : (M → ℝ) →ₗ[ℝ] VF M}
    (hS : ∀ f, IsSmooth (S f)) (hS' : ∀ X : VF M, IsSmooth X → divg (S (divg X)) = divg X) :
    ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ ∃ q : ℝ → M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => q z.1 z.2)
        (Ico 0 T ×ˢ W) ∧
      ∀ t ∈ Ico 0 T, ContinuousOn (q t) W ∧ (∀ x ∈ W, F t x = grad (q t) x) ∧
        ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → tsupport f ⊆ W →
          - l2In (F t) (S f) = ∫ x, q t x * f x ∂(vol M) := by
  obtain ⟨a, ha⟩ : ∃ a, a = extChartAt (𝓡 3) x₀ x₀ := ⟨_, rfl⟩
  obtain ⟨R, hR0, hR⟩ := Metric.isOpen_iff.1 (volume_target_open x₀) a
    (ha ▸ mem_extChartAt_target x₀)
  obtain ⟨r, hr0, hr⟩ : ∃ r, 0 < r ∧ 3 * r < R := ⟨R / 4, by positivity, by linarith⟩
  obtain ⟨Θ, hΘ, hΘ0, hdec⟩ := pressure_decomp a hr0
  have hKR := pressure_cube_ball (a := a) hr
  have hrR : ball a r ⊆ ball a R := (pressure_ball_cube a r).trans hKR
  have hpot := pressure_pot_joint x₀ hF hR
  have hG : ContDiffOn ℝ ∞ (fun z : ℝ × E => pressure_pot x₀ (F z.1) a z.2
      + pressure_cst x₀ (F z.1) S a Θ) (Ico 0 T ×ˢ ball a r) :=
    (hpot.mono (prod_mono_right hrR)).add
      ((pressure_cst_smooth x₀ hF hS hR (pressure_cube_compact a r) hKR hΘ).comp
        contDiffOn_fst fun z hz => hz.1)
  have hq := pressure_comp_chart x₀
    (G := fun t y => pressure_pot x₀ (F t) a y + pressure_cst x₀ (F t) S a Θ) hG
  have hW : IsOpen ((extChartAt (𝓡 3) x₀).source ∩ extChartAt (𝓡 3) x₀ ⁻¹' ball a r) :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (volume_source_open x₀) isOpen_ball
  refine ⟨_, hW, ⟨mem_extChartAt_source x₀, ha ▸ mem_ball_self hr0⟩,
    fun t x => pressure_pot x₀ (F t) a (extChartAt (𝓡 3) x₀ x) + pressure_cst x₀ (F t) S a Θ,
    hq, fun t ht => ?_⟩
  have hFt := hF.slice ht
  have hqt := hq.continuousOn.comp (f := fun x : M => (t, x))
    (s := (extChartAt (𝓡 3) x₀).source ∩ extChartAt (𝓡 3) x₀ ⁻¹' ball a r)
    (Continuous.continuousOn (by fun_prop)) fun x hx => ⟨ht, hx⟩
  refine ⟨hqt, fun x hx => ?_, fun f hf hfW => ?_⟩
  · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (extChartAt (𝓡 3) x₀).target, volume_psi x₀ y = x :=
      ⟨_, (extChartAt (𝓡 3) x₀).map_source hx.1, (extChartAt (𝓡 3) x₀).left_inv hx.1⟩
    have hyb : y ∈ ball a r := by
      have h1 := hx.2
      rwa [mem_preimage, (extChartAt (𝓡 3) x₀).right_inv hy] at h1
    exact pressure_grad_chart x₀
      (g := fun y => pressure_pot x₀ (F t) a y + pressure_cst x₀ (F t) S a Θ) hy
      ((pressure_pot_deriv x₀ hFt (h t ht) hR (hrR hyb)).add_const _)
  · have hp : ContDiffOn ℝ ∞ (pressure_pot x₀ (F t) a) (ball a R) :=
      hpot.comp (f := fun y : E => (t, y)) (contDiff_prodMk_right t).contDiffOn
        fun y hy => ⟨ht, hy⟩
    exact pressure_represent x₀ hFt (h t ht) hS hS' hR hr hp hΘ hΘ0 hdec hf hfW
      (pressure_cont_mul hW hqt hf.continuous hfW) fun x => rfl

end ClosedNS
