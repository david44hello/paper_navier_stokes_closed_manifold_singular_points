-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pressure.Cube
public import ClosedNS.Regular.Time

/-!
# Functions and fields with support in one chart

A function in a chart, divided by the volume density and extended by zero, times a coordinate
field, is a smooth vector field on the manifold. Its divergence is the partial derivative of the
function, again divided by the density.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

universe u

theorem pressure_supp_fderiv {K : Set E} (hK : IsClosed K) {g : E → ℝ} (hg : pressure_Supp K g)
    (v : E) : pressure_Supp K fun y => fderiv ℝ g y v := by
  refine ⟨(hg.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun y hy => ?_⟩
  have h1 : g =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hy] with z hz using hg.zero z hz
  rw [h1.fderiv_eq]
  simp

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

/-- A function in the chart as a function on the manifold, zero outside the chart. -/
def pressure_lift (x₀ : M) (g : E → ℝ) : M → ℝ :=
  (extChartAt (𝓡 3) x₀).source.indicator fun x => g (extChartAt (𝓡 3) x₀ x)

theorem pressure_lift_mem (x₀ : M) (g : E → ℝ) {x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) :
    pressure_lift x₀ g x = g (extChartAt (𝓡 3) x₀ x) := indicator_of_mem hx _

theorem pressure_lift_psi (x₀ : M) (g : E → ℝ) {y : E} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    pressure_lift x₀ g (volume_psi x₀ y) = g y := by
  rw [pressure_lift_mem x₀ g ((extChartAt (𝓡 3) x₀).map_target hy),
    (extChartAt (𝓡 3) x₀).right_inv hy]

theorem pressure_lift_notMem (x₀ : M) (g : E → ℝ) {x : M}
    (hx : x ∉ (extChartAt (𝓡 3) x₀).source) : pressure_lift x₀ g x = 0 := indicator_of_notMem hx _

theorem pressure_lift_near [T2Space M] (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 3) x₀).target) {g : E → ℝ} (h0 : ∀ y, y ∉ K → g y = 0) {x : M}
    (hx : x ∉ (extChartAt (𝓡 3) x₀).source) : ∀ᶠ y in 𝓝 x, pressure_lift x₀ g y = 0 := by
  have hc : IsCompact (volume_psi x₀ '' K) :=
    hK.image_of_continuousOn ((volume_psi_smooth x₀).continuousOn.mono hKt)
  have hx' : x ∈ (volume_psi x₀ '' K)ᶜ := by
    rintro ⟨y, hy, rfl⟩
    exact hx ((extChartAt (𝓡 3) x₀).map_target (hKt hy))
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx'] with z hz
  by_cases hzs : z ∈ (extChartAt (𝓡 3) x₀).source
  · rw [pressure_lift_mem x₀ g hzs]
    exact h0 _ fun h => hz ⟨_, h, (extChartAt (𝓡 3) x₀).left_inv hzs⟩
  · exact pressure_lift_notMem x₀ g hzs

theorem pressure_lift_smooth [T2Space M] (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 3) x₀).target) {g : E → ℝ}
    (hg : ContDiffOn ℝ ∞ g (extChartAt (𝓡 3) x₀).target) (h0 : ∀ y, y ∉ K → g y = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (pressure_lift x₀ g) := by
  intro x
  by_cases hx : x ∈ (extChartAt (𝓡 3) x₀).source
  · have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g (extChartAt (𝓡 3) x₀ x) :=
      contMDiffAt_iff_contDiffAt.2 (hg.contDiffAt
        ((volume_target_open x₀).mem_nhds ((extChartAt (𝓡 3) x₀).map_source hx)))
    refine (h1.comp x (volume_phi_smoothAt x₀ hx)).congr_of_eventuallyEq ?_
    filter_upwards [(volume_source_open x₀).mem_nhds hx] with z hz
    exact pressure_lift_mem x₀ g hz
  · exact contMDiffAt_const.congr_of_eventuallyEq (pressure_lift_near x₀ hK hKt h0 hx)

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- A function in the chart, divided by the density, as a function on the manifold. -/
def pressure_fun (x₀ : M) (g : E → ℝ) : M → ℝ :=
  pressure_lift x₀ fun y => g y / chartDensity x₀ y

/-- A function in the chart, divided by the density, times a coordinate field. -/
def pressure_field (x₀ : M) (g : E → ℝ) (i : Fin 3) : VF M :=
  fun x => pressure_fun x₀ g x • volume_e x₀ i x

section Smooth

variable [T2Space M] (x₀ : M) {K : Set E} (hK : IsCompact K)
  (hKt : K ⊆ (extChartAt (𝓡 3) x₀).target) {g : E → ℝ} (hg : pressure_Supp K g)

include hK hKt hg

theorem pressure_fun_smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (pressure_fun x₀ g) :=
  pressure_lift_smooth x₀ hK hKt (hg.smooth.contDiffOn.div (volume_density_smooth x₀)
    fun _ hy => (volume_density_pos x₀ hy).ne') fun y hy => by simp [hg.zero y hy]

theorem pressure_fun_near {x : M} (hx : x ∉ (extChartAt (𝓡 3) x₀).source) :
    ∀ᶠ y in 𝓝 x, pressure_fun x₀ g y = 0 :=
  pressure_lift_near x₀ hK hKt (fun y hy => by simp [hg.zero y hy]) hx

theorem pressure_field_smooth (i : Fin 3) : IsSmooth (pressure_field x₀ g i) := by
  intro x
  by_cases hx : x ∈ (extChartAt (𝓡 3) x₀).source
  · exact smooth_at_smul (pressure_fun_smooth x₀ hK hKt hg x) (volume_e_smoothAt x₀ i hx)
  · have h1 : smooth_At (0 : VF M) x :=
      Bundle.contMDiff_zeroSection ℝ (fun x : M => TangentSpace (𝓡 3) x) x
    refine smooth_at_congr h1 ?_
    filter_upwards [pressure_fun_near x₀ hK hKt hg hx] with y hy
    simp [pressure_field, hy]

/-- The divergence of a field in one coordinate direction. -/
theorem pressure_field_divg (i : Fin 3) :
    divg (pressure_field x₀ g i) = pressure_fun x₀ fun y => fderiv ℝ g y (pressure_v i) := by
  have hX := pressure_field_smooth x₀ hK hKt hg i
  funext x
  by_cases hx : x ∈ (extChartAt (𝓡 3) x₀).source
  · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (extChartAt (𝓡 3) x₀).target, volume_psi x₀ y = x :=
      ⟨_, (extChartAt (𝓡 3) x₀).map_source hx, (extChartAt (𝓡 3) x₀).left_inv hx⟩
    have h1 := volume_divg_coord x₀ hX hy
    have h2 : ∀ k : Fin 3, (fun z => chartDensity x₀ z *
        volume_c x₀ (pressure_field x₀ g i) k (volume_psi x₀ z))
        =ᶠ[𝓝 y] fun z => if k = i then g z else 0 := by
      intro k
      filter_upwards [(volume_target_open x₀).mem_nhds hy] with z hz
      have hp := (volume_density_pos x₀ hz).ne'
      have h3 : volume_c x₀ (pressure_field x₀ g i) k (volume_psi x₀ z)
          = g z / chartDensity x₀ z * pressure_v i k := by
        rw [volume_c, pressure_field, map_smul, pressure_fun, pressure_lift_psi x₀ _ hz,
          volume_e_psi x₀ i hz]
        have h4 := volume_dphi_D x₀ hz (pressure_v i)
        exact congrArg (fun w : E => ((g z / chartDensity x₀ z) • w) k) h4
      rw [h3]
      by_cases hki : k = i
      · subst hki; simp; field_simp
      · simp [hki]
    have h5 : ∑ k : Fin 3, fderiv ℝ (fun z => chartDensity x₀ z *
        volume_c x₀ (pressure_field x₀ g i) k (volume_psi x₀ z)) y
        (EuclideanSpace.single k (1 : ℝ)) = fderiv ℝ g y (pressure_v i) := by
      rw [Finset.sum_eq_single i]
      · rw [(h2 i).fderiv_eq]; simp
      · intro k _ hk
        rw [(h2 k).fderiv_eq]; simp [hk]
      · simp
    rw [h5] at h1
    rw [pressure_fun, pressure_lift_psi x₀ _ hy, h1,
      mul_div_cancel_left₀ _ (volume_density_pos x₀ hy).ne']
  · rw [pressure_fun, pressure_lift_notMem x₀ _ hx]
    refine volume_divg_of_zero hX ?_
    filter_upwards [pressure_fun_near x₀ hK hKt hg hx] with y hy
    simp [pressure_field, hy]

end Smooth

/-- The components of the one-form of a field in the chart. -/
def pressure_form (x₀ : M) (F : VF M) (i : Fin 3) (y : E) : ℝ :=
  ⟪F (volume_psi x₀ y), volume_e x₀ i (volume_psi x₀ y)⟫_ℝ

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

theorem pressure_field_pair (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 3) x₀).target) {g : E → ℝ} (hg : pressure_Supp K g) (i : Fin 3)
    {F : VF M} (hF : IsSmooth F) :
    l2In F (pressure_field x₀ g i) = ∫ y, g y * pressure_form x₀ F i y := by
  have h1 : ∫ y, g y * pressure_form x₀ F i y
      = ∫ y in (extChartAt (𝓡 3) x₀).target, g y * pressure_form x₀ F i y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hg.zero y fun h => hy (hKt h), zero_mul]).symm
  rw [h1, l2In, volume_integral_chart x₀
    (regular_inner_cont hF (pressure_field_smooth x₀ hK hKt hg i)) fun x hx => by
      rw [pressure_field, pressure_fun, pressure_lift_notMem x₀ _ hx, zero_smul, inner_zero_right]]
  refine setIntegral_congr_fun (volume_target_open x₀).measurableSet fun y hy => ?_
  have hp := (volume_density_pos x₀ hy).ne'
  rw [pressure_field, pressure_fun, pressure_lift_psi x₀ _ hy, real_inner_smul_right,
    pressure_form]
  field_simp

/-- The pairing of a smooth path of fields with a fixed field is smooth in time. -/
theorem pressure_pair_smooth {T : ℝ} {F : ℝ → VF M} (hF : JointSmooth (Ico 0 T) F) {X : VF M}
    (hX : IsSmooth X) : ContDiffOn ℝ ∞ (fun t => l2In (F t) X) (Ico 0 T) := by
  have key : ∀ n : ℕ, ∀ F : ℝ → VF M, JointSmooth (Ico 0 T) F →
      ContDiffOn ℝ n (fun t => l2In (F t) X) (Ico 0 T) := by
    intro n
    induction n with
    | zero =>
      intro F hF
      rw [Nat.cast_zero, contDiffOn_zero]
      exact regular_l2In_cont hF (regular_const hX)
    | succ n ih =>
      intro F hF
      have h1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => l2In (F t) X)
          (l2In (fun x => derivWithin (fun s => F s x) (Ico 0 T) t) X) (Ico 0 T) t := by
        intro t ht
        have h2 := regular_l2In_deriv hF (regular_const (T := T) hX) ht
        have h3 : l2In (F t) (fun x => derivWithin (fun _ : ℝ => X x) (Ico 0 T) t) = 0 := by
          simp [l2In]
        rwa [h3, add_zero] at h2
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 T)]
      refine ⟨fun t ht => (h1 t ht).differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
      refine (ih _ hF.deriv).congr fun t ht => ?_
      exact (h1 t ht).derivWithin (uniqueDiffOn_Ico 0 T t ht)
  exact contDiffOn_infty.2 fun n => key n F hF

/-- A linear choice of a smooth field with a given divergence. -/
theorem pressure_section : ∃ S : (M → ℝ) →ₗ[ℝ] VF M, (∀ f, IsSmooth (S f)) ∧
    ∀ X : VF M, IsSmooth X → divg (S (divg X)) = divg X := by
  let 𝒳 : Submodule ℝ (VF M) :=
    { carrier := {X | IsSmooth X}
      zero_mem' := sol_zero.1
      add_mem' := fun ha hb => ContMDiff.add_section ha hb
      smul_mem' := fun r _ ha => ContMDiff.const_smul_section (a := r) ha }
  let d : 𝒳 →ₗ[ℝ] (M → ℝ) :=
    { toFun := fun X => divg X.1
      map_add' := fun X Y => funext fun x =>
        volume_divg_add (volume_diffAt_of_smooth X.2 x) (volume_diffAt_of_smooth Y.2 x)
      map_smul' := fun r X => funext fun x => by
        have h := volume_divg_smul (f := fun _ => r) (volume_diffAt_of_smooth X.2 x)
          mdifferentiableAt_const
        have h2 : mvfderiv (𝓡 3) (fun _ : M => r) x (X.1 x) = 0 := by
          rw [mvfderiv_const]
          rfl
        rw [h2, add_zero] at h
        exact h }
  obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨S, hS⟩ := s.exists_extend
  refine ⟨𝒳.subtype ∘ₗ S, fun f => (S f).2, fun X hX => ?_⟩
  have h1 : S (d ⟨X, hX⟩) = s (d.rangeRestrict ⟨X, hX⟩) :=
    congrArg (fun L => L (d.rangeRestrict ⟨X, hX⟩)) hS
  have h2 : d.rangeRestrict (s (d.rangeRestrict ⟨X, hX⟩)) = d.rangeRestrict ⟨X, hX⟩ :=
    congrArg (fun L => L (d.rangeRestrict ⟨X, hX⟩)) hs
  have h3 := congrArg Subtype.val h2
  change d (S (d ⟨X, hX⟩)) = d ⟨X, hX⟩
  rw [h1]
  exact h3

end ClosedNS
