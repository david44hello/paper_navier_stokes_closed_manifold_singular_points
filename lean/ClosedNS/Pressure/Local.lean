-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pressure.Form

/-!
# The local potential

Let `F` be a smooth path of fields that are orthogonal to the smooth solenoidal fields. Then
`div X ↦ - ⟪F, X⟫` is a well-defined linear functional on divergences. A linear choice `S` of a
field with given divergence extends it to all functions. Near every point the functional is given by
a smooth function, and this function is a potential of `F`.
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

/-- The potential of a field in the chart, by integrals over the segments from `a`. -/
def pressure_pot (x₀ : M) (F : VF M) (a y : E) : ℝ :=
  ∫ s in Icc (0 : ℝ) 1, pressure_oneform (pressure_form x₀ F) (AffineMap.lineMap a y s) (y - a)

theorem pressure_line_mem {a y : E} {R s : ℝ} (hy : y ∈ ball a R) (hs : s ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap a y s ∈ ball a R :=
  (convex_ball a R).lineMap_mem (mem_ball_self (pos_of_mem_ball hy)) hy hs

theorem pressure_pot_integrand (x₀ : M) {T : ℝ} {F : ℝ → VF M} (hF : JointSmooth (Ico 0 T) F)
    {a : E} {R : ℝ} (hR : ball a R ⊆ (extChartAt (𝓡 3) x₀).target) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun w : (ℝ × E) × ℝ =>
      pressure_form x₀ (F w.1.1) i (AffineMap.lineMap a w.1.2 w.2) * (w.1.2 - a) i)
      ((Ico 0 T ×ˢ ball a R) ×ˢ Icc 0 1) := by
  have h1 : ContDiff ℝ ∞ fun w : (ℝ × E) × ℝ => (w.1.2 - a) i :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp (contDiff_fst.snd.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun w : (ℝ × E) × ℝ =>
      ((w.1.1, AffineMap.lineMap a w.1.2 w.2) : ℝ × E) := by
    simp only [AffineMap.lineMap_apply_module]
    exact contDiff_fst.fst.prodMk (((contDiff_const.sub contDiff_snd).smul contDiff_const).add
      (contDiff_snd.smul contDiff_fst.snd))
  have h3 := ContDiffOn.comp (g := fun z : ℝ × E => pressure_form x₀ (F z.1) i z.2)
    (pressure_form_joint x₀ hF i) (h2.contDiffOn (s := (Ico 0 T ×ˢ ball a R) ×ˢ Icc 0 1))
    fun w hw => ⟨hw.1.1, hR (pressure_line_mem hw.1.2 hw.2)⟩
  exact h3.mul h1.contDiffOn

/-- The potential is smooth in time and space. -/
theorem pressure_pot_joint (x₀ : M) {T : ℝ} {F : ℝ → VF M} (hF : JointSmooth (Ico 0 T) F) {a : E}
    {R : ℝ} (hR : ball a R ⊆ (extChartAt (𝓡 3) x₀).target) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => pressure_pot x₀ (F z.1) a z.2) (Ico 0 T ×ˢ ball a R) := by
  have h1 : ContDiffOn ℝ ∞ (fun w : (ℝ × E) × ℝ =>
      ∑ i, pressure_form x₀ (F w.1.1) i (AffineMap.lineMap a w.1.2 w.2) * (w.1.2 - a) i)
      ((Ico 0 T ×ˢ ball a R) ×ˢ Icc 0 1) :=
    ContDiffOn.sum fun i _ => pressure_pot_integrand x₀ hF hR i
  have h2 : (fun z : ℝ × E => pressure_pot x₀ (F z.1) a z.2) = fun z : ℝ × E =>
      ∫ s in Icc (0 : ℝ) 1, ∑ i, pressure_form x₀ (F z.1) i (AffineMap.lineMap a z.2 s)
        * (z.2 - a) i := by
    funext z
    simp only [pressure_pot, pressure_oneform_apply]
  rw [h2]
  exact pressure_param (μ := volume) ((convex_Ico 0 T).prod (convex_ball a R))
    ((uniqueDiffOn_Ico 0 T).prod isOpen_ball.uniqueDiffOn) (uniqueDiffOn_Icc zero_lt_one)
    isCompact_Icc Subset.rfl h1

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The functional `f ↦ - ⟪F, S f⟫`. -/
def pressure_fnl {F : VF M} (hF : IsSmooth F) {S : (M → ℝ) →ₗ[ℝ] VF M} (hS : ∀ f, IsSmooth (S f)) :
    (M → ℝ) →ₗ[ℝ] ℝ where
  toFun f := - l2In F (S f)
  map_add' f g := by rw [map_add, pressure_l2_add hF (hS f) (hS g)]; ring
  map_smul' r f := by rw [map_smul, pressure_l2_smul, RingHom.id_apply, smul_eq_mul]; ring

section Fixed

variable (x₀ : M) {F : VF M} (hF : IsSmooth F) (h : ∀ φ : Sol M, l2In F φ.1 = 0)
  {S : (M → ℝ) →ₗ[ℝ] VF M} (hS : ∀ f, IsSmooth (S f))
  (hS' : ∀ X : VF M, IsSmooth X → divg (S (divg X)) = divg X)
  {a : E} {R r : ℝ} (hR : ball a R ⊆ (extChartAt (𝓡 3) x₀).target) (hr : 3 * r < R)

include hF h hR in
theorem pressure_pot_deriv {y : E} (hy : y ∈ ball a R) :
    HasFDerivAt (pressure_pot x₀ F a) (pressure_oneform (pressure_form x₀ F) y) y :=
  pressure_poincare (fun i => (pressure_form_smooth x₀ hF i).mono hR)
    (fun _ hy i j => pressure_closed x₀ hF h (hR hy) i j) hy

include hF h hR in
theorem pressure_pot_partial {y : E} (hy : y ∈ ball a R) (i : Fin 3) :
    fderiv ℝ (pressure_pot x₀ F a) y (pressure_v i) = pressure_form x₀ F i y := by
  rw [(pressure_pot_deriv x₀ hF h hR hy).fderiv, pressure_oneform_apply,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

include hF h hS' hR hr in
/-- The functional on functions with support in a cube is given by the potential plus a constant. -/
theorem pressure_fnl_eq (hp : ContDiffOn ℝ ∞ (pressure_pot x₀ F a) (ball a R)) {Θ : E → ℝ}
    (hΘ : pressure_Supp (pressure_cube a r) Θ) (hΘ0 : 0 < ∫ y, Θ y)
    {g : E → ℝ} (hg : pressure_Supp (pressure_cube a r) g)
    (hdec : ∃ (c : ℝ) (k : Fin 3 → E → ℝ), (∀ i, pressure_Supp (pressure_cube a r) (k i)) ∧
        ∀ y, g y = c * Θ y + ∑ i, fderiv ℝ (k i) y (pressure_v i)) :
    pressure_fnl hF hS (pressure_fun x₀ g) = ∫ y, (pressure_pot x₀ F a y
      + (pressure_fnl hF hS (pressure_fun x₀ Θ) - ∫ y, pressure_pot x₀ F a y * Θ y) / ∫ y, Θ y)
        * g y := by
  obtain ⟨c, k, hk, he⟩ := hdec
  have hK := pressure_cube_compact a r
  have hKR := pressure_cube_ball (a := a) hr
  have hKt := hKR.trans hR
  have hdk : ∀ i, pressure_Supp (pressure_cube a r) fun y => fderiv ℝ (k i) y (pressure_v i) :=
    fun i => pressure_supp_fderiv hK.isClosed (hk i) _
  have hm : ∀ {g}, pressure_Supp (pressure_cube a r) g →
      Integrable fun y => pressure_pot x₀ F a y * g y := fun {g} hg => by
    simpa only [mul_comm] using
      pressure_supp_int hK (pressure_supp_mul isOpen_ball hK.isClosed hKR hg hp)
  have h1 : pressure_fun x₀ g = c • pressure_fun x₀ Θ
      + ∑ i, divg (pressure_field x₀ (k i) i) := by
    simp_rw [pressure_field_divg x₀ hK hKt (hk _)]
    funext x
    rw [Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
    by_cases hx : x ∈ (extChartAt (𝓡 3) x₀).source
    · simp only [pressure_fun, pressure_lift_mem x₀ _ hx, he, smul_eq_mul, add_div,
        Finset.sum_div, mul_div_assoc]
    · simp [pressure_fun, pressure_lift_notMem x₀ _ hx]
  have h2 : ∀ i, pressure_fnl hF hS (divg (pressure_field x₀ (k i) i))
      = ∫ y, pressure_pot x₀ F a y * fderiv ℝ (k i) y (pressure_v i) := by
    intro i
    have hX := pressure_field_smooth x₀ hK hKt (hk i) i
    have h3 : l2In F (S (divg (pressure_field x₀ (k i) i))) = l2In F (pressure_field x₀ (k i) i) :=
      pressure_l2_congr hF h (hS _) hX (hS' _ hX)
    have h4 := pressure_parts isOpen_ball hK hKR (hk i) hp (pressure_v i)
    change - l2In F (S (divg (pressure_field x₀ (k i) i))) = _
    rw [h3, pressure_field_pair x₀ hK hKt (hk i) i hF]
    simp_rw [mul_comm (pressure_pot x₀ F a _)]
    rw [h4, neg_inj]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ pressure_cube a r
    · simp only [pressure_pot_partial x₀ hF h hR (hKR hy)]
    · simp only [(hk i).zero y hy, zero_mul]
  have h5 : ∫ y, pressure_pot x₀ F a y * g y = c * (∫ y, pressure_pot x₀ F a y * Θ y)
      + ∑ i, ∫ y, pressure_pot x₀ F a y * fderiv ℝ (k i) y (pressure_v i) := by
    rw [← integral_const_mul, ← integral_finsetSum _ fun i _ => hm (hdk i),
      ← integral_add ((hm hΘ).const_mul c) (integrable_finsetSum _ fun i _ => hm (hdk i))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [he y, mul_add, Finset.mul_sum]
    ring
  have h6 : ∫ y, g y = c * ∫ y, Θ y := by
    have h7 : ∀ i, ∫ y, fderiv ℝ (k i) y (pressure_v i) = 0 := fun i =>
      volume_integral_partial (hk i).smooth (HasCompactSupport.intro hK (hk i).zero) _
    simp_rw [he]
    rw [integral_add ((pressure_supp_int hK hΘ).const_mul c)
      (integrable_finsetSum _ fun i _ => pressure_supp_int hK (hdk i)),
      integral_finsetSum _ fun i _ => pressure_supp_int hK (hdk i), integral_const_mul]
    simp [h7]
  simp_rw [add_mul]
  rw [integral_add (hm hg) ((pressure_supp_int hK hg).const_mul _), integral_const_mul, h5, h6, h1,
    map_add, map_smul, map_sum]
  simp_rw [h2]
  rw [smul_eq_mul]
  field_simp
  ring

end Fixed

end ClosedNS
