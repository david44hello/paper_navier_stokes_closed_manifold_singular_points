-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartCalc.Fields

/-!
# The covariant derivative and the divergence in a scaled chart

The covariant derivative of a field is the ordinary derivative of its components plus the
Christoffel symbols. The volume density times the divergence is the flat divergence of the
density times the components.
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

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- The Christoffel symbols: the components of the covariant derivative of the coordinate field
`v` in the direction `w`. -/
def chartCalc_Gam (ρ : ℝ) (Φ : E → M) (y v w : E) : E :=
  chartCalc_Di Φ y (nabla (chartCalc_e ρ Φ v) (Φ y) (chartCalc_D Φ y w))

theorem chartCalc_D_Gam (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (v w : E) :
    chartCalc_D Φ y (chartCalc_Gam ρ Φ y v w)
      = nabla (chartCalc_e ρ Φ v) (Φ y) (chartCalc_D Φ y w) :=
  chartCalc_D_Di h hy _

theorem chartCalc_Gam_symm (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (v w : E) : chartCalc_Gam ρ Φ y v w = chartCalc_Gam ρ Φ y w v := by
  rw [chartCalc_Gam, chartCalc_symm h hy, chartCalc_Gam]

theorem chartCalc_inner_G_ge (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (v : E) :
    3 / 4 * ‖v‖ ^ 2 ≤ ⟪G y v, v⟫_ℝ ∧ ⟪G y v, v⟫_ℝ ≤ 5 / 4 * ‖v‖ ^ 2 := by
  have h1 : ⟪G y v, v⟫_ℝ = ⟪(G y - 1) v, v⟫_ℝ + ‖v‖ ^ 2 := by
    rw [_root_.sub_apply, inner_sub_left, ← real_inner_self_eq_norm_sq]
    simp
  have h2 : |⟪(G y - 1) v, v⟫_ℝ| ≤ 1 / 4 * ‖v‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h3 := (G y - 1).le_of_opNorm_le (h.small y hy) v
    nlinarith [norm_nonneg v]
  have h4 := abs_le.1 h2
  constructor <;> linarith [h4.1, h4.2]

/-- The size of the Christoffel symbols. -/
theorem chartCalc_Gam_norm (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (v w : E) : ‖chartCalc_Gam ρ Φ y v w‖ ≤ 2 * (A * ℓ) * ‖v‖ * ‖w‖ := by
  set q := chartCalc_Gam ρ Φ y v w with hq
  have h1 := chartCalc_koszul h hy v w q
  rw [← chartCalc_D_Gam h hy, ← hq, chartCalc_metric h hy] at h1
  have hl : 0 < ℓ ^ 2 := pow_pos h.scale_pos 2
  have h2 := (chartCalc_inner_G_ge h hy q).1
  have hb : ∀ a b c : E, |⟪fderiv ℝ G y a b, c⟫_ℝ| ≤ A * ℓ * ‖a‖ * ‖b‖ * ‖c‖ := by
    intro a b c
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg c))
    refine ((fderiv ℝ G y a).le_opNorm b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg b))
    exact (fderiv ℝ G y).le_of_opNorm_le (h.deriv_one y hy) a
  have b1 := (abs_le.1 (hb w v q)).2
  have b2 := (abs_le.1 (hb v w q)).2
  have b3 := (abs_le.1 (hb q v w)).1
  have h3 : 2 * ⟪G y q, q⟫_ℝ = ⟪fderiv ℝ G y w v, q⟫_ℝ + ⟪fderiv ℝ G y v w, q⟫_ℝ
      - ⟪fderiv ℝ G y q v, w⟫_ℝ := by
    have h4 : ℓ ^ 2 * (2 * ⟪G y q, q⟫_ℝ) = ℓ ^ 2 * (⟪fderiv ℝ G y w v, q⟫_ℝ
      + ⟪fderiv ℝ G y v w, q⟫_ℝ - ⟪fderiv ℝ G y q v, w⟫_ℝ) := by linarith
    exact mul_left_cancel₀ hl.ne' h4
  have h5 : ‖q‖ * ‖q‖ ≤ 2 * (A * ℓ) * ‖v‖ * ‖w‖ * ‖q‖ := by
    have hpos : 0 ≤ A * ℓ * ‖v‖ * ‖w‖ * ‖q‖ := by
      have := h.const_pos
      have := h.scale_pos
      positivity
    nlinarith
  rcases (norm_nonneg q).eq_or_lt with h0 | h0
  · rw [← h0]
    have := h.const_pos
    have := h.scale_pos
    positivity
  · exact le_of_mul_le_mul_right h5 h0

theorem chartCalc_nabla_sum {ι : Type*} (s : Finset ι) {u : ι → VF M} {x : M}
    (hu : ∀ i ∈ s, volume_DiffAt (u i) x) :
    nabla (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, nabla (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact volume_nabla_zero x
  | insert a s ha ih =>
    have h1 : (fun y => ∑ i ∈ insert a s, u i y) = u a + fun y => ∑ i ∈ s, u i y := by
      funext y
      simp [Finset.sum_insert ha]
    rw [h1, volume_nabla_add (hu a (by simp))
      (volume_diffAt_sum s fun i hi => hu i (by simp [hi])), Finset.sum_insert ha,
      ih fun i hi => hu i (by simp [hi])]

/-- The covariant derivative of a field with components `c` in the chart. -/
theorem chartCalc_nabla (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} {c : E → E} {y : E}
    (hy : y ∈ ball 0 ρ) (hu : volume_DiffAt u (Φ y)) (hc : DifferentiableAt ℝ c y)
    (huc : ∀ z ∈ ball 0 ρ, u (Φ z) = chartCalc_D Φ z (c z)) (v : E) :
    nabla u (Φ y) (chartCalc_D Φ y v)
      = chartCalc_D Φ y (fderiv ℝ c y v + chartCalc_Gam ρ Φ y v (c y)) := by
  let f : Fin 3 → M → ℝ := fun k x => c (chartCalc_inv ρ Φ x) k
  have hfy : ∀ k, ∀ z ∈ ball (0 : E) ρ, f k (Φ z) = c z k := fun k z hz => by
    simp only [f, chartCalc_inv_left h hz]
  have hck : ∀ k, DifferentiableAt ℝ (fun z => c z k) y := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k : E →L[ℝ] ℝ).differentiableAt.comp y hc
  have hf : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (f k) (Φ y) := by
    intro k
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => c z k) (chartCalc_inv ρ Φ (Φ y)) := by
      rw [chartCalc_inv_left h hy]
      exact (hck k).mdifferentiableAt
    exact h1.comp (Φ y) ((chartCalc_inv_smoothAt h hy).mdifferentiableAt (by simp))
  have hdf : ∀ k, mvfderiv (𝓡 3) (f k) (Φ y) (chartCalc_D Φ y v) = fderiv ℝ c y v k := by
    intro k
    rw [← chartCalc_fderiv_comp h hy (hf k)]
    have h1 : (fun z => f k (Φ z)) =ᶠ[𝓝 y] fun z => c z k := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using hfy k z hz
    rw [h1.fderiv_eq]
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) k : E →L[ℝ] ℝ).hasFDerivAt.comp y
      hc.hasFDerivAt).fderiv
    exact congrArg (fun L => L v) h2
  have hev : ∀ᶠ x in 𝓝 (Φ y), u x = ∑ k, f k x • chartCalc_e ρ Φ (Flat.ee k) x := by
    refine chartCalc_eventually h hy ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [huc z hz]
    conv_lhs => rw [← chartCalc_sum_ee (c z), map_sum]
    simp only [hfy _ z hz, chartCalc_e_apply h hz, map_smul]
  have hs : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      volume_DiffAt (fun x => f k x • chartCalc_e ρ Φ (Flat.ee k) x) (Φ y) :=
    fun k _ => volume_diffAt_smul (chartCalc_e_diffAt h hy _) (hf k)
  rw [volume_nabla_congr hu (volume_diffAt_sum _ hs) hev, chartCalc_nabla_sum _ hs,
    _root_.sum_apply]
  simp only [volume_nabla_smul (chartCalc_e_diffAt h hy _) (hf _), hdf, hfy _ y hy,
    chartCalc_e_apply h hy, chartCalc_symm h hy _ v]
  rw [map_add, chartCalc_D_Gam h hy, Finset.sum_add_distrib, add_comm]
  conv_rhs => rw [← chartCalc_sum_ee (fderiv ℝ c y v), ← chartCalc_sum_ee (c y)]
  simp only [map_sum, map_smul]

/-- The coordinate vectors are a basis of the tangent space. -/
theorem chartCalc_exists_basis (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (Φ y)),
      (∀ i, b i = chartCalc_D Φ y (Flat.ee i)) ∧
      ∀ w i, b.repr (chartCalc_D Φ y w) i = w i := by
  obtain ⟨e₀, he⟩ := h.invertible y hy
  let e : E ≃L[ℝ] TangentSpace (𝓡 3) (Φ y) := e₀
  have he' : ∀ v : E, chartCalc_D Φ y v = e v := fun v => by rw [chartCalc_D, ← he]; rfl
  refine ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map e.toLinearEquiv, fun i => ?_,
    fun w i => ?_⟩
  · rw [he']
    simp [Flat.ee]
  · rw [he']
    simp

/-- The divergence as a trace in the coordinate frame. -/
theorem chartCalc_divg_trace (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (u : VF M) {S : E → E}
    (hS : ∀ v, nabla u (Φ y) (chartCalc_D Φ y v) = chartCalc_D Φ y (S v)) :
    divg u (Φ y) = ∑ i, S (Flat.ee i) i := by
  obtain ⟨b, hb, hr⟩ := chartCalc_exists_basis h hy
  rw [volume_divg_trace, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb, ContinuousLinearMap.coe_coe, hS, hr]

theorem chartCalc_divg_e (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (w : E) :
    divg (chartCalc_e ρ Φ w) (Φ y) = ∑ i, chartCalc_Gam ρ Φ y w (Flat.ee i) i :=
  chartCalc_divg_trace h hy _ fun v => (chartCalc_D_Gam h hy w v).symm

/-- The divergence of a field is the flat divergence of its components plus a term without
derivatives. -/
theorem chartCalc_divg (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} {c : E → E} {y : E}
    (hy : y ∈ ball 0 ρ) (hu : volume_DiffAt u (Φ y)) (hc : DifferentiableAt ℝ c y)
    (huc : ∀ z ∈ ball 0 ρ, u (Φ z) = chartCalc_D Φ z (c z)) :
    divg u (Φ y) = Flat.divg c y + divg (chartCalc_e ρ Φ (c y)) (Φ y) := by
  rw [chartCalc_divg_trace h hy u (chartCalc_nabla h hy hu hc huc), chartCalc_divg_e h hy,
    Flat.divg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.add_apply, chartCalc_Gam_symm h hy]

theorem chartCalc_det_pos (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    0 < LinearMap.det (G y : E →ₗ[ℝ] E) :=
  lt_of_lt_of_le (by norm_num) (chartCalc_det_bounds (h.symm y hy) (h.small y hy)).1

theorem chartCalc_det_smooth (h : IsScaledChart p ℓ ρ A Φ G) :
    ContDiffOn ℝ ∞ (fun y => LinearMap.det (G y : E →ₗ[ℝ] E)) (ball 0 ρ) := by
  have h1 : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun y => G y (Flat.ee j) i) (ball 0 ρ) :=
    fun i j => (((EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ E (Flat.ee j))).contDiff).comp_contDiffOn h.smooth_G
  simp only [chartCalc_det_eq, Matrix.det_fin_three, Matrix.of_apply]
  fun_prop

theorem chartCalc_dens_smooth (h : IsScaledChart p ℓ ρ A Φ G) :
    ContDiffOn ℝ ∞ (dens G) (ball 0 ρ) := fun y hy =>
  (chartCalc_det_smooth h y hy).sqrt (chartCalc_det_pos h hy).ne'

theorem chartCalc_dens_diffAt (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    DifferentiableAt ℝ (dens G) y :=
  ((chartCalc_dens_smooth h).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)

theorem chartCalc_dens_pos (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    0 < dens G y := Real.sqrt_pos.2 (chartCalc_det_pos h hy)

/-- The logarithmic derivative of the density is the divergence of the coordinate field. -/
theorem chartCalc_dens_deriv (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (k : E) :
    fderiv ℝ (dens G) y k = dens G y * divg (chartCalc_e ρ Φ k) (Φ y) := by
  have hl : ℓ ^ 2 ≠ 0 := (pow_pos h.scale_pos 2).ne'
  let g : E → Matrix (Fin 3) (Fin 3) ℝ := fun z => Matrix.of fun i j => G z (Flat.ee j) i
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i l => chartCalc_Gam ρ Φ y (Flat.ee i) k l
  have hgd : ∀ i j, HasFDerivAt (fun z => g z i j)
      (((EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ E (Flat.ee j))).comp (fderiv ℝ G y)) y := fun i j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ E (Flat.ee j))).hasFDerivAt.comp y
      (chartCalc_G_diffAt h hy).hasFDerivAt
  have hsym : ∀ i j, g y i j = g y j i := by
    intro i j
    have h1 := h.symm y hy (Flat.ee j) (Flat.ee i)
    rw [chartCalc_inner_ee, real_inner_comm, chartCalc_inner_ee] at h1
    exact h1
  have hdet := volume_det_deriv (fun i j => (hgd i j).differentiableAt) k B (by
    intro i j
    rw [(hgd i j).fderiv]
    have h1 := chartCalc_metric_deriv h hy (Flat.ee j) (Flat.ee i) k
    rw [← chartCalc_D_Gam h hy, ← chartCalc_D_Gam h hy, chartCalc_metric h hy,
      chartCalc_metric h hy, ← mul_add] at h1
    have h2 := mul_left_cancel₀ hl h1
    rw [chartCalc_inner_ee] at h2
    change fderiv ℝ G y k (Flat.ee j) i = _
    rw [h2, h.symm y hy, chartCalc_inner, chartCalc_inner]
    simp only [Fin.sum_univ_three]
    rw [hsym i 0, hsym i 1, hsym i 2]
    simp only [B, g, Matrix.of_apply]
    ring)
  have hdg : ∀ z, (g z).det = LinearMap.det (G z : E →ₗ[ℝ] E) := fun z =>
    (chartCalc_det_eq (G z)).symm
  simp only [hdg] at hdet
  have htr : divg (chartCalc_e ρ Φ k) (Φ y) = ∑ i, B i i := by
    rw [chartCalc_divg_e h hy]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [chartCalc_Gam_symm h hy]
    rfl
  have hpos := chartCalc_det_pos h hy
  have hdd : DifferentiableAt ℝ (fun z => LinearMap.det (G z : E →ₗ[ℝ] E)) y :=
    ((chartCalc_det_smooth h).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have h2 : dens G = fun z => √(LinearMap.det (G z : E →ₗ[ℝ] E)) := rfl
  rw [h2, fderiv_sqrt hdd hpos.ne', smul_apply, hdet, htr, smul_eq_mul]
  have h3 := Real.sq_sqrt hpos.le
  have h4 := (Real.sqrt_pos.2 hpos).ne'
  field_simp
  rw [h3, mul_comm]

/-- The coordinate formula for the divergence. -/
theorem chartCalc_divg_dens (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} {c : E → E} {y : E}
    (hy : y ∈ ball 0 ρ) (hu : volume_DiffAt u (Φ y)) (hc : DifferentiableAt ℝ c y)
    (huc : ∀ z ∈ ball 0 ρ, u (Φ z) = chartCalc_D Φ z (c z)) (a : ℝ) :
    Flat.divg (fun z => (a * dens G z) • c z) y = a * dens G y * divg u (Φ y) := by
  have hd := ((chartCalc_dens_diffAt h hy).hasFDerivAt.const_mul a).smul hc.hasFDerivAt
  have h1 : ∑ i, fderiv ℝ (dens G) y (Flat.ee i) * c y i = fderiv ℝ (dens G) y (c y) := by
    conv_rhs => rw [← chartCalc_sum_ee (c y), map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  rw [chartCalc_divg h hy hu hc huc, mul_add, mul_assoc a _ (divg _ _),
    ← chartCalc_dens_deriv h hy, ← h1, Flat.divg, Flat.divg, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : fderiv ℝ (fun z => (a * dens G z) • c z) y = _ := hd.fderiv
  rw [h2]
  simp
  ring

end ClosedNS
