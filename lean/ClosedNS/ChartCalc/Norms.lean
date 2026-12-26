-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartCalc.Calc

/-!
# Two-forms and norms in a scaled chart

The two-form of a field is the curl of the dual one-form in the chart. The inner product of
two-forms and the norm of an endomorphism are written in the coordinate frame.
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

/-- The two-form of a field with components `c`: the curl of the dual one-form `ℓ² G c`. -/
theorem chartCalc_rot (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} {c : E → E} {y : E}
    (hy : y ∈ ball 0 ρ) (hu : volume_DiffAt u (Φ y)) (hc : DifferentiableAt ℝ c y)
    (huc : ∀ z ∈ ball 0 ρ, u (Φ z) = chartCalc_D Φ z (c z)) (v w : E) :
    ⟪rot u (Φ y) (chartCalc_D Φ y v), chartCalc_D Φ y w⟫_ℝ
      = ⟪cross (Flat.curl (fun z => ℓ ^ 2 • G z (c z)) y) v, w⟫_ℝ := by
  have hβ : DifferentiableAt ℝ (fun z => ℓ ^ 2 • G z (c z)) y :=
    ((chartCalc_G_diffAt h hy).clm_apply hc).fun_const_smul _
  have key : ∀ a b : E, ⟪fderiv ℝ (fun z => ℓ ^ 2 • G z (c z)) y a, b⟫_ℝ
      = ⟪nabla u (Φ y) (chartCalc_D Φ y a), chartCalc_D Φ y b⟫_ℝ
        + ⟪u (Φ y), nabla (chartCalc_e ρ Φ b) (Φ y) (chartCalc_D Φ y a)⟫_ℝ := by
    intro a b
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
        (fun x => ⟪u x, chartCalc_e ρ Φ b x⟫_ℝ) (Φ y) :=
      MDifferentiableAt.inner_bundle hu (chartCalc_e_diffAt h hy b)
    have h3 := chartCalc_fderiv_comp h hy h2 a
    have h1 : (fun z => (fun x => ⟪u x, chartCalc_e ρ Φ b x⟫_ℝ) (Φ z))
        =ᶠ[𝓝 y] fun z => innerSL ℝ b (ℓ ^ 2 • G z (c z)) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      simp only [chartCalc_e_apply h hz, huc z hz, chartCalc_metric h hz]
      rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
    rw [h1.fderiv_eq, volume_metric hu (chartCalc_e_diffAt h hy b), chartCalc_e_apply h hy] at h3
    rw [← h3]
    have h4 := ((innerSL ℝ b).hasFDerivAt.comp y hβ.hasFDerivAt).fderiv
    have h5 := congrArg (fun L => L a) h4
    refine (Eq.trans ?_ h5.symm)
    exact (real_inner_comm _ _)
  rw [chartCalc_curl, key v w, key w v, chartCalc_symm h hy w v, rot, _root_.sub_apply,
    inner_sub_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm (chartCalc_D Φ y v)]
  ring

/-- The orthonormal basis of the tangent space, with its components in the chart. -/
theorem chartCalc_frame (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) (Φ y))) (a : Fin 3 → E),
      (∀ i, b i = chartCalc_D Φ y (a i)) ∧
      (∀ i j, ℓ ^ 2 * ⟪G y (a i), a j⟫_ℝ = if i = j then 1 else 0) ∧
      ∀ {R : Type} [AddCommMonoid R] (F : TangentSpace (𝓡 3) (Φ y) → R),
        ∑ i, F (frame (Φ y) i) = ∑ i, F (b i) := by
  have hn : Module.finrank ℝ (TangentSpace (𝓡 3) (Φ y)) = 3 := by
    change Module.finrank ℝ E = 3
    simp
  let b := (frame (Φ y)).reindex (finCongr hn)
  have hb : ∀ i, b i = chartCalc_D Φ y (chartCalc_Di Φ y (b i)) :=
    fun i => (chartCalc_D_Di h hy _).symm
  refine ⟨b, fun i => chartCalc_Di Φ y (b i), hb, fun i j => ?_, fun F => ?_⟩
  · rw [← chartCalc_metric h hy, ← hb, ← hb]
    exact orthonormal_iff_ite.1 b.orthonormal i j
  · rw [← Equiv.sum_comp (finCongr hn)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b]

/-- The inner product of two two-forms that are given in the chart by vectors `s` and `t`. -/
theorem chartCalc_twoInner (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    {S T : TangentSpace (𝓡 3) (Φ y) →L[ℝ] TangentSpace (𝓡 3) (Φ y)} {s t : E}
    (hS : ∀ v w, ⟪S (chartCalc_D Φ y v), chartCalc_D Φ y w⟫_ℝ = ⟪cross s v, w⟫_ℝ)
    (hT : ∀ v w, ⟪T (chartCalc_D Φ y v), chartCalc_D Φ y w⟫_ℝ = ⟪cross t v, w⟫_ℝ) :
    twoInner S T = (ℓ ^ 4)⁻¹ * (dens G y ^ 2)⁻¹ * ⟪G y s, t⟫_ℝ := by
  obtain ⟨b, a, hb, ha, hsum⟩ := chartCalc_frame h hy
  have hl := h.scale_pos.ne'
  have hd := chartCalc_det_pos h hy
  have h1 : ∀ i, ⟪S (b i), T (b i)⟫_ℝ = ∑ j, ⟪cross s (a i), a j⟫_ℝ * ⟪cross t (a i), a j⟫_ℝ := by
    intro i
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (T (b i)), hb i, hb j, hS, hT]
  have h2 := chartCalc_two_form (T := ℓ ^ 2 • G y) (a := a) (fun i j => by
    rw [_root_.smul_apply, real_inner_smul_left]
    exact ha i j) s t
  have h3 : LinearMap.det ((ℓ ^ 2 • G y : E →L[ℝ] E) : E →ₗ[ℝ] E)
      = (ℓ ^ 2) ^ 3 * LinearMap.det (G y : E →ₗ[ℝ] E) := by
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp
  rw [twoInner, hsum fun e => ⟪S e, T e⟫_ℝ, Finset.sum_congr rfl fun i _ => h1 i, h2, h3,
    _root_.smul_apply, real_inner_smul_left, dens, Real.sq_sqrt hd.le]
  field_simp

theorem chartCalc_norm_sum_sq {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (a : ι → ℝ) (v : ι → V) : ‖∑ i, a i • v i‖ ^ 2 ≤ (∑ i, a i ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i, a i • v i‖ ≤ ∑ i, |a i| * ‖v i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) fun i => ‖v i‖
  simp only [sq_abs] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

theorem chartCalc_norm_sq (v : E) : ‖v‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, chartCalc_inner, Fin.sum_univ_three]
  ring

theorem chartCalc_D_norm (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (v : E) :
    3 / 4 * ℓ ^ 2 * ‖v‖ ^ 2 ≤ ‖chartCalc_D Φ y v‖ ^ 2 ∧
      ‖chartCalc_D Φ y v‖ ^ 2 ≤ 5 / 4 * ℓ ^ 2 * ‖v‖ ^ 2 := by
  have h1 := chartCalc_inner_G_ge h hy v
  have hl : 0 < ℓ ^ 2 := pow_pos h.scale_pos 2
  rw [← real_inner_self_eq_norm_sq (chartCalc_D Φ y v), chartCalc_metric h hy]
  constructor <;> nlinarith [h1.1, h1.2]

/-- The norm of an endomorphism in the coordinate frame and in an orthonormal frame. -/
theorem chartCalc_endo_norm (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    {T : TangentSpace (𝓡 3) (Φ y) →L[ℝ] TangentSpace (𝓡 3) (Φ y)} {S : E → E}
    (hS : ∀ v, T (chartCalc_D Φ y v) = chartCalc_D Φ y (S v)) :
    ∑ i, ‖T (frame (Φ y) i)‖ ^ 2 ≤ 5 * ∑ j, ‖S (Flat.ee j)‖ ^ 2 ∧
      ∑ j, ‖S (Flat.ee j)‖ ^ 2 ≤ 5 * ∑ i, ‖T (frame (Φ y) i)‖ ^ 2 := by
  obtain ⟨b, a, hb, ha, hsum⟩ := chartCalc_frame h hy
  have hl : 0 < ℓ ^ 2 := pow_pos h.scale_pos 2
  rw [hsum fun e => ‖T e‖ ^ 2]
  set N := ∑ i, ‖T (b i)‖ ^ 2 with hN
  set K := ∑ j, ‖S (Flat.ee j)‖ ^ 2 with hK
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor
  · have h1 : ∀ i, ‖T (b i)‖ ^ 2 ≤ 5 / 3 * K := by
      intro i
      have h2 : T (b i) = ∑ j, a i j • chartCalc_D Φ y (S (Flat.ee j)) := by
        rw [hb]
        conv_lhs => rw [← chartCalc_sum_ee (a i), map_sum, map_sum]
        simp only [map_smul, hS]
      have h3 := chartCalc_norm_sum_sq (fun j => a i j) fun j => chartCalc_D Φ y (S (Flat.ee j))
      rw [← h2, ← chartCalc_norm_sq] at h3
      have h4 : ∑ j, ‖chartCalc_D Φ y (S (Flat.ee j))‖ ^ 2 ≤ 5 / 4 * ℓ ^ 2 * K := by
        rw [hK, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => (chartCalc_D_norm h hy _).2
      have h5 : 3 / 4 * ℓ ^ 2 * ‖a i‖ ^ 2 ≤ 1 := by
        have h6 := (chartCalc_D_norm h hy (a i)).1
        rw [← hb, b.norm_eq_one] at h6
        simpa using h6
      calc ‖T (b i)‖ ^ 2 ≤ ‖a i‖ ^ 2 * (5 / 4 * ℓ ^ 2 * K) :=
            h3.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
        _ = 5 / 3 * K * (3 / 4 * ℓ ^ 2 * ‖a i‖ ^ 2) := by ring
        _ ≤ 5 / 3 * K * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 5 / 3 * K := mul_one _
    calc N ≤ ∑ _i : Fin 3, 5 / 3 * K := Finset.sum_le_sum fun i _ => h1 i
      _ = 5 * K := by
        rw [Fin.sum_univ_three]
        ring
  · have h1 : ∀ j, ‖S (Flat.ee j)‖ ^ 2 ≤ 5 / 3 * N := by
      intro j
      have h2 : T (chartCalc_D Φ y (Flat.ee j))
          = ∑ i, ⟪b i, chartCalc_D Φ y (Flat.ee j)⟫_ℝ • T (b i) := by
        conv_lhs => rw [← b.sum_repr' (chartCalc_D Φ y (Flat.ee j)), map_sum]
        simp only [map_smul]
      have h3 := chartCalc_norm_sum_sq (fun i => ⟪b i, chartCalc_D Φ y (Flat.ee j)⟫_ℝ)
        fun i => T (b i)
      have h4 : ∑ i, ⟪b i, chartCalc_D Φ y (Flat.ee j)⟫_ℝ ^ 2 ≤ 5 / 4 * ℓ ^ 2 := by
        have h5 := (chartCalc_D_norm h hy (Flat.ee j)).2
        rw [chartCalc_norm_ee, one_pow, mul_one] at h5
        refine le_trans (le_of_eq ?_) h5
        rw [← b.sum_sq_norm_inner_right]
        simp only [Real.norm_eq_abs, sq_abs]
      rw [← h2, hS] at h3
      have h6 := (chartCalc_D_norm h hy (S (Flat.ee j))).1
      have h7 : 3 / 4 * ℓ ^ 2 * ‖S (Flat.ee j)‖ ^ 2 ≤ 3 / 4 * ℓ ^ 2 * (5 / 3 * N) := by
        refine (h6.trans h3).trans ((mul_le_mul_of_nonneg_right h4 hN0).trans (le_of_eq ?_))
        ring
      exact le_of_mul_le_mul_left h7 (by positivity)
    calc K ≤ ∑ _j : Fin 3, 5 / 3 * N := Finset.sum_le_sum fun j _ => h1 j
      _ = 5 * N := by
        rw [Fin.sum_univ_three]
        ring

/-- The size of the derivative of the density. -/
theorem chartCalc_dens_deriv_le (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    (k : E) : |fderiv ℝ (dens G) y k| ≤ dens G y * (6 * (A * ℓ) * ‖k‖) := by
  have hm := chartCalc_dens_pos h hy
  rw [chartCalc_dens_deriv h hy, abs_mul, abs_of_pos hm]
  refine mul_le_mul_of_nonneg_left ?_ hm.le
  rw [chartCalc_divg_e h hy]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ i, |chartCalc_Gam ρ Φ y k (Flat.ee i) i| ≤ 2 * (A * ℓ) * ‖k‖ := by
    intro i
    have h2 := chartCalc_Gam_norm h hy k (Flat.ee i)
    rw [chartCalc_norm_ee, mul_one] at h2
    exact (PiLp.norm_apply_le (chartCalc_Gam ρ Φ y k (Flat.ee i)) i).trans h2
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [Fin.sum_univ_three]
  ring

end ClosedNS
