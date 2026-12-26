-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Chart
public import ClosedNS.Flat.Spaces

/-!
# Algebra of matrices close to the identity in three-space

Bounds for the determinant, coordinates of the inner product, the curl as the skew part of the
derivative, and the inner product of two-forms in a frame that is orthonormal for a metric.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace

noncomputable section

namespace ClosedNS

/-- The coordinate vectors. -/
theorem chartCalc_sum_ee (v : E) : ∑ i, v i • Flat.ee i = v := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  simpa [Flat.ee] using h

theorem chartCalc_inner (v w : E) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

theorem chartCalc_ee_apply (i j : Fin 3) : Flat.ee i j = if j = i then 1 else 0 := by
  simp [Flat.ee, PiLp.single_apply]

theorem chartCalc_norm_ee (i : Fin 3) : ‖Flat.ee i‖ = 1 := by simp [Flat.ee]

theorem chartCalc_inner_ee (v : E) (i : Fin 3) : ⟪v, Flat.ee i⟫_ℝ = v i := by
  rw [real_inner_comm, Flat.ee, EuclideanSpace.inner_single_left]
  simp

/-- The determinant of a symmetric operator close to the identity. -/
theorem chartCalc_det_bounds {T : E →L[ℝ] E} (hs : ∀ v w : E, ⟪T v, w⟫_ℝ = ⟪v, T w⟫_ℝ)
    (h : ‖T - 1‖ ≤ 1 / 4) :
    1 / 4 ≤ LinearMap.det (T : E →ₗ[ℝ] E) ∧ LinearMap.det (T : E →ₗ[ℝ] E) ≤ 4 := by
  have hS : (T : E →ₗ[ℝ] E).IsSymmetric := fun v w => hs v w
  have hn : Module.finrank ℝ E = 3 := by simp
  have hb : ∀ i, 3 / 4 ≤ hS.eigenvalues hn i ∧ hS.eigenvalues hn i ≤ 5 / 4 := by
    intro i
    have h1 := hS.apply_eigenvectorBasis hn i
    have h2 : (T - 1) (hS.eigenvectorBasis hn i)
        = (hS.eigenvalues hn i - 1) • hS.eigenvectorBasis hn i := by
      rw [sub_smul, one_smul, _root_.sub_apply]
      congr 1
    have h3 := (T - 1).le_opNorm (hS.eigenvectorBasis hn i)
    rw [h2, norm_smul, OrthonormalBasis.norm_eq_one, mul_one, mul_one, Real.norm_eq_abs] at h3
    have h4 := abs_le.1 (h3.trans h)
    constructor <;> linarith [h4.1, h4.2]
  rw [hS.det_eq_prod_eigenvalues hn, Fin.prod_univ_three]
  obtain ⟨a1, a2⟩ := hb 0
  obtain ⟨b1, b2⟩ := hb 1
  obtain ⟨c1, c2⟩ := hb 2
  simp only [RCLike.ofReal_real_eq_id, id]
  generalize hS.eigenvalues hn 0 = a at *
  generalize hS.eigenvalues hn 1 = b at *
  generalize hS.eigenvalues hn 2 = c at *
  have h1 : 9 / 16 ≤ a * b := by nlinarith
  have h2 : a * b ≤ 25 / 16 := by nlinarith
  constructor <;> nlinarith

/-- The determinant in coordinates. -/
theorem chartCalc_det_eq (T : E →L[ℝ] E) : LinearMap.det (T : E →ₗ[ℝ] E)
    = (Matrix.of fun i j : Fin 3 => T (Flat.ee j) i).det := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- The curl is the skew part of the derivative. -/
theorem chartCalc_curl (u : E → E) (y v w : E) :
    ⟪cross (Flat.curl u y) v, w⟫_ℝ = ⟪fderiv ℝ u y v, w⟫_ℝ - ⟪fderiv ℝ u y w, v⟫_ℝ := by
  have h1 : ∀ a : E, fderiv ℝ u y a = a 0 • fderiv ℝ u y (Flat.ee 0)
      + a 1 • fderiv ℝ u y (Flat.ee 1) + a 2 • fderiv ℝ u y (Flat.ee 2) := by
    intro a
    conv_lhs => rw [← chartCalc_sum_ee a, map_sum, Fin.sum_univ_three]
    simp only [map_smul]
  rw [h1 v, h1 w]
  simp only [chartCalc_inner, cross, Flat.curl, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The inner product of two two-forms, given by vectors `s` and `t`, in a frame `a` that is
orthonormal for the metric `T`. -/
theorem chartCalc_two_form {T : E →L[ℝ] E} {a : Fin 3 → E}
    (ha : ∀ i j, ⟪T (a i), a j⟫_ℝ = if i = j then 1 else 0) (s t : E) :
    ∑ i, ∑ j, ⟪cross s (a i), a j⟫_ℝ * ⟪cross t (a i), a j⟫_ℝ
      = 2 * (LinearMap.det (T : E →ₗ[ℝ] E))⁻¹ * ⟪T s, t⟫_ℝ := by
  set P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => a j i with hP
  set N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => T (Flat.ee j) i with hN
  have hT : ∀ v : E, T v = v 0 • T (Flat.ee 0) + v 1 • T (Flat.ee 1) + v 2 • T (Flat.ee 2) := by
    intro v
    conv_lhs => rw [← chartCalc_sum_ee v, map_sum, Fin.sum_univ_three]
    simp only [map_smul]
  have h1 : P.transpose * N.transpose * P = 1 := by
    ext i j
    rw [Matrix.one_apply, ← ha i j, hT]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, chartCalc_inner, hP, hN, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.transpose_apply]
  have h2 : P.det * P.det * N.det = 1 := by
    have h := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
      Matrix.det_one] at h
    linarith
  have hd : P.det ≠ 0 := by
    intro h
    simp [h] at h2
  have h3 : P * P.transpose * N.transpose = 1 := by
    have h : (P.transpose * N.transpose) * P = 1 := h1
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.1 h
  have h4 : P.adjugate.transpose * P.adjugate = (P.det * P.det) • N.transpose := by
    have h5 : P.adjugate * (P * P.transpose * N.transpose) = P.adjugate := by rw [h3, mul_one]
    have h6 : P.adjugate = P.det • (P.transpose * N.transpose) := by
      rw [← h5, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mul]
    have h7 : P.adjugate.transpose * P.transpose = P.det • 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_adjugate, Matrix.transpose_smul,
        Matrix.transpose_one]
    calc P.adjugate.transpose * P.adjugate
        = P.adjugate.transpose * (P.det • (P.transpose * N.transpose)) := by rw [← h6]
      _ = P.det • (P.adjugate.transpose * P.transpose * N.transpose) := by
          rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (P.det * P.det) • N.transpose := by
          rw [h7, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have h8 : ∀ i j, (P.adjugate.transpose * P.adjugate) i j = P.det * P.det * N j i := by
    intro i j
    rw [h4]
    simp
  have h9 : (LinearMap.det (T : E →ₗ[ℝ] E))⁻¹ = P.det * P.det := by
    rw [chartCalc_det_eq]
    exact (eq_inv_of_mul_eq_one_left h2).symm
  have h10 : ⟪T s, t⟫_ℝ = ∑ i, ∑ j, N j i * s i * t j := by
    rw [hT s]
    simp only [Fin.sum_univ_three, chartCalc_inner, hN, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.of_apply]
    ring
  rw [h9, h10]
  have h11 : 2 * (P.det * P.det) * ∑ i, ∑ j, N j i * s i * t j
      = 2 * ∑ i, ∑ j, (P.adjugate.transpose * P.adjugate) i j * s i * t j := by
    simp only [h8, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h11]
  simp only [Matrix.adjugate_fin_three, Matrix.mul_apply, Fin.sum_univ_three, chartCalc_inner,
    cross, hP]
  simp
  ring

end ClosedNS
