-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Model.Geo
public import ClosedNS.Model.Ext

/-!
# The form of the full Hodge Laplacian on all smooth fields

The symmetric form `∫ ⟪rot u, rot φ⟫ + div u div φ + ⟪u, φ⟫`, a sequence of smooth fields that
converges to its weak solution, and the strong equation of a smooth weak solution.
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
  [MeasurableSpace M] [BorelSpace M]

/-- The form of the full Hodge Laplacian plus one. -/
def elliptic_form (u v : VF M) : ℝ := h1In u v + ∫ x, divg u x * divg v x ∂(vol M)

variable (M) in
/-- All smooth vector fields. -/
def elliptic_VS : Submodule ℝ (VF M) where
  carrier := {u | IsSmooth u}
  zero_mem' := sol_zero.1
  add_mem' := fun hu hv => ContMDiff.add_section hu hv
  smul_mem' := fun _ _ hu => ContMDiff.const_smul_section hu

theorem elliptic_sub_smooth {u v : VF M} (hu : IsSmooth u) (hv : IsSmooth v) :
    IsSmooth (u - v) := (elliptic_VS M).sub_mem hu hv

variable [CompactSpace M] [T2Space M]

theorem elliptic_divg_add {u v : VF M} (hu : IsSmooth u) (hv : IsSmooth v) (x : M) :
    divg (u + v) x = divg u x + divg v x :=
  volume_divg_add (volume_diffAt_of_smooth hu x) (volume_diffAt_of_smooth hv x)

theorem elliptic_divg_smul (r : ℝ) {u : VF M} (hu : IsSmooth u) (x : M) :
    divg (r • u) x = r * divg u x := by
  have key : ∀ w, nabla (r • u) x w = r • nabla u x w := fun w => by
    rw [model_nabla_smul r hu]; rfl
  simp only [divg, key, real_inner_smul_left, ← Finset.mul_sum]

theorem elliptic_divg_int {u v : VF M} (hu : IsSmooth u) (hv : IsSmooth v) :
    Integrable (fun x => divg u x * divg v x) (vol M) :=
  model_int ((divg_smooth hu).continuous.mul (divg_smooth hv).continuous)

theorem elliptic_form_symm (u v : VF M) : elliptic_form u v = elliptic_form v u := by
  rw [elliptic_form, elliptic_form, model_h1_symm]
  simp only [mul_comm]

theorem elliptic_form_add {u v w : VF M} (hu : IsSmooth u) (hv : IsSmooth v) (hw : IsSmooth w) :
    elliptic_form (u + v) w = elliptic_form u w + elliptic_form v w := by
  have h1 : ∫ x, divg (u + v) x * divg w x ∂(vol M)
      = ∫ x, divg u x * divg w x ∂(vol M) + ∫ x, divg v x * divg w x ∂(vol M) := by
    rw [← integral_add (elliptic_divg_int hu hw) (elliptic_divg_int hv hw)]
    simp only [elliptic_divg_add hu hv, add_mul]
  rw [elliptic_form, elliptic_form, elliptic_form, model_h1_add hu hv hw, h1]
  ring

theorem elliptic_form_smul (r : ℝ) {u : VF M} (hu : IsSmooth u) (v : VF M) :
    elliptic_form (r • u) v = r * elliptic_form u v := by
  rw [elliptic_form, elliptic_form, model_h1_smul r hu, mul_add, ← integral_const_mul]
  simp only [elliptic_divg_smul r hu, mul_assoc]

theorem elliptic_l2_le_form (u : VF M) : l2In u u ≤ elliptic_form u u := by
  have h1 : 0 ≤ ∫ x, divg u x * divg u x ∂(vol M) := integral_nonneg fun _ => mul_self_nonneg _
  have := model_l2_le_h1 u
  rw [elliptic_form]
  linarith

theorem elliptic_form_nonneg (u : VF M) : 0 ≤ elliptic_form u u :=
  (model_l2_nonneg u).trans (elliptic_l2_le_form u)

theorem elliptic_form_full {u : VF M} (hu : IsSmooth u) : fullEnergy u = elliptic_form u u := by
  have h1 := model_int (model_two_cont hu hu)
  have h2 := model_int (model_inner_cont hu hu)
  have h3 := elliptic_divg_int hu hu
  have h4 : ∀ x, twoInner (rot u x) (rot u x) + divg u x ^ 2 + ‖u x‖ ^ 2
      = (twoInner (rot u x) (rot u x) + divg u x * divg u x) + ⟪u x, u x⟫_ℝ := fun x => by
    rw [real_inner_self_eq_norm_sq, sq (divg u x)]
  rw [fullEnergy, elliptic_form, h1In, l2In]
  simp only [h4]
  rw [integral_add (f := fun x => twoInner (rot u x) (rot u x) + divg u x * divg u x)
    (h1.add h3) h2, integral_add h1 h3]
  ring

/-- The inequality of Cauchy and Schwarz for smooth fields. -/
theorem elliptic_l2_le {u v : VF M} (hu : IsSmooth u) (hv : IsSmooth v) :
    |l2In u v| ≤ √(l2In u u) * √(l2In v v) := by
  obtain ⟨H, _, _, _, e, he, -⟩ := model_completion (A := elliptic_VS M)
    (fun u v => l2In u.1 v.1) (fun u v => model_l2_symm u.1 v.1)
    (fun u v w => model_l2_add u.2 v.2 w.2) (fun r u v => model_l2_smul r u.1 v.1)
    (fun u => model_l2_nonneg u.1)
  have h1 := abs_real_inner_le_norm (e ⟨u, hu⟩) (e ⟨v, hv⟩)
  have h2 : ∀ w : elliptic_VS M, √(l2In w.1 w.1) = ‖e w‖ := fun w => by
    rw [← he, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [he] at h1
  rw [h2 ⟨u, hu⟩, h2 ⟨v, hv⟩]
  exact h1

/-- Smooth fields that converge to the weak solution in the norm of the form. -/
theorem elliptic_sequence {f : VF M} (hf : IsSmooth f) : ∃ u : ℕ → VF M,
    (∀ n, IsSmooth (u n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, elliptic_form (u m - u n) (u m - u n) < ε) ∧
    ∀ φ, IsSmooth φ → Tendsto (fun n => elliptic_form (u n) φ) atTop (𝓝 (l2In f φ)) := by
  obtain ⟨H, _, _, _, e, he, hd⟩ := model_completion (A := elliptic_VS M)
    (fun u v => elliptic_form u.1 v.1) (fun u v => elliptic_form_symm u.1 v.1)
    (fun u v w => elliptic_form_add u.2 v.2 w.2) (fun r u v => elliptic_form_smul r u.2 v.1)
    (fun u => elliptic_form_nonneg u.1)
  have hn : ∀ w : elliptic_VS M, √(elliptic_form w.1 w.1) = ‖e w‖ := fun w => by
    rw [← he, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨q, -, hq⟩ := model_riesz hd
    { toFun := fun φ : elliptic_VS M => l2In f φ.1
      map_add' := fun φ ψ => by
        change l2In f (φ.1 + ψ.1) = _
        rw [model_l2_symm, model_l2_add φ.2 ψ.2 hf, model_l2_symm, model_l2_symm ψ.1]
      map_smul' := fun r φ => by
        change l2In f (r • φ.1) = _
        rw [model_l2_symm, model_l2_smul, model_l2_symm]
        rfl } (C := √(l2In f f)) (Real.sqrt_nonneg _) fun φ => by
      refine (elliptic_l2_le hf φ.2).trans ?_
      rw [← hn]
      gcongr
      exact elliptic_l2_le_form φ.1
  obtain ⟨w, hw, hwq⟩ := mem_closure_iff_seq_limit.1 (hd q)
  choose u hu using hw
  refine ⟨fun n => (u n).1, fun n => (u n).2, fun ε hε => ?_, fun φ hφ => ?_⟩
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hwq.cauchySeq (√ε) (Real.sqrt_pos.2 hε)
    refine ⟨N, fun m hm n hn' => ?_⟩
    have h1 := hN m hm n hn'
    rw [← hu m, ← hu n, dist_eq_norm, ← map_sub, ← hn] at h1
    exact (Real.sqrt_lt_sqrt_iff (elliptic_form_nonneg _)).1 h1
  · have h1 : Tendsto (fun n => ⟪w n, e ⟨φ, hφ⟩⟫_ℝ) atTop (𝓝 ⟪q, e ⟨φ, hφ⟩⟫_ℝ) :=
      hwq.inner tendsto_const_nhds
    rw [hq] at h1
    refine h1.congr fun n => ?_
    rw [← hu n, he]

/-- The operator of the form on a smooth field. -/
def elliptic_op (u : VF M) : VF M := codiff (rot u) - grad (divg u) + u

theorem elliptic_op_smooth {u : VF M} (hu : IsSmooth u) : IsSmooth (elliptic_op u) :=
  (elliptic_VS M).add_mem ((elliptic_VS M).sub_mem (codiff_smooth (rot_smooth hu))
    (grad_smooth (divg_smooth hu))) hu

/-- Integration by parts in the form. -/
theorem elliptic_by_parts {u φ : VF M} (hu : IsSmooth u) (hφ : IsSmooth φ) :
    elliptic_form u φ = l2In (elliptic_op u) φ := by
  have h1 := codiff_smooth (rot_smooth hu)
  have h2 := grad_smooth (divg_smooth hu)
  have h3 : l2In (elliptic_op u) φ
      = l2In (codiff (rot u)) φ - l2In (grad (divg u)) φ + l2In u φ := by
    have h4 : elliptic_op u = codiff (rot u) + (-1 : ℝ) • grad (divg u) + u := by
      rw [elliptic_op, neg_one_smul, sub_eq_add_neg]
    have h5 : IsSmooth ((-1 : ℝ) • grad (divg u)) := (elliptic_VS M).smul_mem _ h2
    rw [h4, model_l2_add ((elliptic_VS M).add_mem h1 h5) hu hφ, model_l2_add h1 h5 hφ,
      model_l2_smul]
    ring
  rw [h3, elliptic_form, h1In, ← integral_codiff (rot_smooth hu) (model_rot_skew u) hφ]
  have h6 := integral_grad (divg_smooth hu) hφ
  have h7 : l2In (grad (divg u)) φ = - ∫ x, divg u x * divg φ x ∂(vol M) := h6
  rw [h7]
  simp only [l2In]
  ring

/-- A smooth field with square integral zero vanishes. -/
theorem elliptic_eq_zero {w : VF M} (hw : IsSmooth w) (h : l2In w w = 0) (x : M) : w x = 0 := by
  have := vol_open_pos (M := M)
  have hc := model_inner_cont hw hw
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg)
    (model_int hc)).1 h
  exact inner_self_eq_zero.1 (congrFun ((hc.ae_eq_iff_eq (vol M) continuous_zero).1 h1) x)

/-- A smooth weak solution satisfies the equation at every point. -/
theorem elliptic_strong {u f : VF M} (hu : IsSmooth u) (hf : IsSmooth f)
    (h : ∀ φ, IsSmooth φ → elliptic_form u φ = l2In f φ) (x : M) : elliptic_op u x = f x := by
  have h1 := elliptic_op_smooth hu
  have h2 := elliptic_sub_smooth h1 hf
  have h3 : l2In (elliptic_op u - f) (elliptic_op u - f) = 0 := by
    have h4 := h _ h2
    rw [elliptic_by_parts hu h2] at h4
    have h5 : l2In (elliptic_op u) (elliptic_op u - f)
        = l2In (elliptic_op u - f) (elliptic_op u - f) + l2In f (elliptic_op u - f) := by
      rw [← model_l2_add h2 hf h2, sub_add_cancel]
    linarith
  exact sub_eq_zero.1 (elliptic_eq_zero h2 h3 x)

/-- The solution is solenoidal if the data are solenoidal. -/
theorem elliptic_solenoidal {u : VF M} (hu : IsSmooth u) {f : VF M} (hf : IsSmooth f)
    (hdiv : ∀ x, divg f x = 0) (h : ∀ φ, IsSmooth φ → elliptic_form u φ = l2In f φ) (x : M) :
    divg u x = 0 := by
  have := vol_open_pos (M := M)
  have hq := divg_smooth hu
  have hg := grad_smooth hq
  have h1 := h _ hg
  have h2 : l2In f (grad (divg u)) = 0 := by
    have h3 := integral_grad hq hf
    simp only [hdiv, mul_zero, integral_zero, neg_zero] at h3
    rw [model_l2_symm]
    exact h3
  have h4 : l2In u (grad (divg u)) = - ∫ x, divg u x * divg u x ∂(vol M) := by
    rw [model_l2_symm]
    exact integral_grad hq hu
  have h5 : ∫ x, divg u x * divg (grad (divg u)) x ∂(vol M)
      = - l2In (grad (divg u)) (grad (divg u)) := by
    have h6 := integral_grad hq hg
    rw [l2In, h6, neg_neg]
  have h7 : ∫ x, twoInner (rot u x) (rot (grad (divg u)) x) ∂(vol M) = 0 := by
    simp [twoInner, rot_grad hq]
  rw [elliptic_form, h1In, h2, h4, h5, h7] at h1
  have h8 := model_l2_nonneg (grad (divg u))
  have h9 : 0 ≤ ∫ x, divg u x * divg u x ∂(vol M) := integral_nonneg fun _ => mul_self_nonneg _
  have h10 : ∫ x, divg u x * divg u x ∂(vol M) = 0 := by linarith
  have hc : Continuous fun x => divg u x * divg u x := hq.continuous.mul hq.continuous
  have h11 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)
    (model_int hc)).1 h10
  exact mul_self_eq_zero.1 (congrFun ((hc.ae_eq_iff_eq (vol M) continuous_zero).1 h11) x)

/-- The form passes to limits in the square integral norm. -/
theorem elliptic_form_limit {u : ℕ → VF M} (hu : ∀ n, IsSmooth (u n)) {v : VF M}
    (hv : IsSmooth v) (h : Tendsto (fun n => l2In (u n - v) (u n - v)) atTop (𝓝 0)) {φ : VF M}
    (hφ : IsSmooth φ) : Tendsto (fun n => elliptic_form (u n) φ) atTop
      (𝓝 (elliptic_form v φ)) := by
  have hL := elliptic_op_smooth hφ
  have h1 : ∀ n, elliptic_form (u n) φ - elliptic_form v φ = l2In (u n - v) (elliptic_op φ) := by
    intro n
    have h2 := elliptic_form_add (elliptic_sub_smooth (hu n) hv) hv hφ
    rw [sub_add_cancel] at h2
    rw [h2, add_sub_cancel_right, elliptic_form_symm,
      elliptic_by_parts hφ (elliptic_sub_smooth (hu n) hv), model_l2_symm]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun n => √(l2In (u n - v) (u n - v))
      * √(l2In (elliptic_op φ) (elliptic_op φ))) atTop (𝓝 0) := by
    simpa using (h.sqrt).mul_const (√(l2In (elliptic_op φ) (elliptic_op φ)))
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h3
  rw [h1, Real.norm_eq_abs]
  exact elliptic_l2_le (elliptic_sub_smooth (hu n) hv) hL

end ClosedNS
