-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.LocalReg.Class

/-!
# The localized equation

A weak solution of a system in divergence form, multiplied by a cutoff function, solves a system
of the same form on the whole space. Tested with the shifted mollifier this gives an identity
between smooth functions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

/-- The `i`-th entry of a gradient value. -/
def localReg_pr (i : Fin 3) : G →L[ℝ] E := PiLp.proj 2 (fun _ : Fin 3 => E) i

/-- The gradient value with one nonzero entry. -/
def localReg_in (i : Fin 3) : E →L[ℝ] G :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => E)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j => if j = i then ContinuousLinearMap.id ℝ E else 0

theorem localReg_pr_apply (i : Fin 3) (g : G) : localReg_pr i g = g i := rfl

theorem localReg_in_apply (i j : Fin 3) (v : E) :
    localReg_in i v j = if j = i then v else 0 := by
  change (if j = i then ContinuousLinearMap.id ℝ E else 0 : E →L[ℝ] E) v = _
  split_ifs <;> rfl

theorem localReg_sum_in (g : G) : ∑ i, localReg_in i (g i) = g := by
  ext1 j
  rw [← localReg_pr_apply j, map_sum]
  simp only [localReg_pr_apply, localReg_in_apply]
  exact Finset.sum_ite_eq Finset.univ j _ |>.trans (ite_eq_left (Finset.mem_univ j))

theorem localReg_pr_norm (i : Fin 3) : ‖localReg_pr i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => by
    rw [one_mul]
    exact PiLp.norm_apply_le g i

theorem localReg_grad_apply (u : E → E) (x : E) (i : Fin 3) : grad u x i = localReg_d i u x := rfl

theorem localReg_int {a : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : MemLp g 2 volume) :
    Integrable (fun y => a y • g y) volume :=
  (localReg_locInt hg).integrable_smul_left_of_hasCompactSupport ha hc

/-- A weak solution in divergence form on the open set `W`: `w` has the weak gradient `Dw`, and
`-div V + U = f`. -/
structure localReg_Sys (W : Set E) (w : E → E) (Dw V : E → G) (U f : E → E) : Prop where
  w_mem : MemLp w 2 volume
  Dw_mem : MemLp Dw 2 volume
  V_mem : MemLp V 2 volume
  U_mem : MemLp U 2 volume
  f_mem : MemLp f 2 volume
  weak : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W → ∀ i,
    ∫ y, localReg_d i ψ y • w y = - ∫ y, ψ y • Dw y i
  eqn : ∀ ψ : E → E, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
    ∫ y, (inner ℝ (V y) (grad ψ y) + inner ℝ (U y) (ψ y)) = ∫ y, inner ℝ (f y) (ψ y)

/-- Cutoff functions of `W`. -/
structure localReg_Cut (W : Set E) (ζ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  compact : HasCompactSupport ζ
  support : tsupport ζ ⊆ W

theorem localReg_Cut.d {W : Set E} {ζ : E → ℝ} (h : localReg_Cut W ζ) (i : Fin 3) :
    localReg_Cut W (localReg_d i ζ) :=
  ⟨localReg_d_smooth h.smooth i, localReg_d_compact h.compact i,
    (localReg_d_support ζ i).trans h.support⟩

theorem localReg_d_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ζ : E → ℝ}
    {ψ : E → F} (hζ : ContDiff ℝ ∞ ζ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin 3) (x : E) :
    localReg_d i (fun y => ζ y • ψ y) x = localReg_d i ζ x • ψ x + ζ x • localReg_d i ψ x := by
  rw [localReg_d, fderiv_fun_smul (bridge_smooth_diff hζ x) (bridge_smooth_diff hψ x)]
  simp [localReg_d, add_comm]

variable {W : Set E} {w U f : E → E} {Dw V : E → G} {ζ : E → ℝ}

theorem localReg_pr_mem {P : E → G} (hP : MemLp P 2 volume) (i : Fin 3) :
    MemLp (fun y => P y i) 2 volume := (localReg_pr i).comp_memLp' hP

/-- The weak derivative of the localized field. -/
theorem localReg_Sys.weak_cut (h : localReg_Sys W w Dw V U f) (hζ : localReg_Cut W ζ)
    (i : Fin 3) : localReg_WD i (fun y => ζ y • w y)
      (fun y => localReg_d i ζ y • w y + ζ y • Dw y i) := by
  intro ψ hψ hc
  have h1 := h.weak (fun y => ψ y * ζ y) (hψ.mul hζ.smooth) hζ.compact.mul_left
    ((tsupport_mul_subset_right).trans hζ.support) i
  have hDi := localReg_pr_mem h.Dw_mem i
  have hd := localReg_d_smooth hψ i
  have hdζ := hζ.d i
  have i1 : Integrable (fun y => (localReg_d i ψ y * ζ y) • w y) volume :=
    localReg_int (hd.mul hζ.smooth).continuous hζ.compact.mul_left h.w_mem
  have i2 : Integrable (fun y => (ψ y * localReg_d i ζ y) • w y) volume :=
    localReg_int (hψ.mul hdζ.smooth).continuous hdζ.compact.mul_left h.w_mem
  have i3 : Integrable (fun y => (ψ y * ζ y) • Dw y i) volume :=
    localReg_int (hψ.mul hζ.smooth).continuous hζ.compact.mul_left hDi
  have h2 : ∀ y, localReg_d i (fun y => ψ y * ζ y) y • w y
      = (localReg_d i ψ y * ζ y) • w y + (ψ y * localReg_d i ζ y) • w y := fun y => by
    have h3 := localReg_d_smul hψ hζ.smooth i y
    simp only [smul_eq_mul] at h3
    rw [h3, add_smul]
  simp only [h2] at h1
  rw [integral_add i1 i2] at h1
  have h4 : ∀ y, ψ y • (localReg_d i ζ y • w y + ζ y • Dw y i)
      = (ψ y * localReg_d i ζ y) • w y + (ψ y * ζ y) • Dw y i := fun y => by
    rw [smul_add, smul_smul, smul_smul]
  simp only [h4, smul_smul]
  rw [integral_add i2 i3, neg_add, ← h1]
  abel

/-- The right side of the localized equation. -/
def localReg_rhs (ζ : E → ℝ) (V : E → G) (U f : E → E) (y : E) : E :=
  ζ y • f y - ζ y • U y - ∑ i, localReg_d i ζ y • V y i

theorem localReg_cut_mem {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hζ : localReg_Cut W ζ) (hg : MemLp g 2 volume) : MemLp (fun y => ζ y • g y) 2 volume := by
  have h1 : ContDiff ℝ ∞ (fun y => ζ y • ContinuousLinearMap.id ℝ F) :=
    hζ.smooth.smul contDiff_const
  exact localReg_mul_memLp h1 hζ.compact.smul_right hg

theorem localReg_Sys.rhs_mem (h : localReg_Sys W w Dw V U f) (hζ : localReg_Cut W ζ) :
    MemLp (localReg_rhs ζ V U f) 2 volume :=
  ((localReg_cut_mem hζ h.f_mem).sub (localReg_cut_mem hζ h.U_mem)).sub
    (memLp_finsetSum _ fun i _ => localReg_cut_mem (hζ.d i) (localReg_pr_mem h.V_mem i))

theorem localReg_grad_mem {ψ : E → E} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    MemLp (grad ψ) 2 volume :=
  (bridge_grad_smooth hψ).continuous.memLp_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) (sobNorm_grad_support _))

theorem localReg_inner_grad {ψ : E → E} (hζ : ContDiff ℝ ∞ ζ) (hψ : ContDiff ℝ ∞ ψ) (g : G)
    (y : E) : inner ℝ g (grad (fun y => ζ y • ψ y) y)
      = ∑ i, localReg_d i ζ y * inner ℝ (g i) (ψ y) + ζ y * inner ℝ g (grad ψ y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localReg_grad_apply, localReg_d_smul hζ hψ, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, localReg_grad_apply]

theorem localReg_inner_cut {ψ : E → E} (hζ : ContDiff ℝ ∞ ζ) (hψ : ContDiff ℝ ∞ ψ) (y : E) :
    inner ℝ (V y) (grad (fun y => ζ y • ψ y) y) + inner ℝ (U y) (ζ y • ψ y)
      - inner ℝ (f y) (ζ y • ψ y) = inner ℝ (ζ y • V y) (grad ψ y)
      - inner ℝ (localReg_rhs ζ V U f y) (ψ y) := by
  rw [localReg_inner_grad hζ hψ, localReg_rhs, inner_sub_left, inner_sub_left, sum_inner]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

theorem localReg_int_inner {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g k : E → F}
    (hg : MemLp g 2 volume) (hk : MemLp k 2 volume) :
    Integrable (fun y => (inner ℝ (g y) (k y) : ℝ)) volume := by
  refine (hg.norm.integrable_mul hk.norm).mono'
    (hg.aestronglyMeasurable.inner hk.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  exact norm_inner_le_norm (g y) (k y)

/-- The localized equation on the whole space. -/
theorem localReg_Sys.eqn_cut (h : localReg_Sys W w Dw V U f) (hζ : localReg_Cut W ζ)
    {ψ : E → E} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ y, inner ℝ (ζ y • V y) (grad ψ y) = ∫ y, inner ℝ (localReg_rhs ζ V U f y) (ψ y) := by
  have hs : ContDiff ℝ ∞ (fun y => ζ y • ψ y) := hζ.smooth.smul hψ
  have hsc : HasCompactSupport (fun y => ζ y • ψ y) := hζ.compact.smul_right
  have h1 := h.eqn _ hs hsc ((tsupport_smul_subset_left _ _).trans hζ.support)
  have hsL := localReg_memLp hs hsc
  have i1 := (localReg_int_inner h.V_mem (localReg_grad_mem hs hsc)).add
    (localReg_int_inner h.U_mem hsL)
  have i2 := localReg_int_inner h.f_mem hsL
  have i3 := localReg_int_inner (localReg_cut_mem hζ h.V_mem) (localReg_grad_mem hψ hc)
  have i4 := localReg_int_inner (h.rhs_mem hζ) (localReg_memLp hψ hc)
  refine sub_eq_zero.1 ((integral_sub i3 i4).symm.trans ?_)
  refine (integral_congr_ae (ae_of_all _ fun y =>
    (localReg_inner_cut (V := V) (U := U) (f := f) hζ.smooth hψ y).symm)).trans ?_
  exact (integral_sub i1 i2).trans (sub_eq_zero.2 h1)

/-- The localized equation, tested with a shifted kernel. -/
theorem localReg_Sys.div_cut (h : localReg_Sys W w Dw V U f) (hζ : localReg_Cut W ζ)
    {φ : E → ℝ} (hφ : localReg_Ker φ) (x : E) :
    ∑ i, localReg_conv (localReg_d i φ) (fun y => ζ y • V y i) x
      = -localReg_conv φ (localReg_rhs ζ V U f) x := by
  refine ext_inner_left ℝ fun v => ?_
  have hs := hφ.shift x
  have hVi := fun i => localReg_locInt (localReg_cut_mem hζ (localReg_pr_mem h.V_mem i))
  have i1 := fun i => localReg_conv_integrable (hφ.d i) (hVi i) x
  have i2 := localReg_conv_integrable hφ (localReg_locInt (h.rhs_mem hζ)) x
  have h1 := h.eqn_cut hζ (ψ := fun y => φ (x - y) • v) (hs.smooth.smul contDiff_const)
    hs.compact.smul_right
  have h2 : ∀ y, inner ℝ (ζ y • V y) (grad (fun y => φ (x - y) • v) y)
      = -∑ i, inner ℝ v (localReg_d i φ (x - y) • ζ y • V y i) := fun y => by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [localReg_grad_apply, localReg_d_smul hs.smooth contDiff_const, localReg_d_shift hφ]
    have h3 : localReg_d i (fun _ : E => v) y = 0 := by simp [localReg_d]
    rw [h3, smul_zero, add_zero, real_inner_smul_right, real_inner_smul_right, real_inner_comm,
      neg_mul]
    rfl
  have h3 : ∀ y, inner ℝ (localReg_rhs ζ V U f y) (φ (x - y) • v)
      = inner ℝ v (φ (x - y) • localReg_rhs ζ V U f y) := fun y => by
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  simp only [h2, h3] at h1
  rw [integral_neg, integral_finsetSum _ fun i _ => (i1 i).const_inner v, integral_inner i2] at h1
  rw [inner_sum, inner_neg_right, localReg_conv, ← h1, neg_neg]
  exact Finset.sum_congr rfl fun i _ => (integral_inner (i1 i) v).symm

end ClosedNS.Flat
