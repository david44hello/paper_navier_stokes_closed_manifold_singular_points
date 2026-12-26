-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.LocalReg.Weak

/-!
# The gain of one derivative and the induction on the order

The mollified localized solution satisfies the elliptic estimate for smooth functions. Its right
side is bounded, because the commutator with mollification gains one derivative. This raises
the order of the Sobolev class by one, and induction gives all orders.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

/-- The divergence of a field of gradient values. -/
def localReg_div (P : E → G) (x : E) : E := ∑ i, localReg_pr i (localReg_d i P x)

theorem localReg_div_N (m : ℕ) : ∃ C : ℝ≥0, ∀ P : E → G, ContDiff ℝ ∞ P →
    localReg_N m (localReg_div P) ≤ C * localReg_N (m + 1) P := by
  refine ⟨∑ i, ‖localReg_pr i‖₊, fun P hP => ?_⟩
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine (localReg_N_sum m _ fun i =>
    (localReg_pr i).contDiff.comp (localReg_d_smooth hP i)).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (localReg_N_clm (localReg_pr i) m (localReg_d_smooth hP i)).trans ?_
  gcongr
  exact localReg_N_d m P i

theorem localReg_div_smooth {P : E → G} (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (localReg_div P) :=
  ContDiff.sum fun i _ => (localReg_pr i).contDiff.comp (localReg_d_smooth hP i)

theorem localReg_div_add {P Q : E → G} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (x : E) :
    localReg_div (fun y => P y + Q y) x = localReg_div P x + localReg_div Q x := by
  simp only [localReg_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localReg_d_add hP hQ, map_add]

/-- The divergence of a mollified field: the derivatives fall on the kernel. -/
theorem localReg_div_conv {φ : E → ℝ} (hφ : localReg_Ker φ) {P : E → G} (hP : MemLp P 2 volume)
    (x : E) : localReg_div (localReg_conv φ P) x
      = ∑ i, localReg_conv (localReg_d i φ) (fun y => P y i) x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localReg_conv_d hφ (localReg_locInt hP)]
  exact (congrFun (localReg_conv_clm (hφ.d i) (localReg_pr i) (localReg_locInt hP)) x).symm

/-- The gradient of the mollified field is the mollified weak gradient. -/
theorem localReg_grad_moll (n : ℕ) {z : E → E} {Dz : E → G} (hz : MemLp z 2 volume)
    (hDz : MemLp Dz 2 volume) (hw : ∀ i, localReg_WD i z (fun y => Dz y i)) :
    grad (localReg_moll n z) = localReg_moll n Dz := by
  ext1 x
  ext1 i
  rw [localReg_grad_apply, localReg_moll_WD n hz (hw i)]
  exact congrFun (localReg_conv_clm (localReg_ker_ker n) (localReg_pr i) (localReg_locInt hDz)) x

theorem localReg_lap_eq {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) :
    lap u x = localReg_div (grad u) x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (congrFun (localReg_d_clm (localReg_pr i) (bridge_grad_smooth hu) i) x)

/-- The elliptic operator without the terms of lower order, in divergence form. -/
theorem localReg_op_eq {u : E → E} (hu : ContDiff ℝ ∞ u) {B : E → G →L[ℝ] G}
    (hB : ContDiff ℝ ∞ B) (x : E) :
    lap u x + ∑ i, ((localReg_pr i).comp (B x)) (grad (fun z => fderiv ℝ u z (ee i)) x)
      = localReg_div (grad u) x + localReg_div (fun y => B y (grad u y)) x
        - ∑ i, localReg_pr i (localReg_d i B x (grad u x)) := by
  have h1 : ∀ i, localReg_d i (fun y => B y (grad u y)) x
      = localReg_d i B x (grad u x) + B x (grad (fun z => fderiv ℝ u z (ee i)) x) := fun i => by
    rw [localReg_d_mul hB (bridge_grad_smooth hu)]
    simp only [localReg_d]
    rw [sobNorm_grad_partial hu]
  rw [localReg_lap_eq hu, add_sub_assoc]
  congr 1
  rw [localReg_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, map_add, add_sub_cancel_left]
  rfl

/-- The operator applied to the mollified solution. -/
theorem localReg_op_moll (n : ℕ) {z g₀ : E → E} {Dz P g₁ : E → G} {B : E → G →L[ℝ] G}
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (hz : MemLp z 2 volume)
    (hDz : MemLp Dz 2 volume) (hw : ∀ i, localReg_WD i z (fun y => Dz y i))
    (hP : MemLp P 2 volume) (hg₁ : MemLp g₁ 2 volume)
    (hsplit : ∀ y, Dz y + B y (Dz y) = P y + g₁ y)
    (hdiv : ∀ x, localReg_div (localReg_moll n P) x = -localReg_moll n g₀ x) (x : E) :
    lap (localReg_moll n z) x + ∑ i, ((localReg_pr i).comp (B x))
        (grad (fun y => fderiv ℝ (localReg_moll n z) y (ee i)) x)
      = localReg_div (localReg_moll n g₁) x + localReg_div (localReg_comm n B Dz) x
        - localReg_moll n g₀ x - ∑ i, localReg_pr i (localReg_d i B x (localReg_moll n Dz x)) := by
  have hBD := localReg_mul_memLp hB hBc hDz
  have hs := localReg_moll_smooth n hDz
  have hsB := localReg_moll_smooth n hBD
  rw [localReg_op_eq (localReg_moll_smooth n hz) hB, localReg_grad_moll n hz hDz hw]
  have h1 : (fun y => B y (localReg_moll n Dz y))
      = fun y => localReg_comm n B Dz y + localReg_moll n (fun y => B y (Dz y)) y := by
    ext1 y
    simp only [localReg_comm, sub_add_cancel]
  have h2 : (fun y => localReg_moll n Dz y + localReg_moll n (fun y => B y (Dz y)) y)
      = fun y => localReg_moll n P y + localReg_moll n g₁ y := by
    rw [← localReg_moll_add n hDz hBD, ← localReg_moll_add n hP hg₁]
    simp only [hsplit]
  have h3 := localReg_div_add hs hsB x
  rw [h2, localReg_div_add (localReg_moll_smooth n hP) (localReg_moll_smooth n hg₁), hdiv] at h3
  rw [h1, localReg_div_add (localReg_comm_smooth n hB hBc hDz) hsB, add_left_comm, ← h3]
  abel

/-- The gain of one derivative. The number `θ` does not depend on the order. -/
theorem localReg_gain : ∃ θ : ℝ, 0 < θ ∧ ∀ (B : E → G →L[ℝ] G), ContDiff ℝ ∞ B →
    HasCompactSupport B → (∀ y, ‖B y‖ ≤ θ) → ∀ (m : ℕ) (z g₀ : E → E) (Dz P g₁ : E → G),
    localReg_H (m + 1) z → localReg_H m Dz → (∀ i, localReg_WD i z (fun y => Dz y i)) →
    MemLp P 2 volume → localReg_H m g₀ → localReg_H (m + 1) g₁ →
    (∀ y, Dz y + B y (Dz y) = P y + g₁ y) →
    (∀ n x, localReg_div (localReg_moll n P) x = -localReg_moll n g₀ x) →
    localReg_H (m + 2) z := by
  obtain ⟨θ, hθ, hell⟩ := sobE_elliptic
  refine ⟨θ, hθ, fun B hB hBc hBθ m z g₀ Dz P g₁ hz hDz hw hP hg₀ hg₁ hsplit hdiv => ?_⟩
  obtain ⟨R, hR⟩ := hz.support
  obtain ⟨C, -, hC⟩ := hell m (fun i y => (localReg_pr i).comp (B y)) univ
    (closedBall 0 (R + 1)) isOpen_univ (isCompact_closedBall _ _) (subset_univ _)
    (fun i => (contDiff_const.clm_comp hB).contDiffOn) fun i y _ => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul (localReg_pr_norm i) (hBθ y) (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
  obtain ⟨C₁, hC₁⟩ := localReg_N_le_sobE (F := E) (m + 2)
  obtain ⟨C₂, hC₂⟩ := localReg_sobE_le (F := E) m
  obtain ⟨C₃, hC₃⟩ := localReg_sobE_le (F := E) (m + 1)
  obtain ⟨C₄, hC₄⟩ := localReg_div_N m
  obtain ⟨D₁, hD₁⟩ := hz.bound
  obtain ⟨D₂, hD₂⟩ := hDz.bound
  obtain ⟨D₃, hD₃⟩ := hg₀.bound
  obtain ⟨D₄, hD₄⟩ := hg₁.bound
  obtain ⟨D₅, hD₅⟩ := hDz.comm hB hBc
  have hT : ∀ i, ContDiff ℝ ∞ fun y => (localReg_pr i).comp (localReg_d i B y) := fun i =>
    contDiff_const.clm_comp (localReg_d_smooth hB i)
  choose C₅ hC₅ using fun i => localReg_N_mul m (hT i)
    ((localReg_d_compact hBc i).comp_left (g := fun T => (localReg_pr i).comp T)
      (ContinuousLinearMap.comp_zero _))
  refine ⟨hz.memLp, hz.support, C₁ * (C.toNNReal * (C₂ * (C₄ * D₄ + C₄ * D₅ + D₃
    + ∑ i, C₅ i * D₂) + C₃ * D₁)), fun n => ?_⟩
  have hs := localReg_moll_smooth n hz.memLp
  have hsD := localReg_moll_smooth n hDz.memLp
  have hsc := localReg_comm_smooth n hB hBc hDz.memLp
  have hs0 := localReg_moll_smooth n hg₀.memLp
  have hs1 := localReg_moll_smooth n hg₁.memLp
  have hsum : ∀ i, ContDiff ℝ ∞ fun y => localReg_pr i (localReg_d i B y (localReg_moll n Dz y)) :=
    fun i => (hT i).clm_apply hsD
  have hsupp : tsupport (localReg_moll n z) ⊆ closedBall 0 (R + 1) :=
    closure_minimal (fun x hx => by
      rw [mem_closedBall_zero_iff]
      exact not_lt.1 fun h => hx (localReg_moll_support n hR h)) isClosed_closedBall
  have h1 := hC _ hs hsupp
  have e1 := funext (localReg_op_moll n hB hBc hz.memLp hDz.memLp hw hP hg₁.memLp hsplit (hdiv n))
  rw [e1] at h1
  have d1 := (localReg_div_smooth hs1).add (localReg_div_smooth hsc)
  have h2 : localReg_N m (fun x => localReg_div (localReg_moll n g₁) x
      + localReg_div (localReg_comm n B Dz) x - localReg_moll n g₀ x
      - ∑ i, localReg_pr i (localReg_d i B x (localReg_moll n Dz x)))
      ≤ ((C₄ * D₄ + C₄ * D₅ + D₃ + ∑ i, C₅ i * D₂ : ℝ≥0) : ℝ≥0∞) := by
    refine (localReg_N_sub m (d1.sub hs0) (ContDiff.sum fun i _ => hsum i)).trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, ENNReal.ofNNReal_finsetSum,
      ENNReal.coe_mul, ENNReal.coe_mul]
    refine add_le_add ((localReg_N_sub m d1 hs0).trans (add_le_add ((localReg_N_add m
      (localReg_div_smooth hs1) (localReg_div_smooth hsc)).trans (add_le_add ?_ ?_)) (hD₃ n)))
      ((localReg_N_sum m _ hsum).trans (Finset.sum_le_sum fun i _ => ?_))
    · refine (hC₄ _ hs1).trans ?_
      gcongr
      exact hD₄ n
    · refine (hC₄ _ hsc).trans ?_
      gcongr
      exact hD₅ n
    · refine (hC₅ i _ hsD).trans ?_
      rw [ENNReal.coe_mul]
      gcongr
      exact hD₂ n
  have d2 := (d1.sub hs0).sub (ContDiff.sum (s := Finset.univ) fun i _ => hsum i)
  refine (hC₁ _ hs).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
  gcongr
  refine h1.trans ?_
  refine mul_le_mul_right (add_le_add ((hC₂ _ d2).trans ?_) ((hC₃ _ hs).trans ?_)) _
  · gcongr
  · gcongr
    exact hD₁ n

end ClosedNS.Flat
