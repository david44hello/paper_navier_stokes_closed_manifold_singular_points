-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect
public import ClosedNS.Flat.Flow.Basic
public import ClosedNS.Flat.Glue.Whole

/-!
# Bounds for the initial profiles

On a space of test fields of finite dimension the pointwise norms of a field and of its gradient
are bounded by the norm of its gradient in `L²`. This bounds the sum of the cut off profile at time
zero and a correction in such a space.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- A test field and its gradient are bounded. -/
theorem assemble_test_bounded {f : E → E} (hf : Flat.IsTestField univ f) :
    ∃ C : ℝ, ∀ y, ‖(f y, Flat.grad f y)‖ ≤ C := by
  refine (hf.smooth.continuous.prodMk
    (Flat.glue_grad_continuous hf.smooth)).bounded_above_of_compact_support
    (HasCompactSupport.intro hf.compact fun x hx => ?_)
  rw [image_eq_zero_of_notMem_tsupport hx, Flat.glue_grad_eq_zero hx]
  rfl

/-- On a space of test fields of finite dimension the norm of the gradient in `L²` bounds the
fields and their gradients at every point. -/
theorem assemble_finDim_bound (Es : Submodule ℝ (E → E)) [FiniteDimensional ℝ Es]
    (hEs : ∀ e ∈ Es, Flat.IsTestField univ e) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Es, ∀ y : E,
      ‖e y‖ ≤ C * (Flat.gradNorm e).toReal ∧ ‖Flat.grad e y‖ ≤ C * (Flat.gradNorm e).toReal := by
  obtain ⟨T, hT⟩ := Flat.glue_exists_gradMap Es 0 univ fun e => by simpa using hEs e e.2
  have hT' : ∀ e : Es, ⇑(T e : Flat.L2G) =ᵐ[volume] Flat.grad e := fun e => by simpa using hT e
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun e he => Subtype.ext <| by
    refine Flat.glueWhole_eq_zero_of_grad (hEs e e.2) ((hT' e).symm.trans ?_)
    rw [he]
    exact Lp.coeFn_zero Flat.G 2 volume
  -- the coordinates of a field are bounded by the norm of its gradient
  let b := Module.finBasis ℝ Es
  choose B hB using fun i => assemble_test_bounded (hEs (b i) (b i).2)
  let F : (Fin (Module.finrank ℝ Es) → ℝ) →ₗ[ℝ] Flat.Xs univ := T ∘ₗ b.equivFun.symm.toLinearMap
  obtain ⟨K, -, hF⟩ := F.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (hinj.comp b.equivFun.symm.injective))
  have hsum : 0 ≤ ∑ i, |B i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨K * ∑ i, |B i| + 1, by positivity, fun e he y => ?_⟩
  have h1 : ‖b.equivFun ⟨e, he⟩‖ ≤ K * (Flat.gradNorm e).toReal := by
    have h2 := hF.le_mul_norm (map_zero F) (b.equivFun ⟨e, he⟩)
    have h3 : F (b.equivFun ⟨e, he⟩) = T ⟨e, he⟩ := by simp [F]
    rw [h3] at h2
    rw [Flat.glue_gradNorm_eq (hT' ⟨e, he⟩), ENNReal.toReal_ofReal (norm_nonneg _)]
    exact h2
  -- the value of a field and of its gradient at `y`, as a linear map
  let W : Es →ₗ[ℝ] E × Flat.G :=
    { toFun := fun e => ((e : E → E) y, Flat.grad e y)
      map_add' := fun e e' => Prod.ext rfl
        (congrFun (Flat.flow_grad_add (hEs e e.2).smooth (hEs e' e'.2).smooth) y)
      map_smul' := fun c e => Prod.ext rfl
        (congrFun (Flat.flow_grad_smul (hEs e e.2).smooth c) y) }
  have h2 : W ⟨e, he⟩ = ∑ i, b.equivFun ⟨e, he⟩ i • W (b i) := by
    conv_lhs => rw [← b.sum_equivFun ⟨e, he⟩]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have h3 : ‖(e y, Flat.grad e y)‖ ≤ (K * ∑ i, |B i| + 1) * (Flat.gradNorm e).toReal := by
    calc ‖(e y, Flat.grad e y)‖ = ‖∑ i, b.equivFun ⟨e, he⟩ i • W (b i)‖ := by rw [← h2]; rfl
      _ ≤ ∑ i, ‖b.equivFun ⟨e, he⟩‖ * |B i| := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul (norm_le_pi_norm _ i) ((hB i y).trans (le_abs_self _)) (norm_nonneg _)
          (norm_nonneg _)
      _ = ‖b.equivFun ⟨e, he⟩‖ * ∑ i, |B i| := (Finset.mul_sum _ _ _).symm
      _ ≤ K * (Flat.gradNorm e).toReal * ∑ i, |B i| := mul_le_mul_of_nonneg_right h1 hsum
      _ ≤ (K * ∑ i, |B i| + 1) * (Flat.gradNorm e).toReal := by
        have : 0 ≤ (Flat.gradNorm e).toReal := ENNReal.toReal_nonneg
        linarith
  exact ⟨(le_max_left _ _).trans h3, (le_max_right _ _).trans h3⟩

/-- The initial profile with its correction is bounded together with its gradient. -/
theorem assemble_init_bound {P : Flat.Profile} {Cc R C η : ℝ} {a : ℝ → E → E} {ϖ : ℝ → E → ℝ}
    (ha : Flat.IsGoodCutoff P Cc R a ϖ) (hCc : 0 < Cc) (hC : 0 < C) {e : E → E}
    (he : Flat.IsTestField (ball 0 R) e)
    (hb : ∀ y, ‖e y‖ ≤ C * (Flat.gradNorm e).toReal ∧
      ‖Flat.grad e y‖ ≤ C * (Flat.gradNorm e).toReal) (hη : (Flat.gradNorm e).toReal ≤ η) (y : E) :
    ‖(a 0 + e) y‖ ≤ Cc + C * η ∧ ‖Flat.grad (a 0 + e) y‖ ≤ Cc + C * η := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have h1 : (√(1 - (0 : ℝ)) + ‖y‖)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [sub_zero, Real.sqrt_one]
    linarith [norm_nonneg y]
  have h2 : 0 ≤ (√(1 - (0 : ℝ)) + ‖y‖)⁻¹ := by positivity
  have h3 : C * (Flat.gradNorm e).toReal ≤ C * η := by gcongr
  constructor
  · refine (norm_add_le _ _).trans (add_le_add ?_ ((hb y).1.trans h3))
    exact (ha.bound_zero 0 h0 y).trans (mul_le_of_le_one_right hCc.le h1)
  · rw [Flat.flow_grad_add (ha.cutoff.test 0 one_pos).smooth he.smooth]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hb y).2.trans h3))
    exact (ha.bound_one 0 h0 y).trans (mul_le_of_le_one_right hCc.le (pow_le_one₀ h2 h1))

end ClosedNS
