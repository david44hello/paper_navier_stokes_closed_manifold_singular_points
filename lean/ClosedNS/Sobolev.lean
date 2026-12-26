-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartInt
public import ClosedNS.Sobolev.Integral

/-!
# Sobolev and Gaffney inequalities on a closed manifold

The two-form, the divergence and the field itself control the whole covariant derivative and
the norm of `L⁶`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M]

variable [CompactSpace M] [T2Space M]

/-- The square integrals of the two-form, the divergence and the field. -/
def fullEnergy (u : VF M) : ℝ :=
  ∫ x, (twoInner (rot u x) (rot u x) + divg u x ^ 2 + ‖u x‖ ^ 2) ∂(vol M)

/-- Finitely many charts, as flat as one likes, whose unit balls cover the manifold. -/
theorem exists_atlas {θ : ℝ} (hθ : 0 < θ) : ∃ (n : ℕ) (p : Fin n → M) (ℓ A : ℝ) (Φ : Fin n → E → M)
    (G : Fin n → E → E →L[ℝ] E), A * ℓ * 8 ≤ θ ∧ (∀ i, IsScaledChart (p i) ℓ 8 A (Φ i) (G i)) ∧
      ⋃ i, Φ i '' ball 0 1 = univ := by
  obtain ⟨r₀, A, hr₀, hA, h⟩ := exists_scaledChart (M := M)
  set ℓ : ℝ := min 1 (min (r₀ / 8) (θ / (8 * A))) with hℓdef
  have hℓ : 0 < ℓ := by positivity
  have h1 : 8 ≤ r₀ / ℓ := by
    rw [le_div_iff₀ hℓ]
    have := (min_le_right 1 _).trans (min_le_left (r₀ / 8) (θ / (8 * A)))
    linarith
  have h2 : A * ℓ * 8 ≤ θ := by
    have h3 := (min_le_right 1 _).trans (min_le_right (r₀ / 8) (θ / (8 * A)))
    rw [← hℓdef, le_div_iff₀ (by positivity)] at h3
    linarith
  choose Φ G hc using fun p : M => h p ℓ hℓ (min_le_left _ _)
  have hc8 : ∀ p, IsScaledChart p ℓ 8 A (Φ p) (G p) := fun p =>
    chart_mono (hc p) (by norm_num) h1 le_rfl
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p : M => Φ p '' ball 0 1)
    (fun p => (hc8 p).isOpen_image _ (ball_subset_ball (by norm_num)) isOpen_ball)
    fun p _ => mem_iUnion.2 ⟨p, 0, mem_ball_self one_pos, (hc8 p).center⟩
  refine ⟨t.card, fun i => (t.equivFin.symm i).1, ℓ, A, fun i => Φ (t.equivFin.symm i).1,
    fun i => G (t.equivFin.symm i).1, h2, fun i => hc8 _, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  refine mem_iUnion.2 ⟨t.equivFin ⟨p, hp⟩, ?_⟩
  simpa using hx

theorem sobolev_exists_eps {F : Type*} [SeminormedAddCommGroup F] (T : F) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ r ≤ ε, ‖T‖ * (r * 3) ≤ 1 / 4 := by
  refine ⟨min 1 (1 / (12 * (‖T‖ + 1))), by positivity, min_le_left _ _, fun r hr => ?_⟩
  have h1 : r ≤ 1 / (12 * (‖T‖ + 1)) := hr.trans (min_le_right _ _)
  have h2 : ‖T‖ * r ≤ ‖T‖ * (1 / (12 * (‖T‖ + 1))) := by gcongr
  have h3 : ‖T‖ * (1 / (12 * (‖T‖ + 1))) ≤ 1 / 12 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Finitely many constants bound the integrals over the manifold. -/
theorem sobolev_global : ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
    gradSq u ≤ ENNReal.ofReal (C * fullEnergy u) ∧
      ∫⁻ x, ‖u x‖ₑ ^ 6 ∂(vol M) ≤ ENNReal.ofReal (C * fullEnergy u ^ 3) := by
  obtain ⟨ε, hε0, hε1, hε2⟩ := sobolev_exists_eps Flat.heatPot_curlL
  obtain ⟨θ, hθ, hθm⟩ := sobolev_mat_close hε0
  obtain ⟨n, p, ℓ, A, Φ, G, hAℓ, hch, hcov⟩ := exists_atlas (M := M) hθ
  have hlocal : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
      ∫⁻ x in Φ i '' ball 0 1, nablaSq u x ∂(vol M) ≤ ENNReal.ofReal (C * fullEnergy u) ∧
      ∫⁻ x in Φ i '' ball 0 1, ‖u x‖ₑ ^ 6 ∂(vol M)
        ≤ ENNReal.ofReal (C * fullEnergy u ^ 3) := by
    intro i
    have h := hch i
    have hb : closedBall (0 : E) 1 ⊆ ball 0 8 := closedBall_subset_ball (by norm_num)
    obtain ⟨χ, hχ, hs, hone, -⟩ := levelChart_cutoff (S := Φ i '' closedBall 0 1)
      (O := Φ i '' ball 0 8)
      ((isCompact_closedBall _ _).image_of_continuousOn (h.smooth.continuousOn.mono hb)).isClosed
      (h.isOpen_image _ subset_rfl isOpen_ball) (image_mono hb)
    refine sobolev_chart_bounds h (by norm_num) hχ hs
      (fun x hx => hone x (image_mono ball_subset_closedBall hx)) fun y hy => ?_
    have h1 : ‖mat (G i) y - 1‖ ≤ ε := by
      refine hθm (G i y) ((h.close y hy).trans (le_trans ?_ hAℓ))
      have h2 := h.const_pos
      have h3 := h.scale_pos
      have h4 := (mem_ball_zero_iff.1 hy).le
      gcongr
    exact ⟨h1.trans hε1, hε2 _ h1⟩
  choose C hC hCu using hlocal
  refine ⟨∑ i, C i + 1, by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hC i).le
                           linarith, fun u hu => ?_⟩
  have hI : 0 ≤ fullEnergy u := integral_nonneg (sobolev_F_nonneg u)
  have hsum : ∀ (f : M → ℝ≥0∞) (J : ℝ), 0 ≤ J →
      (∀ i, ∫⁻ x in Φ i '' ball 0 1, f x ∂(vol M) ≤ ENNReal.ofReal (C i * J)) →
      ∫⁻ x, f x ∂(vol M) ≤ ENNReal.ofReal ((∑ i, C i + 1) * J) := by
    intro f J hJ hf
    calc ∫⁻ x, f x ∂(vol M) = ∫⁻ x in ⋃ i, Φ i '' ball 0 1, f x ∂(vol M) := by
          rw [hcov, Measure.restrict_univ]
      _ ≤ ∑' i, ∫⁻ x in Φ i '' ball 0 1, f x ∂(vol M) := lintegral_iUnion_le _ _
      _ ≤ ∑ i, ENNReal.ofReal (C i * J) := by
          rw [tsum_fintype]
          exact Finset.sum_le_sum fun i _ => hf i
      _ = ENNReal.ofReal ((∑ i, C i) * J) := by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hC i).le hJ]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr; linarith)
  exact ⟨hsum _ _ hI fun i => (hCu i u hu).1, hsum _ _ (pow_nonneg hI 3) fun i => (hCu i u hu).2⟩

/-- The inequality of Gaffney. -/
theorem gaffney : ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
    gradSq u ≤ ENNReal.ofReal (C * fullEnergy u) := by
  obtain ⟨C, hC, h⟩ := sobolev_global (M := M)
  exact ⟨C, hC, fun u hu => (h u hu).1⟩

/-- The Sobolev inequality. -/
theorem sobolev_six : ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
    lqNorm 6 u ≤ ENNReal.ofReal (C * √(fullEnergy u)) := by
  obtain ⟨C, hC, h⟩ := sobolev_global (M := M)
  refine ⟨C ^ (1 / 6 : ℝ), by positivity, fun u hu => ?_⟩
  have hI : 0 ≤ fullEnergy u := integral_nonneg (sobolev_F_nonneg u)
  have h1 : ∀ x, ‖u x‖ₑ ^ (6 : ℝ) = ‖u x‖ₑ ^ 6 := fun x => by
    rw [← ENNReal.rpow_natCast]
    norm_num
  have h2 : (C * fullEnergy u ^ 3) ^ (1 / 6 : ℝ) = C ^ (1 / 6 : ℝ) * √(fullEnergy u) := by
    rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hI,
      Real.sqrt_eq_rpow]
    norm_num
  rw [lqNorm, ← h2, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  simp_rw [h1]
  exact ENNReal.rpow_le_rpow (h u hu).2 (by norm_num)

/-- The inequality of Hölder between the exponents two, three and six. -/
theorem sobolev_interpolate {u : VF M} (hu : IsSmooth u) :
    lqNorm 3 u ≤ l2Sq u ^ (1 / 4 : ℝ) * lqNorm 6 u ^ (1 / 2 : ℝ) := by
  have hm : Measurable fun x => ‖u x‖ₑ := (sobolev_enorm_continuous hu).measurable
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (vol M) hpq
    (hm.pow_const (3 / 2 : ℝ)).aemeasurable (hm.pow_const (3 / 2 : ℝ)).aemeasurable
  have h2 : ∀ x, ((fun x => ‖u x‖ₑ ^ (3 / 2 : ℝ)) * fun x => ‖u x‖ₑ ^ (3 / 2 : ℝ)) x
      = ‖u x‖ₑ ^ (3 : ℝ) := fun x => by
    rw [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have h3 : ∀ x, (‖u x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ) = ‖u x‖ₑ ^ 2 := fun x => by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]
    norm_num
  have h4 : ∀ x, (‖u x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 : ℝ) = ‖u x‖ₑ ^ (6 : ℝ) := fun x => by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp_rw [h2, h3, h4] at h1
  rw [lqNorm, lqNorm, l2Sq]
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

/-- The norm of `L³` by interpolation. -/
theorem lq_three : ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u →
    lqNorm 3 u ≤ ENNReal.ofReal (C * √(√(l2Sq u).toReal * √(fullEnergy u))) := by
  obtain ⟨C, hC, h⟩ := sobolev_six (M := M)
  refine ⟨√C, by positivity, fun u hu => ?_⟩
  have hfin : l2Sq u ≠ ⊤ := by
    have := vol_finite (M := M)
    have h1 : l2Sq u = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂(vol M) :=
      lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal
      (volume_integrable (sobolev_normSq_continuous hu)) (ae_of_all _ fun x => by positivity)]
    exact ENNReal.ofReal_ne_top
  set a := (l2Sq u).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have h2 : √C * √(√a * √(fullEnergy u))
      = a ^ (1 / 4 : ℝ) * (C * √(fullEnergy u)) ^ (1 / 2 : ℝ) := by
    have h3 : a ^ (1 / 4 : ℝ) = √(√a) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha0]
      norm_num
    rw [h3, ← Real.sqrt_eq_rpow, Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_mul hC.le]
    ring
  rw [h2, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ha0 (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ha, ENNReal.ofReal_toReal hfin]
  refine (sobolev_interpolate hu).trans ?_
  gcongr
  exact h u hu

end ClosedNS
