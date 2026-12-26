-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defs

/-!
# The interior estimate on cylinders without their final time

The lemma of Pineau and Vicol is stated in `ClosedNS.Defs` as printed, on backward cylinders that
contain their final time. Here the same estimate is derived for cylinders without it.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace ClosedNS.Flat

/-- The estimate of `PineauVicol_9_1` for solutions in the cylinder without its final time. -/
def InteriorEstimate : Prop :=
  ∀ (k : ℕ) (ε A : ℝ), 0 < ε → ε < 1 → 0 < A → ∃ C : ℝ, ∀ (r t₀ : ℝ) (x₀ : E)
    (u : ℝ → E → E) (p : ℝ → E → ℝ), 0 < r →
    ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioo (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r) →
    ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioo (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r) →
    (∀ t ∈ Ioo (t₀ - r ^ 2) t₀, ∀ x ∈ ball x₀ r,
      deriv (fun s => u s x) t + adv (u t) (u t) x - lap (u t) x + gradient (p t) x = 0) →
    (∀ t ∈ Ioo (t₀ - r ^ 2) t₀, ∀ x ∈ ball x₀ r, divg (u t) x = 0) →
    (∀ t ∈ Ioo (t₀ - r ^ 2) t₀, ∀ x ∈ ball x₀ r, ‖u t x‖ ≤ A / r) →
    ∀ t ∈ Ioo (t₀ - ((1 - ε) * r) ^ 2) t₀, ∀ x ∈ ball x₀ ((1 - ε) * r),
      ‖iteratedFDeriv ℝ k (u t) x‖ ≤ C * r⁻¹ ^ (k + 1)

/-- The printed estimate at the top center of a cylinder of radius `ε r` gives the estimate in
the cylinder without the final time. -/
theorem interiorEstimate_of_pineauVicol (h : PineauVicol_9_1) : InteriorEstimate := by
  intro k ε A hε hε1 hA
  obtain ⟨C, hC⟩ := h k (1 / 2) A (by norm_num) (by norm_num) hA
  refine ⟨C * ε⁻¹ ^ (k + 1), fun r t₀ x₀ u p hr hu hp hmom hdiv hbd t ht x hx => ?_⟩
  have hρ : 0 < ε * r := mul_pos hε hr
  have hρr : ε * r ≤ r := by nlinarith
  have hx' : dist x x₀ < (1 - ε) * r := mem_ball.mp hx
  have hball : ball x (ε * r) ⊆ ball x₀ r :=
    ball_subset_ball' (by nlinarith)
  have htime : Ioc (t - (ε * r) ^ 2) t ⊆ Ioo (t₀ - r ^ 2) t₀ := by
    intro s hs
    refine ⟨?_, hs.2.trans_lt ht.2⟩
    have h1 := hs.1
    have h2 := ht.1
    have h3 : ((1 - ε) * r) ^ 2 + (ε * r) ^ 2 ≤ r ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hε.le (sub_nonneg.mpr hε1.le)) (sq_nonneg r)]
    linarith
  have hsub := prod_mono htime hball
  have hopen : IsOpen (Ioo (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r) := isOpen_Ioo.prod isOpen_ball
  have key := hC (ε * r) t x u p hρ (hu.mono hsub) (hp.mono hsub) (fun s hs y hy => by
      have hsy : (s, y) ∈ Ioo (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r := ⟨htime hs, hball hy⟩
      have hdiff : DifferentiableAt ℝ (fun z : ℝ × E => u z.1 z.2) (s, y) :=
        ((hu _ hsy).contDiffAt (hopen.mem_nhds hsy)).differentiableAt (by simp)
      have hd : DifferentiableAt ℝ (fun τ => u τ y) s :=
        hdiff.comp (f := fun τ : ℝ => (τ, y)) s
          (differentiableAt_id.prodMk (differentiableAt_const y))
      rw [hd.derivWithin (uniqueDiffOn_Ioc _ _ s hs)]
      exact hmom s (htime hs) y (hball hy))
    (fun s hs y hy => hdiv s (htime hs) y (hball hy))
    (fun s hs y hy => (hbd s (htime hs) y (hball hy)).trans
      (div_le_div_of_nonneg_left hA.le hρ hρr))
    t ⟨by nlinarith [sq_pos_of_pos hρ], le_rfl⟩ x (mem_ball_self (by positivity))
  refine key.trans (le_of_eq ?_)
  rw [mul_inv, mul_pow, mul_assoc]

end ClosedNS.Flat
