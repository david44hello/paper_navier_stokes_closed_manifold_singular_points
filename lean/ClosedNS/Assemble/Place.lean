-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Change
public import ClosedNS.Rates
public import ClosedNS.Regular

/-!
# The places of the profiles

The images of the charts about separated centers are disjoint, the initial change lies near the
centers, and it is orthogonal to harmonic fields.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

variable {N : ℕ} {p : Fin N → M} {ℓ ρ A R K : ℝ} {Φ : Fin N → E → M}
  {G : Fin N → E → E →L[ℝ] E} {V : Fin N → E → E}

/-- Charts about separated centers have disjoint images. -/
theorem assemble_disjoint (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hℓ : 0 < ℓ)
    (hR : 4 * R ≤ ρ) (hK : 16 * R ≤ K)
    (hsep : ∀ i j, i ≠ j → ENNReal.ofReal (K * ℓ) ≤ riemannianEDist (𝓡 3) (p i) (p j)) :
    Pairwise fun i j => Disjoint (Φ i '' ball 0 (4 * R)) (Φ j '' ball 0 (4 * R)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hyz⟩
  have hy1 : ‖y‖ < 4 * R := mem_ball_zero_iff.1 hy
  have hz1 : ‖z‖ < 4 * R := mem_ball_zero_iff.1 hz
  have h1 := (h i).dist_le y (ball_subset_ball hR hy)
  have h2 := (h j).dist_le z (ball_subset_ball hR hz)
  rw [hyz, riemannianEDist_comm] at h2
  have h3 := (hsep i j hij).trans ((riemannianEDist_triangle (I := 𝓡 3)).trans (add_le_add h1 h2))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h3
  refine h3.not_gt ((ENNReal.ofReal_lt_ofReal_iff ?_).2 ?_)
  · have : 0 < R := by linarith [norm_nonneg y]
    have : 0 < K := by linarith
    positivity
  · have h4 := mul_lt_mul_of_pos_left (add_lt_add hy1 hz1) (by positivity : 0 < 2 * ℓ)
    have h5 := mul_le_mul_of_nonneg_right hK hℓ.le
    linarith

/-- The initial velocity differs from the given one only near the centers. -/
theorem assemble_support [T2Space M] (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hℓ : 0 < ℓ)
    (hR : R ≤ ρ) (hK : 8 * R < K) (hV : ∀ j, Flat.IsTestField (ball 0 R) (V j))
    {b u₀ : VF M} (k : ℝ) (hu₀ : u₀ - b = ∑ j, k • push ℓ ρ (Φ j) (G j) (V j)) :
    closure {x | u₀ x ≠ b x} ⊆ ⋃ j, geoBall (p j) (K * ℓ / 4) := by
  have hc : IsClosed (⋃ j, Φ j '' tsupport (V j)) := isClosed_iUnion_of_finite fun j =>
    ((hV j).compact.isCompact.image_of_continuousOn ((h j).smooth.continuousOn.mono
      ((hV j).support.trans (ball_subset_ball hR)))).isClosed
  refine (closure_minimal (fun x hx => ?_) hc).trans (iUnion_mono fun j => ?_)
  · by_contra hn
    refine hx (sub_eq_zero.1 ?_)
    rw [← Pi.sub_apply, hu₀, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.smul_apply, chartInt_push_zero (h j) (V j) fun hj => hn (mem_iUnion.2 ⟨j, hj⟩),
      smul_zero]
  · rintro _ ⟨y, hy, rfl⟩
    have h1 := (hV j).support hy
    have h2 : ‖y‖ < R := mem_ball_zero_iff.1 h1
    refine ((h j).dist_le y (ball_subset_ball hR h1)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff ?_).2 ?_)
    · have : 0 < K := by linarith [norm_nonneg y]
      positivity
    · have h3 := mul_lt_mul_of_pos_left h2 (by positivity : 0 < 8 * ℓ)
      have h4 := mul_lt_mul_of_pos_right hK hℓ
      linarith

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The change of the initial velocity is orthogonal to harmonic fields. -/
theorem assemble_harmonic (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hR : R ≤ ρ)
    (hV : ∀ j, Flat.IsTestField (ball 0 R) (V j)) {b u₀ : VF M} (k : ℝ)
    (hu₀ : u₀ - b = ∑ j, k • push ℓ ρ (Φ j) (G j) (V j)) {f : VF M} (hf : IsHarmonic f) :
    ∫ x, ⟪u₀ x - b x, f x⟫_ℝ ∂(vol M) = 0 := by
  have h1 : ∀ x, ⟪u₀ x - b x, f x⟫_ℝ = ∑ j, k * ⟪push ℓ ρ (Φ j) (G j) (V j) x, f x⟫_ℝ := by
    intro x
    have h2 : u₀ x - b x = ∑ j, k • push ℓ ρ (Φ j) (G j) (V j) x := by
      rw [← Pi.sub_apply, hu₀, Finset.sum_apply]
      rfl
    rw [h2, sum_inner]
    exact Finset.sum_congr rfl fun j _ => real_inner_smul_left _ _ _
  have h2 : ∀ j, Integrable (fun x => ⟪push ℓ ρ (Φ j) (G j) (V j) x, f x⟫_ℝ) (vol M) := fun j =>
    regular_integrable (continuous_iff_continuousAt.2 fun x =>
      (smooth_at_inner ((rates_push (h j) hR (hV j)).1.1 x) (hf.smooth x)).continuousAt)
  simp only [h1]
  rw [integral_finsetSum _ fun j _ => (h2 j).const_mul k]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul, push_harmonic (h j) hR (hV j) hf, mul_zero]

end ClosedNS
