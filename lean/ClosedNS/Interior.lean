-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Regular
public import ClosedNS.Interior.Level

/-!
# Points where the local norms grow slower stay regular

A variant of the second part of Proposition 6.1, with bounds of the velocity and its derivative in
`L²` in addition to `L⁶`. The proof uses one energy estimate for the two-form of the velocity and one for
its codifferential. Both do not see the pressure.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M]

variable [CompactSpace M] [T2Space M]

variable {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

omit [MeasurableSpace M] [BorelSpace M] in
/-- A cutoff function that is one near a closed set. -/
theorem interior_exists_cut {S V : Set M} (hS : IsClosed S) (hV : IsOpen V) (hSV : S ⊆ V) :
    ∃ χ : M → ℝ, interior_Cut V χ ∧ ∀ x ∈ S, ∀ᶠ z in 𝓝 x, χ z = 1 := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := levelChart_cutoff hS hV hSV
  exact ⟨χ, ⟨h1, h2, h4⟩, h3⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- A larger cutoff function that is one near the support of a given one. -/
theorem interior_exists_outer {V : Set M} {χ : M → ℝ} (hV : IsOpen V) (hχ : interior_Cut V χ) :
    ∃ η : M → ℝ, interior_Pair V η χ := by
  obtain ⟨η, h1, h2⟩ := interior_exists_cut (isClosed_tsupport χ) hV hχ.supp
  exact ⟨η, h1, hχ, h2⟩

/-- If the norms of `H¹` and `L⁶` in an open set `O` grow at a rate below the critical one, the
velocity stays bounded near every point of `O`. -/
theorem interior_bounded (hc : SmoothEndo c) {T κ B : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (hκ1 : κ < 1 / 4) {u : ℝ → VF M} {p : ℝ → M → ℝ} (h : IsClassical c T u p)
    (hglob : ∀ t ∈ Ico 0 T, gradSq (u t) + l2Sq (u t)
      ≤ ENNReal.ofReal (B * (T - t) ^ (-(1 / 2) : ℝ))) {O : Set M} (hO : IsOpen O)
    (hloc : ∀ t ∈ Ico 0 T, ∫⁻ x in O, (nablaSq (u t) x + ‖u t x‖ₑ ^ 2) ∂(vol M)
      ≤ ENNReal.ofReal (B * (T - t) ^ (-(1 / 2) + 2 * κ)))
    (hloc6 : ∀ t ∈ Ico 0 T, ∫⁻ x in O, ‖u t x‖ₑ ^ 6 ∂(vol M)
      ≤ ENNReal.ofReal (B * (T - t) ^ (-(3 / 2) + 6 * κ))) {x₀ : M} (hx₀ : x₀ ∈ O) :
    ∃ W ∈ 𝓝 x₀, ∃ B' : ℝ, ∀ t ∈ Ico 0 T, ∀ x ∈ W, ‖u t x‖ ≤ B' := by
  -- a chart about the point
  obtain ⟨n, q, ℓ, A, Φ, G, hsmall, hch, hcov⟩ := exists_atlas (M := M) (θ := 1 / 100) (by norm_num)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ x₀ : x₀ ∈ ⋃ i, Φ i '' ball 0 1)
  set V : Set M := O ∩ Φ i '' ball 0 1 with hVdef
  have hV : IsOpen V := hO.inter ((hch i).isOpen_image _ interior_ball_le isOpen_ball)
  have hVO : V ⊆ O := inter_subset_left
  have hVΦ : V ⊆ Φ i '' ball 0 1 := inter_subset_right
  -- the cutoff functions, from the smallest to the largest
  obtain ⟨c₄, k4, hc₄⟩ := interior_exists_cut (S := {x₀}) isClosed_singleton hV
    (singleton_subset_iff.2 ⟨hx₀, hi⟩)
  obtain ⟨c₃, h34⟩ := interior_exists_outer hV k4
  obtain ⟨c₂, h23⟩ := interior_exists_outer hV h34.outer
  obtain ⟨c₁, h12⟩ := interior_exists_outer hV h23.outer
  obtain ⟨c₀, h01⟩ := interior_exists_outer hV h12.outer
  -- the rates with a nonnegative constant
  have hle : ∀ t ∈ Ico 0 T, ∀ s : ℝ, ENNReal.ofReal (B * (T - t) ^ s)
      ≤ ENNReal.ofReal (|B| * (T - t) ^ s) := fun t ht s =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self B)
      (Real.rpow_nonneg (by linarith [ht.2]) s))
  obtain ⟨K, hK, hR, hY⟩ := interior_level_one hc hκ h hO (abs_nonneg B)
    (fun t ht => (hloc t ht).trans (hle t ht _)) (fun t ht => (hloc6 t ht).trans (hle t ht _))
    (hch i) hsmall hVΦ hVO h01 h12
  obtain ⟨B', hB'⟩ := interior_level_two hc h (hch i) hsmall hVΦ h12 h23 h34 hK hR hY
  exact ⟨{x | c₄ x = 1}, hc₄ x₀ rfl, B', fun t ht x hx => hB' t ht x hx⟩

end ClosedNS
