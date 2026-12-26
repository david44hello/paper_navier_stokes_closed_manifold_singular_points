-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Energy
public import ClosedNS.Sobolev
public import ClosedNS.Flat.ProfileCut
public import ClosedNS.Rates.Lower
public import ClosedNS.Rates.Centers

/-!
# Growth at the centers and away from them

Section 7, for fields that are the sum of the localized profiles and a small remainder: the two-sided
rate of the gradient, unbounded velocity in every neighborhood of each center, and better rates near
every other point.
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

variable (𝓜 : EnergyModel M)

theorem scaled_rates (hAB1 : Flat.AlpogeBuckmaster_4_1_and_4_2) (P : Flat.Profile) {κ Cc A : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1 / 4) (hCc : 0 < Cc) (hA : 0 < A) (N : ℕ) (hN : 1 ≤ N) :
    ∃ η₀ R₁ c₁ C₁ : ℝ, 0 < η₀ ∧ 0 < c₁ ∧ 0 < C₁ ∧ ∀ R : ℝ, 1 ≤ R → R₁ ≤ R →
    ∃ ℓ₁ : ℝ, 0 < ℓ₁ ∧ ∀ (a : ℝ → E → E) (ϖ : ℝ → E → ℝ) (p : Fin N → M) (ℓ ρ : ℝ)
      (Φ : Fin N → E → M) (G : Fin N → E → E →L[ℝ] E), Flat.IsGoodCutoff P Cc R a ϖ →
      (∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) → ℓ ≤ ℓ₁ → ℓ ≤ 1 → 4 * R ≤ ρ →
      (Pairwise fun i j => Disjoint (Φ i '' ball 0 (4 * R)) (Φ j '' ball 0 (4 * R))) →
      ∀ (z : ℝ → 𝓜.V) (w : ℝ → VF M), (∀ s ∈ Ico (0 : ℝ) 1, w s ∈ Sol M) →
        (∀ s ∈ Ico (0 : ℝ) 1, ‖z s‖ ≤ η₀ * (1 - s) ^ (κ - 1 / 4)) →
        (∀ s ∈ Ico (0 : ℝ) 1,
          𝓜.ofField (w s) = ∑ j, 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a s)) + z s) →
        (∀ s ∈ Ico (0 : ℝ) 1, ENNReal.ofReal (c₁ * (1 - s) ^ (-(1 / 2) : ℝ)) ≤ gradSq (w s) ∧
          gradSq (w s) + l2Sq (w s) ≤ ENNReal.ofReal (C₁ * (1 - s) ^ (-(1 / 2) : ℝ))) ∧
        (∀ j, ∀ O ∈ 𝓝 (p j), ∀ B s₀ : ℝ, s₀ < 1 →
          ∃ s ∈ Ioo s₀ 1, 0 ≤ s ∧ ∃ x ∈ O, B < ‖w s x‖) ∧
        ∀ x, x ∉ range p → ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∃ B : ℝ, ∀ s ∈ Ico (0 : ℝ) 1,
          ∫⁻ y in O, (nablaSq (w s) y + ‖w s y‖ₑ ^ 2) ∂(vol M)
              ≤ ENNReal.ofReal (B * (1 - s) ^ (-(1 / 2) + 2 * κ)) ∧
            ∫⁻ y in O, ‖w s y‖ₑ ^ 6 ∂(vol M)
              ≤ ENNReal.ofReal (B * (1 - s) ^ (-(3 / 2) + 6 * κ)) := by
  obtain ⟨C', hC', hctl⟩ := rates_energy_control 𝓜
  obtain ⟨ηa, Ra, c₁, hηa, hc₁, hlow⟩ := rates_lower 𝓜 hAB1 P hCc hA hC' hctl
  obtain ⟨ηb, Rb, hηb, hunb⟩ := rates_unbounded 𝓜 hAB1 P hC' hctl
  obtain ⟨Cd, hCd, hnorm⟩ := defect_norm_bound 𝓜 Cc
  set η := min ηa ηb with hη
  have hη0 : 0 < η := lt_min hηa hηb
  refine ⟨η, max Ra Rb, c₁, C' * (N * Cd + η) ^ 2, hη0, hc₁, by positivity, fun R hR hR₁ => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨ℓ₁, hℓ₁, hlow⟩ := hlow R hR ((le_max_left _ _).trans hR₁)
  refine ⟨min ℓ₁ (1 / (A * R)), lt_min hℓ₁ (by positivity), ?_⟩
  intro a ϖ p ℓ ρ Φ G ha h hℓ hℓ1 hRρ hd z w hw hz hwz
  have hRρ' : R ≤ ρ := by linarith
  have hsub : ball (0 : E) R ⊆ ball 0 (4 * R) := ball_subset_ball (by linarith)
  have hd' : Pairwise fun i j => Disjoint (Φ i '' ball 0 R) (Φ j '' ball 0 R) := fun i j hij =>
    (hd hij).mono (image_mono hsub) (image_mono hsub)
  have hAℓ : A * ℓ * R ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hℓ.trans (min_le_right _ _))
    linarith
  have hwz' : ∀ s ∈ Ico (0 : ℝ) 1,
      𝓜.ofField (w s) = 𝓜.ofField (rates_total ℓ ρ Φ G (a s)) + z s := fun s hs => by
    rw [hwz s hs, rates_total, rates_ofField_sum 𝓜 _ fun j =>
      (rates_push (h j) hRρ' (ha.cutoff.test s hs.2)).1]
  have hz' : ∀ s ∈ Ico (0 : ℝ) 1, ‖z s‖ ≤ η * (1 - s) ^ (-(1 / 4) : ℝ) := fun s hs => by
    refine (hz s hs).trans (mul_le_mul_of_nonneg_left ?_ hη0.le)
    exact Real.rpow_le_rpow_of_exponent_ge (by linarith [hs.2]) (by linarith [hs.1]) (by linarith)
  have hpow : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ (1 - s) ^ (-(1 / 4) : ℝ) := fun s hs =>
    Real.rpow_nonneg (by linarith [hs.2]) _
  refine ⟨fun s hs => ⟨?_, ?_⟩, ?_, fun x hx => ?_⟩
  · exact hlow N a ϖ p ℓ ρ Φ G ha h (hℓ.trans (min_le_left _ _)) hRρ' hd' ⟨0, hN⟩ s hs (w s)
      (hw s hs) (z s)
      ((hz' s hs).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hpow s hs))) (hwz' s hs)
  · refine (hctl ⟨w s, hw s hs⟩).1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : ‖𝓜.toV ⟨w s, hw s hs⟩‖ ≤ (N * Cd + η) * (1 - s) ^ (-(1 / 4) : ℝ) := by
      rw [← rates_ofField, hwz s hs]
      refine (norm_add_le _ _).trans ?_
      rw [add_mul]
      refine add_le_add ((norm_sum_le _ _).trans ?_) (hz' s hs)
      refine (Finset.sum_le_sum fun j _ =>
        hnorm P R a ϖ (p j) ℓ ρ A (Φ j) (G j) hR ha (h j) hℓ1 hRρ hAℓ s hs).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, rates_rpow_pow (by linarith [hs.2] : 0 < 1 - s)] at h2
    norm_num at h2
    rw [mul_assoc]
    norm_num
    exact mul_le_mul_of_nonneg_left h2 hC'.le
  · exact hunb Cc A R ((le_max_right _ _).trans hR₁) N a p ℓ ρ Φ G ha.cutoff h hRρ' hd' z w hw
      (fun s hs => (hz' s hs).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (hpow s hs))) hwz'
  · exact rates_regular 𝓜 hC' hκ1 hctl ha.cutoff h hRρ' hw hz hwz' hx

end ClosedNS
