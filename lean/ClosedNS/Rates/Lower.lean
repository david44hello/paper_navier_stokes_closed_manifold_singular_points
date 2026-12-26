-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Rates.Parts

/-!
# The gradient from below

The gradient of a solenoidal field that is close to the sum of the moved cutoff fields has the
full rate from below.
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

variable (𝓜 : EnergyModel M)

theorem rates_ofReal_comb {C g q m n e : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ g) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (he : 0 ≤ e) :
    2 * (ENNReal.ofReal C * (2 * ENNReal.ofReal g + 2 * ENNReal.ofReal q)
        + ENNReal.ofReal m * ENNReal.ofReal n) + 2 * ENNReal.ofReal e
      = ENNReal.ofReal (2 * (C * (2 * g + 2 * q) + m * n) + 2 * e) := by
  have h2 : ∀ t : ℝ, ENNReal.ofReal (2 * t) = 2 * ENNReal.ofReal t := fun t => by
    rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), h2, h2,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hC,
    ENNReal.ofReal_mul hm, ENNReal.ofReal_add (by positivity) (by positivity), h2, h2]

variable [T2Space M] [CompactSpace M]

theorem rates_lower (hAB1 : Flat.AlpogeBuckmaster_4_1_and_4_2) (P : Flat.Profile) {Cc A C' : ℝ}
    (hCc : 0 < Cc) (hA : 0 < A) (hC' : 0 < C') (hctl : rates_Control 𝓜 C') :
    ∃ η₀ R₁ c₁ : ℝ, 0 < η₀ ∧ 0 < c₁ ∧ ∀ R : ℝ, 1 ≤ R → R₁ ≤ R → ∃ ℓ₁ : ℝ, 0 < ℓ₁ ∧
      ∀ (N : ℕ) (a : ℝ → E → E) (ϖ : ℝ → E → ℝ) (p : Fin N → M) (ℓ ρ : ℝ) (Φ : Fin N → E → M)
        (G : Fin N → E → E →L[ℝ] E), Flat.IsGoodCutoff P Cc R a ϖ →
        (∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) → ℓ ≤ ℓ₁ → R ≤ ρ →
        (Pairwise fun i j => Disjoint (Φ i '' ball 0 R) (Φ j '' ball 0 R)) → ∀ _ : Fin N,
        ∀ s ∈ Ico (0 : ℝ) 1, ∀ w ∈ Sol M, ∀ z : 𝓜.V, ‖z‖ ≤ η₀ * (1 - s) ^ (-(1 / 4) : ℝ) →
          𝓜.ofField w = 𝓜.ofField (rates_total ℓ ρ Φ G (a s)) + z →
          ENNReal.ofReal (c₁ * (1 - s) ^ (-(1 / 2) : ℝ)) ≤ gradSq w := by
  obtain ⟨c, hc, hgrad⟩ := rates_flat_grad hAB1 P
  obtain ⟨C, hC, htot⟩ := rates_total_grad (M := M)
  obtain ⟨I, hI, hsq⟩ := rates_flat_sq
  refine ⟨min 1 (c / (32 * C * C')), 16 * Cc / c, c / (8 * C), by positivity, by positivity,
    fun R hR hR₁ => ?_⟩
  have hR0 : 0 < R := by linarith
  set K : ℝ := (Cc * (1 + R)) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min (1 / A) (c / (16 * C * I * K * A)), by positivity, ?_⟩
  intro N a ϖ p ℓ ρ Φ G ha h hℓ hRρ hd j s hs w hw z hz hwz
  set η := min 1 (c / (32 * C * C')) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (32 * C * C') ≤ c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hℓ0 := (h j).scale_pos
  have hℓ1 : ℓ * A ≤ 1 := (le_div_iff₀ hA).1 (hℓ.trans (min_le_left _ _))
  have hℓ2 : ℓ * (16 * C * I * K * A) ≤ c :=
    (le_div_iff₀ (by positivity)).1 (hℓ.trans (min_le_right _ _))
  have h1s : 0 < 1 - s := by linarith [hs.2]
  set X := (1 - s) ^ (-(1 / 2) : ℝ) with hX
  have hX1 : 1 ≤ X := rates_one_le h1s (by linarith [hs.1]) (by norm_num)
  have hX2 : ((1 - s) ^ (-(1 / 4) : ℝ)) ^ 2 = X := by
    rw [rates_rpow_pow h1s]
    norm_num [hX]
  have htest := ha.cutoff.test s hs.2
  have hv := rates_total_mem h hRρ htest
  set v := rates_total ℓ ρ Φ G (a s) with hvd
  obtain ⟨r, hr, hrz⟩ := rates_rest 𝓜 hw hv (z := -z) (by rw [hwz]; abel)
  have h1 : gradSq r.1 ≤ ENNReal.ofReal (C' * η ^ 2 * X) := by
    refine le_self_add.trans ((hctl r).1.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hrz, norm_neg, ← hX2, mul_assoc, ← mul_pow]
    gcongr
  have h2 : gradSq v ≤ 2 * gradSq w + 2 * ENNReal.ofReal (C' * η ^ 2 * X) := by
    rw [hr]
    exact (rates_gradSq_add hw.1 r.2.1).trans (by gcongr)
  have h3 := hgrad Cc R a hR ha.cutoff s hs
  have h4 := htot ℓ ρ A R N p Φ G h hRρ hd (a s) htest j
  have h5 := hsq P Cc R a ϖ hR ha s hs
  by_cases htop : gradSq w = ⊤
  · rw [htop]
    exact le_top
  have h6 : ENNReal.ofReal (c * X)
      ≤ 2 * (ENNReal.ofReal C * (2 * ENNReal.ofReal (gradSq w).toReal
            + 2 * ENNReal.ofReal (C' * η ^ 2 * X))
          + ENNReal.ofReal (C * (A * ℓ) ^ 2) * ENNReal.ofReal (I * K * X))
        + 2 * ENNReal.ofReal (Cc * R⁻¹) := by
    rw [ENNReal.ofReal_toReal htop]
    refine h3.trans ?_
    gcongr
    refine h4.trans ?_
    gcongr
  rw [rates_ofReal_comb hC.le ENNReal.toReal_nonneg (by positivity) (by positivity)
    (by positivity) (by positivity)] at h6
  have h7 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal (rates_lower_real (C' := C') (η := η)
    (b := 2 * (C * (A * ℓ) ^ 2 * (I * K))) (e := Cc * R⁻¹) hc hC hX1 ?_ ?_ ?_ ?_)
  · have h8 : η ^ 2 ≤ η := by nlinarith
    calc 4 * C * (C' * η ^ 2) ≤ 4 * C * (C' * η) := by gcongr
      _ = η * (32 * C * C') / 8 := by ring
      _ ≤ c / 8 := by gcongr
  · have h8 : (A * ℓ) ^ 2 ≤ A * ℓ := by nlinarith [mul_pos hA hℓ0]
    calc 2 * (C * (A * ℓ) ^ 2 * (I * K)) ≤ 2 * (C * (A * ℓ) * (I * K)) := by gcongr
      _ = ℓ * (16 * C * I * K * A) / 8 := by ring
      _ ≤ c / 8 := by gcongr
  · have h8 := (div_le_iff₀ hc).1 hR₁
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ hR0]
    linarith
  · refine h7.trans (le_of_eq ?_)
    ring

end ClosedNS
