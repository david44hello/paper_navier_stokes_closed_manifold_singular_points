-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartInt
public import ClosedNS.Sobolev
public import ClosedNS.Change.Bounds
public import ClosedNS.Change.Harmonic
public import ClosedNS.Change.Interp

/-!
# The size of the initial change, and harmonic fields

For solenoidal test fields that are carried from charts at scale `ℓ` to the manifold: the norms of
`L^q` and `H^s` of their sum, when the fields and their gradients are bounded, and the orthogonality to
harmonic fields.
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

theorem change_norms (N : ℕ) {R B : ℝ} (hR : 1 ≤ R) (hB : 0 < B) :
    (∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (p : Fin N → M) (ℓ ρ A : ℝ) (Φ : Fin N → E → M)
      (G : Fin N → E → E →L[ℝ] E) (V : Fin N → E → E),
      (∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) → ℓ ≤ 1 → R ≤ ρ →
      (∀ j, Flat.IsTestField (ball 0 R) (V j)) → (∀ j y, ‖V j y‖ ≤ B) →
      lqNorm q (∑ j, ℓ ^ (-(1 / 2) : ℝ) • push ℓ ρ (Φ j) (G j) (V j))
        ≤ ENNReal.ofReal (C * ℓ ^ (3 / q - 1))) ∧
    ∀ s : ℝ, 0 ≤ s → s < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ (p : Fin N → M) (ℓ ρ A : ℝ)
      (Φ : Fin N → E → M) (G : Fin N → E → E →L[ℝ] E) (V : Fin N → E → E),
      (∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) → ℓ ≤ 1 → R ≤ ρ → A * ℓ ≤ 1 →
      (∀ j, Flat.IsTestField (ball 0 R) (V j)) →
      (∀ j y, ‖V j y‖ ≤ B ∧ ‖Flat.grad (V j) y‖ ≤ B) →
      sobolevNorm s (∑ j, ℓ ^ (-(1 / 2) : ℝ) • push ℓ ρ (Φ j) (G j) (V j))
        ≤ ENNReal.ofReal (C * ℓ ^ (1 / 2 - s)) := by
  have hv := change_ballVol_nonneg R
  refine ⟨fun q hq => ?_, fun s hs hs' => ?_⟩
  · refine ⟨3 * N * B * (N * change_ballVol R) ^ (1 / q) + 1, by positivity,
      fun p ℓ ρ A Φ G V h hℓ hRρ hV hVB => ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hq0 : 0 < q := by linarith
      simp [lqNorm, hq0]
    have hℓ0 := (h ⟨0, hN⟩).scale_pos
    refine (change_lqNorm_le h hℓ0 hRρ hV hB hVB hq).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    linarith
  · obtain ⟨C₀, hC₀, hgrad⟩ := change_gradSq_le (M := M)
    set b := 9 * N ^ 3 * B ^ 2 * change_ballVol R with hb
    set c := C₀ * N ^ 3 * B ^ 2 * change_ballVol R with hc
    have hb0 : 0 ≤ b := by positivity
    have hc0 : 0 ≤ c := by positivity
    obtain ⟨C, hC, hsob⟩ := change_sobolev (M := M) hs hs' (a := b + c + 1) (by positivity)
    refine ⟨C, hC, fun p ℓ ρ A Φ G V h hℓ hRρ hA hV hVB => ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Finset.univ_eq_empty, Finset.sum_empty, change_sobolev_zero]
      exact zero_le
    have hℓ0 := (h ⟨0, hN⟩).scale_pos
    have h1 := change_l2Sq_le h hℓ0 hRρ hV hB fun j y => (hVB j y).1
    have h2 := hgrad ℓ ρ A R B N p Φ G V h hℓ0 hRρ hA (h ⟨0, hN⟩).const_pos hB hV hVB
    rw [← hb] at h1
    rw [← hc] at h2
    refine hsob ℓ _ hℓ0 (change_total_smooth h hRρ hV)
      (h1.trans (ENNReal.ofReal_le_ofReal ?_)) ((add_le_add h1 h2).trans ?_)
    · gcongr
      linarith
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : ℓ ≤ ℓ⁻¹ := hℓ.trans ((one_le_inv₀ hℓ0).2 hℓ)
      calc b * ℓ + c * ℓ⁻¹ ≤ b * ℓ⁻¹ + c * ℓ⁻¹ := by gcongr
        _ = (b + c) * ℓ⁻¹ := by ring
        _ ≤ (b + c + 1) * ℓ⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hℓ0.le)

theorem push_harmonic {p : M} {ℓ ρ A R : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}
    (hΦ : IsScaledChart p ℓ ρ A Φ G) (hR : R ≤ ρ) {V : E → E} (hV : Flat.IsTestField (ball 0 R) V)
    {h : VF M} (hh : IsHarmonic h) : ∫ x, ⟪push ℓ ρ Φ G V x, h x⟫_ℝ ∂(vol M) = 0 :=
  change_push_harmonic hΦ hR hV hh

end ClosedNS
