-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.ChartSource
public import ClosedNS.Flat.ProfileCut
public import ClosedNS.Defect.Abstract
public import ClosedNS.Defect.Chart

/-!
# The error of the shrinking profile on the manifold

Lemma 4.1 and estimate (4.3) in the form that the proof uses. The error in the differential equation
is estimated against solenoidal fields. Its metric part may grow like `(1 - s)^(-1/4)`. After the heat
flow is applied, the error in the integral equation is bounded up to the final time.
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

variable (𝓜 : EnergyModel M) {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V} {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V}

/-- Lemma 4.1 and estimate (4.3), with the sign condition `0 ≤ (A + 1) ℓ` on the size of the metric
error. The condition follows from the charts if there is at least one center. -/
theorem defect_profile (hS : IsHeat 𝓜 S D) (hQ : IsSource 𝓜 Q) (P : Flat.Profile) (Cc : ℝ)
    (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∃ CR : ℝ, 0 < CR ∧
    ∀ (a : ℝ → E → E) (ϖ : ℝ → E → ℝ) (p : Fin N → M) (ℓ ρ A : ℝ) (Φ : Fin N → E → M)
      (G : Fin N → E → E →L[ℝ] E), Flat.IsGoodCutoff P Cc R a ϖ →
      (∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) → ℓ ≤ 1 → 4 * R ≤ ρ → A * ℓ * R ≤ 1 →
      (Pairwise fun i j => Disjoint (Φ i '' ball 0 (4 * R)) (Φ j '' ball 0 (4 * R))) →
      0 ≤ (A + 1) * ℓ →
      ∀ α : ℝ → 𝓜.V, (∀ s, α s = ∑ j, 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a s))) →
        ContinuousOn α (Ico 0 1) ∧
        (∀ s ∈ Ico (0 : ℝ) 1, ‖α s‖ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ)) ∧
        ∀ s ∈ Ico (0 : ℝ) 1, ‖α s - S (ℓ ^ 2 * s) (α 0)
          - ∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ))‖
          ≤ C * R ^ (-(3 / 2) : ℝ) + CR * ((A + 1) * ℓ) := by
  obtain ⟨C₁, hC₁, hnorm⟩ := defect_norm_bound 𝓜 Cc
  obtain ⟨Ca, hCa, hpairs⟩ := defect_residual_pair 𝓜 Cc
  obtain ⟨Cm, hCm, hmet⟩ := defect_metric (M := M)
  refine ⟨N * C₁ + 4 * (N * Ca) + 1, by positivity, fun R hR => ?_⟩
  obtain ⟨CR, hCR, hres⟩ := hpairs R hR
  refine ⟨4 * (N * CR) + 1, by positivity, ?_⟩
  intro a ϖ p ℓ ρ A Φ G hcut hch hℓ hRρ hA hdis hsign α hα
  have hR0 : 0 < R := by linarith
  have hRp : 0 ≤ R ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hR0.le _
  have hw : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ (1 - s) ^ (-(1 / 4) : ℝ) := fun s hs =>
    Real.rpow_nonneg (by linarith [hs.2]) _
  -- the case of no center
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have h0 : ∀ s, α s = 0 := fun s => by rw [hα s]; simp
    refine ⟨continuousOn_const.congr fun s _ => h0 s, fun s hs => ?_, fun s _ => ?_⟩
    · rw [h0 s, norm_zero]
      exact mul_nonneg (by positivity) (hw s hs)
    · simp only [h0, map_zero, sub_zero, smul_zero, intervalIntegral.integral_zero, norm_zero]
      positivity
  have hℓ0 : 0 < ℓ := (hch ⟨0, hN⟩).scale_pos
  have hA0 : 0 < A := (hch ⟨0, hN⟩).const_pos
  have hAℓ : A * ℓ ≤ 1 := le_trans (by nlinarith [mul_pos hA0 hℓ0]) hA
  obtain ⟨r, hr, hfam, hϖs, hϖ0⟩ := defect_cutoff_family hcut
  have hrρ : r < ρ := by linarith
  have hW := fun j => hmet (p j) ℓ ρ A (Φ j) (G j) (hch j) hℓ hAℓ
  set f : Fin N → ℝ → 𝓜.V := fun j s => 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a s)) with hf
  set g : Fin N → ℝ → 𝓜.V := fun j s =>
    𝓜.ofField (push ℓ ρ (Φ j) (G j) fun x => deriv (fun t => a t x) s) with hg
  have hfc : ∀ j, ContinuousOn (f j) (Ico 0 1) := fun j =>
    defect_path_cont 𝓜 (hch j) (hW j) hrρ hfam
  have hgc : ∀ j, ContinuousOn (g j) (Ico 0 1) := fun j =>
    defect_path_cont 𝓜 (hch j) (hW j) hrρ hfam.deriv
  have hαf : ∀ s, α s = ∑ j, f j s := hα
  have hαc : ContinuousOn α (Ico 0 1) :=
    (continuousOn_finsetSum Finset.univ fun j _ => hfc j).congr fun s _ => hαf s
  set β : ℝ → 𝓜.V := fun s => ∑ j, g j s with hβ
  have hβc : ContinuousOn β (Ico 0 1) := continuousOn_finsetSum Finset.univ fun j _ => hgc j
  refine ⟨hαc, fun s hs => ?_, ?_⟩
  · rw [hαf s]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hnorm P R a ϖ (p j) ℓ ρ A (Φ j)
      (G j) hR hcut (hch j) hℓ hRρ hA s hs).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hw s hs)
    have : 0 ≤ (N : ℝ) * Ca := by positivity
    linarith
  -- the time derivative of the sum
  have hder : ∀ s ∈ Ico (0 : ℝ) 1, ∀ φ : Sol M,
      ⟪𝓜.j (α s), 𝓜.toH φ⟫_ℝ - ⟪𝓜.j (α 0), 𝓜.toH φ⟫_ℝ
        = ∫ σ in (0 : ℝ)..s, ⟪𝓜.j (β σ), 𝓜.toH φ⟫_ℝ := by
    intro s hs φ
    have hi : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        IntervalIntegrable (fun σ => ⟪𝓜.j (g j σ), 𝓜.toH φ⟫_ℝ) volume 0 s := fun j _ => by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs.1]
      exact ContinuousOn.inner (𝕜 := ℝ) (𝓜.j.continuous.comp_continuousOn
        ((hgc j).mono fun x hx => ⟨hx.1, hx.2.trans_lt hs.2⟩)) continuousOn_const
    simp only [hαf, hβ, map_sum, sum_inner]
    rw [intervalIntegral.integral_finsetSum hi, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => defect_path_deriv 𝓜 (hch j) (hW j) hrρ hfam hs φ
  -- fields in different charts do not interact
  have hQs : ∀ s ∈ Ico (0 : ℝ) 1, Q (α s) (α s) = ∑ j, Q (f j s) (f j s) := by
    intro s hs
    have hsub : tsupport (a s) ⊆ ball 0 (4 * R) :=
      (hfam.tsupport_le hs.2).trans (closedBall_subset_ball (by linarith))
    have hcross : ∀ i j, i ≠ j → Q (f i s) (f j s) = 0 := fun i j hij =>
      defect_source_cross 𝓜 hQ (hch i) (hch j) (hfam.test hrρ hs) (hfam.test hrρ hs)
        ((hdis hij).mono (image_mono hsub) (image_mono hsub))
    have h1 : Q (α s) (α s) = ∑ j, ∑ i, Q (f i s) (f j s) := by
      rw [hαf s, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      simp
    rw [h1]
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_eq_single j (fun i _ hij => hcross i j hij) fun hj => absurd (Finset.mem_univ j) hj
  have hmain := defect_duhamel 𝓜 hS hQ hℓ0 (B₁ := N * (Ca * R ^ (-(3 / 2) : ℝ)))
    (B₂ := N * (CR * ((A + 1) * ℓ))) (by positivity) (by positivity) hαc hβc hder ?_
  · intro s hs
    refine (hmain s hs).trans ?_
    have h1 : 0 ≤ (N * C₁ + 1) * R ^ (-(3 / 2) : ℝ) := by positivity
    nlinarith
  · intro σ hσ φ
    have he : (ℓ ^ 2)⁻¹ * ⟪𝓜.j (β σ), 𝓜.toH φ⟫_ℝ + ⟪α σ, 𝓜.toV φ⟫_ℝ
        - ℓ ^ (-(1 / 2) : ℝ) * ⟪Q (α σ) (α σ), 𝓜.toV φ⟫_ℝ
        = ∑ j, ∫ y in ball (0 : E) ρ, ⟪defect_res (mat (G j)) (fun y => (dens (G j) y)⁻¹) (ℓ ^ 2)
          (a σ) (fun x => deriv (fun t => a t x) σ) (ϖ σ) y, hat ℓ (Φ j) (G j) φ.1 y⟫_ℝ := by
      rw [hQs σ hσ, hαf σ]
      simp only [hβ, map_sum, sum_inner, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ =>
        defect_equation 𝓜 hQ (hch j) (hW j) hrρ hfam (hϖs σ hσ.2) (hϖ0 σ hσ.2) hσ φ
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
      hres P a ϖ (p j) ℓ ρ A (Φ j) (G j) hcut (hch j) hℓ hRρ hA σ hσ φ).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

theorem profile_defect (hS : IsHeat 𝓜 S D) (hQ : IsSource 𝓜 Q) (P : Flat.Profile) (Cc : ℝ)
    (N : ℕ) (hN : 1 ≤ N) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∃ CR : ℝ, 0 < CR ∧
    ∀ (a : ℝ → E → E) (ϖ : ℝ → E → ℝ) (p : Fin N → M) (ℓ ρ A : ℝ) (Φ : Fin N → E → M)
      (G : Fin N → E → E →L[ℝ] E), Flat.IsGoodCutoff P Cc R a ϖ →
      (∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) → ℓ ≤ 1 → 4 * R ≤ ρ → A * ℓ * R ≤ 1 →
      (Pairwise fun i j => Disjoint (Φ i '' ball 0 (4 * R)) (Φ j '' ball 0 (4 * R))) →
      ∀ α : ℝ → 𝓜.V, (∀ s, α s = ∑ j, 𝓜.ofField (push ℓ ρ (Φ j) (G j) (a s))) →
        ContinuousOn α (Ico 0 1) ∧
        (∀ s ∈ Ico (0 : ℝ) 1, ‖α s‖ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ)) ∧
        ∀ s ∈ Ico (0 : ℝ) 1, ‖α s - S (ℓ ^ 2 * s) (α 0)
          - ∫ σ in (0 : ℝ)..s, ℓ ^ (3 / 2 : ℝ) • D (ℓ ^ 2 * (s - σ)) (Q (α σ) (α σ))‖
          ≤ C * R ^ (-(3 / 2) : ℝ) + CR * ((A + 1) * ℓ) := by
  obtain ⟨C, hC, H⟩ := defect_profile 𝓜 hS hQ P Cc N
  refine ⟨C, hC, fun R hR => ?_⟩
  obtain ⟨CR, hCR, H'⟩ := H R hR
  refine ⟨CR, hCR, ?_⟩
  intro a ϖ p ℓ ρ A Φ G hcut hch hℓ hRρ hA hdis
  have h1 := (hch ⟨0, hN⟩).scale_pos
  have h2 := (hch ⟨0, hN⟩).const_pos
  exact H' a ϖ p ℓ ρ A Φ G hcut hch hℓ hRρ hA hdis (by positivity)

end ClosedNS
