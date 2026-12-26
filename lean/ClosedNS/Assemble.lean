-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Assemble.Fields
public import ClosedNS.Assemble.Scale
public import ClosedNS.Assemble.Place
public import ClosedNS.Scaled
public import ClosedNS.Rates
public import ClosedNS.Change
public import ClosedNS.Interior

/-!
# The theorem for viscosity one

Theorem 1.2 for viscosity one and a general smooth term of order zero, from the scaled solution,
its regularity and the growth rates.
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

theorem unit_viscosity (hAB1 : Flat.AlpogeBuckmaster_4_1_and_4_2)
    (hAB3 : Flat.AlpogeBuckmaster_4_3) (hPV : Flat.PineauVicol_9_1) (P : Flat.Profile)
    {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hc : SmoothEndo c) (N : ℕ)
    (hN : 1 ≤ N) (b : Sol M) :
    ∃ (K₀ T₀ c₁ C₁ : ℝ), 0 < K₀ ∧ 0 < T₀ ∧ 0 < c₁ ∧ 0 < C₁ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ Cp Cs : ℝ → ℝ, ∀ (T : ℝ) (p : Fin N → M), 0 < T → T < T₀ →
      (∀ i j, i ≠ j → ENNReal.ofReal (K * √T) ≤ riemannianEDist (𝓡 3) (p i) (p j)) →
      ∃ (u₀ : VF M) (u : ℝ → VF M) (q : ℝ → M → ℝ), u₀ ∈ Sol M ∧ IsClassical c T u q ∧ u 0 = u₀ ∧
        {x | IsSingularAt T u x} = range p ∧
        closure {x | u₀ x ≠ b.1 x} ⊆ ⋃ i, geoBall (p i) (K * √T / 4) ∧
        (∀ q, 1 ≤ q → q < 3 → lqNorm q (u₀ - b.1) ≤ ENNReal.ofReal (Cp q * √T ^ (3 / q - 1))) ∧
        (∀ s, 0 ≤ s → s < 1 / 2 →
          sobolevNorm s (u₀ - b.1) ≤ ENNReal.ofReal (Cs s * √T ^ (1 / 2 - s))) ∧
        (∀ h : VF M, IsHarmonic h → ∫ x, ⟪u₀ x - b.1 x, h x⟫_ℝ ∂(vol M) = 0) ∧
        ∀ t ∈ Ico 0 T, ENNReal.ofReal (c₁ * (T - t) ^ (-(1 / 2) : ℝ)) ≤ gradSq (u t) ∧
          gradSq (u t) ≤ ENNReal.ofReal (C₁ * (T - t) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨𝓜⟩ : Nonempty (EnergyModel M) := exists_energyModel
  obtain ⟨S, D, _, _, _, _, _, hS, -⟩ := exists_heat 𝓜
  obtain ⟨Q, _, hQ, -⟩ := exists_source 𝓜 hS
  obtain ⟨Z, _, _, hZ, -⟩ := exists_zeroOrder 𝓜 hS hc
  obtain ⟨r₀, A, hr₀, hA, hchart⟩ := exists_scaledChart (M := M)
  obtain ⟨κ, Cc, Es, hκ, hκ1, hCc, hfin, hEs, hsol⟩ :=
    exists_scaled_solution 𝓜 hAB1 hAB3 hPV P hS hQ hc hZ N hN hA
  obtain ⟨η₀, R₁, c₁, C₁, hη₀, hc₁, hC₁, hrates⟩ := scaled_rates 𝓜 hAB1 P hκ hκ1 hCc hA N hN
  obtain ⟨R, ℓ₀, ε, a, ϖ, hR, hR₁, hℓ₀, hℓ₀1, hε, ha, hEsR, hsol⟩ := hsol η₀ R₁ hη₀
  obtain ⟨ℓ₁, hℓ₁, hrates⟩ := hrates R hR hR₁
  obtain ⟨_, _, hdef⟩ := profile_defect 𝓜 hS hQ P Cc N hN
  obtain ⟨_, _, hdef⟩ := hdef R hR
  obtain ⟨Ce, hCe, hEb⟩ := assemble_finDim_bound Es hEs
  obtain ⟨hLq, hSob⟩ := change_norms (M := M) N hR (B := Cc + Ce * η₀) (by positivity)
  choose! Cp _ hCp using hLq
  choose! Cs _ hCs using hSob
  have hR0 : 0 < R := by linarith
  -- the largest scale
  obtain ⟨m, hm, hmℓ₀, hmℓ₁, hmr, hmA, hmε⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ ℓ₀ ∧ m ≤ ℓ₁ ∧
      m ≤ r₀ / (4 * R) ∧ m ≤ 1 / (A * R) ∧ m ≤ (ε / (‖𝓜.toV b‖ + 1)) ^ 2 := by
    refine ⟨min ℓ₀ (min ℓ₁ (min (r₀ / (4 * R)) (min (1 / (A * R))
      ((ε / (‖𝓜.toV b‖ + 1)) ^ 2)))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  refine ⟨16 * R, m ^ 2, c₁, C₁, by positivity, by positivity, hc₁, hC₁, fun K hK =>
    ⟨Cp, Cs, fun T p hT hTm hsep => ?_⟩⟩
  set ℓ := √T with hℓdef
  have hℓ : 0 < ℓ := Real.sqrt_pos.2 hT
  have hℓT : ℓ ^ 2 = T := Real.sq_sqrt hT.le
  have hℓm : ℓ ≤ m := Real.sqrt_le_left hm.le |>.2 hTm.le
  have hℓ1 : ℓ ≤ 1 := hℓm.trans (hmℓ₀.trans hℓ₀1)
  have hRρ : 4 * R ≤ r₀ / ℓ := by
    rw [le_div_iff₀ hℓ, mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (hℓm.trans hmr)
  have hRρ' : R ≤ r₀ / ℓ := by linarith
  have hAR : A * ℓ * R ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hℓm.trans hmA)
    linarith
  have hAℓ : A * ℓ ≤ 1 := (le_mul_of_one_le_right (by positivity) hR).trans hAR
  choose Φ G hΦ using fun j => hchart (p j) ℓ hℓ hℓ1
  have hdisj := assemble_disjoint hΦ hℓ hRρ hK hsep
  -- the scaled solution
  have hk : ℓ ^ (-(1 / 2) : ℝ) * ℓ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hℓ]
    norm_num
  have hv₀ : ‖ℓ ^ (1 / 2 : ℝ) • 𝓜.toV b‖ ≤ ε := by
    have h1 : 0 < ‖𝓜.toV b‖ + 1 := by positivity
    have h2 : ℓ ^ (1 / 2 : ℝ) ≤ ε / (‖𝓜.toV b‖ + 1) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_left (by positivity) |>.2 (hℓm.trans hmε)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ε / (‖𝓜.toV b‖ + 1) * (‖𝓜.toV b‖ + 1) := by
          gcongr
          linarith
      _ = ε := div_mul_cancel₀ _ h1.ne'
  obtain ⟨γ, z, hγ, hγη, hzc, hz, hv⟩ :=
    hsol p ℓ (r₀ / ℓ) Φ G hΦ (hℓm.trans hmℓ₀) hRρ hdisj _ hv₀
  set v : ℝ → 𝓜.V := fun s => ∑ j, 𝓜.ofField (push ℓ (r₀ / ℓ) (Φ j) (G j) (a s)) + z s with hvdef
  obtain ⟨hv0, hveq⟩ := hv v fun _ => rfl
  have hvc : ContinuousOn v (Ico 0 1) := (hdef a ϖ p ℓ (r₀ / ℓ) A Φ G ha hΦ hℓ1 hRρ hAR hdisj _
    fun _ => rfl).1.add hzc
  have hmild := assemble_mild hℓ hvc hveq
  rw [hℓT] at hmild
  -- the initial velocity
  have hV : ∀ j, Flat.IsTestField (ball 0 R) (a 0 + γ j) := fun j =>
    Flat.flow_test_add (ha.cutoff.test 0 one_pos) (hEsR _ (hγ j))
  have hVb : ∀ j y, ‖(a 0 + γ j) y‖ ≤ Cc + Ce * η₀ ∧
      ‖Flat.grad (a 0 + γ j) y‖ ≤ Cc + Ce * η₀ := fun j =>
    assemble_init_bound ha hCc hCe (hEsR _ (hγ j)) (hEb _ (hγ j)) (hγη j)
  have hpush : ∀ j, ℓ ^ (-(1 / 2) : ℝ) • push ℓ (r₀ / ℓ) (Φ j) (G j) (a 0 + γ j) ∈ Sol M := fun j =>
    Submodule.smul_mem _ _ (rates_push (hΦ j) hRρ' (hV j)).1
  have hsum : ∑ j, ℓ ^ (-(1 / 2) : ℝ) • push ℓ (r₀ / ℓ) (Φ j) (G j) (a 0 + γ j) ∈ Sol M :=
    Submodule.sum_mem _ fun j _ => hpush j
  set u₀ : VF M := b.1 + ∑ j, ℓ ^ (-(1 / 2) : ℝ) • push ℓ (r₀ / ℓ) (Φ j) (G j) (a 0 + γ j)
    with hu₀def
  have hu₀ : u₀ ∈ Sol M := Submodule.add_mem _ b.2 hsum
  have hdiff : u₀ - b.1 = ∑ j, ℓ ^ (-(1 / 2) : ℝ) • push ℓ (r₀ / ℓ) (Φ j) (G j) (a 0 + γ j) :=
    add_sub_cancel_left _ _
  have hinit : ℓ ^ (-(1 / 2) : ℝ) • v (0 / T) = 𝓜.ofField u₀ := by
    rw [zero_div, hv0, smul_add, smul_smul, hk, one_smul, Finset.smul_sum, hu₀def,
      assemble_ofField_add 𝓜 b.2 hsum, rates_ofField 𝓜 b.2, rates_ofField_sum 𝓜 _ hpush]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (assemble_ofField_smul 𝓜 _ (rates_push (hΦ j) hRρ' (hV j)).1).symm
  obtain ⟨u, q, hcl, hu0, huv⟩ := mild_classical hS hQ hc hZ hmild hu₀ hinit
  -- the scaled velocity
  set w : ℝ → VF M := fun s => ℓ ^ (1 / 2 : ℝ) • u (T * s) with hwdef
  have hts : ∀ s ∈ Ico (0 : ℝ) 1, T * s ∈ Ico 0 T := fun s hs =>
    ⟨mul_nonneg hT.le hs.1, mul_lt_of_lt_one_right hT hs.2⟩
  have husol : ∀ t ∈ Ico 0 T, u t ∈ Sol M := fun t ht =>
    mem_Sol.2 ⟨hcl.smooth_u.slice ht, hcl.div_free t ht⟩
  have hwsol : ∀ s ∈ Ico (0 : ℝ) 1, w s ∈ Sol M := fun s hs =>
    Submodule.smul_mem _ _ (husol _ (hts s hs))
  have hwv : ∀ s ∈ Ico (0 : ℝ) 1, 𝓜.ofField (w s)
      = ∑ j, 𝓜.ofField (push ℓ (r₀ / ℓ) (Φ j) (G j) (a s)) + z s := fun s hs => by
    rw [hwdef, assemble_ofField_smul 𝓜 _ (husol _ (hts s hs)), huv _ (hts s hs), smul_smul,
      mul_comm (ℓ ^ (1 / 2 : ℝ)), hk, one_smul, mul_div_cancel_left₀ s hT.ne']
  have huw : ∀ t ∈ Ico 0 T, u t = ℓ ^ (-(1 / 2) : ℝ) • w (t / T) := fun t _ => by
    change _ = ℓ ^ (-(1 / 2) : ℝ) • ℓ ^ (1 / 2 : ℝ) • u (T * (t / T))
    rw [smul_smul, hk, one_smul, mul_div_cancel₀ t hT.ne']
  obtain ⟨hr1, hr2, hr3⟩ := hrates a ϖ p ℓ (r₀ / ℓ) Φ G ha hΦ (hℓm.trans hmℓ₁) hℓ1 hRρ hdisj z w
    hwsol hz hwv
  have hgrad := assemble_grad_rates hT (fun s hs => (hwsol s hs).1) huw hr1
  refine ⟨u₀, u, q, hu₀, hcl, hu0 hT, ?_, ?_, fun q hq _ => ?_, fun s hs hs' => ?_,
    fun h hh => ?_, fun t ht => ⟨(hgrad t ht).1, le_self_add.trans (hgrad t ht).2⟩⟩
  · exact assemble_singular_set hc hT hκ hκ1 hcl (fun s hs => (hwsol s hs).1) huw
      (fun t ht => (hgrad t ht).2) hr2 hr3
  · exact assemble_support hΦ hℓ hRρ' (by linarith) hV _ hdiff
  · rw [hdiff]
    exact hCp q hq p ℓ _ A Φ G _ hΦ hℓ1 hRρ' hV fun j y => (hVb j y).1
  · rw [hdiff]
    exact hCs s hs hs' p ℓ _ A Φ G _ hΦ hℓ1 hRρ' hAℓ hV hVb
  · exact assemble_harmonic hΦ hRρ' hV _ hdiff hh

end ClosedNS
