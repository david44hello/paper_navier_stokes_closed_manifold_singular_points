-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defs
public import ClosedNS.Inputs
public import ClosedNS.Assemble
public import ClosedNS.Paper.Main.Norms

/-!
# Theorem 1.2

The theorem for viscosity one, in the time variable `ν t` and for the velocity divided by `ν`,
gives the theorem for every viscosity. Both viscous operators are of the form that is treated
there.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

section Scaling

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {𝒱 : Viscosity} {ν T : ℝ}

set_option linter.unusedSectionVars false in
/-- The left side of the momentum equation after a change of the scale. -/
theorem main_momentum_scale {a : ℝ} (ha : 0 < a) {u : ℝ → VF M} {p : ℝ → M → ℝ}
    (hu : JointSmooth (Ico 0 (a * T)) u) {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) (e : ℝ) :
    derivWithin (fun s => (a • u (a * s)) x) (Ico 0 T) t
        + nabla (a • u (a * t)) x ((a • u (a * t)) x)
        + (e * a) • (codiff (rot (a • u (a * t))) x + (a • u (a * t)) x
          - c x ((a • u (a * t)) x)) + grad (fun y => a ^ 2 * p (a * t) y) x
      = a ^ 2 • (derivWithin (fun s => u s x) (Ico 0 (a * T)) (a * t)
        + nabla (u (a * t)) x (u (a * t) x)
        + e • (codiff (rot (u (a * t))) x + u (a * t) x - c x (u (a * t) x))
        + grad (p (a * t)) x) := by
  have hs : IsSmooth (u (a * t)) := hu.slice ((main_time_mem ha).2 ht)
  have h1 : derivWithin (fun s => (a • u (a * s)) x) (Ico 0 T) t
      = a ^ 2 • derivWithin (fun s => u s x) (Ico 0 (a * T)) (a * t) :=
    main_deriv_scale ha hu ht x
  have h2 : nabla (a • u (a * t)) x ((a • u (a * t)) x)
      = a ^ 2 • nabla (u (a * t)) x (u (a * t) x) := by
    have h := main_nabla_smul a (hs x) ((a • u (a * t)) x)
    refine Eq.trans h ?_
    rw [Pi.smul_apply, map_smul, smul_smul, sq]
  rw [h1, h2, main_viscous_smul a c hs x, main_grad_smul, smul_smul, smul_add, smul_add,
    smul_add, smul_smul (a ^ 2) e, show e * a * a = a ^ 2 * e by ring]

/-- A classical solution for viscosity one gives a solution for viscosity `ν`. -/
theorem main_to_solution (hν : 0 < ν)
    (hc : ∀ u : VF M, (∀ x, divg u x = 0) → ∀ x,
      𝒱.op u x = codiff (rot u) x + u x - c x (u x))
    {u : ℝ → VF M} {p : ℝ → M → ℝ} (h : IsClassical c (ν * T) u p) :
    IsSolution ν 𝒱 T (ν • u 0) (fun t => ν • u (ν * t)) fun t x => ν ^ 2 * p (ν * t) x := by
  have hd : ∀ t ∈ Ico 0 T, ∀ x, divg (ν • u (ν * t)) x = 0 := fun t ht => by
    have ht' := (main_time_mem (T := T) (t := t) hν).2 ht
    exact (sol_smul ν ⟨h.smooth_u.slice ht', h.div_free _ ht'⟩).2
  refine ⟨main_joint_scale hν h.smooth_u, main_jointFun_scale hν h.smooth_p, fun t ht x => ?_,
    hd, by simp⟩
  have h1 := main_momentum_scale (c := c) (p := p) hν h.smooth_u ht x 1
  have h2 := h.momentum _ ((main_time_mem hν).2 ht) x
  rw [one_smul, h2, smul_zero, one_mul] at h1
  rw [hc _ (hd t ht)]
  exact h1

/-- A solution for viscosity `ν` gives a classical solution for viscosity one. -/
theorem main_to_classical (hν : 0 < ν)
    (hc : ∀ u : VF M, (∀ x, divg u x = 0) → ∀ x,
      𝒱.op u x = codiff (rot u) x + u x - c x (u x))
    {u₀ : VF M} {u : ℝ → VF M} {p : ℝ → M → ℝ} (h : IsSolution ν 𝒱 T u₀ u p) :
    IsClassical c (ν * T) (fun t => ν⁻¹ • u (ν⁻¹ * t)) fun t x => ν⁻¹ ^ 2 * p (ν⁻¹ * t) x := by
  have hi : 0 < ν⁻¹ := inv_pos.2 hν
  have hT : ν⁻¹ * (ν * T) = T := inv_mul_cancel_left₀ hν.ne' T
  have hu : JointSmooth (Ico 0 (ν⁻¹ * (ν * T))) u := by
    rw [hT]
    exact h.smooth_u
  have hp : JointSmoothFun (Ico 0 (ν⁻¹ * (ν * T))) p := by
    rw [hT]
    exact h.smooth_p
  have hm : ∀ t ∈ Ico 0 (ν * T), ν⁻¹ * t ∈ Ico 0 T := fun t ht => by
    have ht' := (main_time_mem hi).2 ht
    rwa [hT] at ht'
  have hs : JointSmooth (Ico 0 T) u := h.smooth_u
  refine ⟨main_joint_scale hi hu, main_jointFun_scale hi hp, fun t ht => ?_, fun t ht x => ?_⟩
  · exact (sol_smul ν⁻¹ ⟨hs.slice (hm t ht), h.div_free _ (hm t ht)⟩).2
  have h1 := main_momentum_scale (c := c) (p := p) hi hu ht x ν
  have h2 := h.momentum _ (hm t ht) x
  rw [hc _ (h.div_free _ (hm t ht))] at h2
  rw [hT, h2, smul_zero, mul_inv_cancel₀ hν.ne', one_smul] at h1
  exact h1

end Scaling

/-- The statement for one viscous operator, from the solution for viscosity one. -/
theorem main_transfer {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
    [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
    {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hce : SmoothEndo c)
    {𝒱 : Viscosity} (hc : ∀ u : VF M, (∀ x, divg u x = 0) → ∀ x,
      𝒱.op u x = codiff (rot u) x + u x - c x (u x))
    {ν T K c₀ C₀ c₁ C₁ : ℝ} (hν : 0 < ν) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hcc : c₀ ≤ √c₁)
    (hCC : √C₁ ≤ C₀) {Cp Cs Cp' Cs' : ℝ → ℝ} (hCp : ∀ q, Cp' q ≤ Cp q) (hCs : ∀ s, Cs' s ≤ Cs s)
    {N : ℕ} {p : Fin N → M} {b v₀ : VF M} {v : ℝ → VF M} {r : ℝ → M → ℝ} (hv₀ : v₀ ∈ Sol M)
    (hv : IsClassical c (ν * T) v r) (h0 : v 0 = v₀)
    (hsing : {x | IsSingularAt (ν * T) v x} = range p)
    (hsupp : closure {x | v₀ x ≠ (ν⁻¹ • b) x} ⊆ ⋃ i, geoBall (p i) (K * √(ν * T) / 4))
    (hlq : ∀ q, 1 ≤ q → q < 3 →
      lqNorm q (v₀ - ν⁻¹ • b) ≤ ENNReal.ofReal (Cp' q * √(ν * T) ^ (3 / q - 1)))
    (hsob : ∀ s, 0 ≤ s → s < 1 / 2 →
      sobolevNorm s (v₀ - ν⁻¹ • b) ≤ ENNReal.ofReal (Cs' s * √(ν * T) ^ (1 / 2 - s)))
    (hharm : ∀ h : VF M, IsHarmonic h → ∫ x, ⟪v₀ x - (ν⁻¹ • b) x, h x⟫_ℝ ∂(vol M) = 0)
    (hrate : ∀ t ∈ Ico 0 (ν * T),
      ENNReal.ofReal (c₁ * (ν * T - t) ^ (-(1 / 2) : ℝ)) ≤ gradSq (v t) ∧
        gradSq (v t) ≤ ENNReal.ofReal (C₁ * (ν * T - t) ^ (-(1 / 2) : ℝ))) :
    ∃ (u₀ : VF M) (u : ℝ → VF M) (q : ℝ → M → ℝ),
      IsSmooth u₀ ∧ (∀ x, divg u₀ x = 0) ∧ IsSolution ν 𝒱 T u₀ u q ∧
      (∀ u' q', IsSolution ν 𝒱 T u₀ u' q' → ∀ t ∈ Ico 0 T, u' t = u t) ∧
      {x | IsSingularAt T u x} = range p ∧
      closure {x | u₀ x ≠ b x} ⊆ ⋃ i, geoBall (p i) (K * √(ν * T) / 4) ∧
      (∀ q, 1 ≤ q → q < 3 →
        lqNorm q (u₀ - b) ≤ ENNReal.ofReal (Cp q * ν * √(ν * T) ^ (3 / q - 1))) ∧
      (∀ s, 0 ≤ s → s < 1 / 2 →
        sobolevNorm s (u₀ - b) ≤ ENNReal.ofReal (Cs s * ν * √(ν * T) ^ (1 / 2 - s))) ∧
      (∀ h : VF M, IsHarmonic h → ∫ x, ⟪u₀ x - b x, h x⟫_ℝ ∂(vol M) = 0) ∧
      ∀ t ∈ Ico 0 T,
        ENNReal.ofReal (c₀ * ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ))
            ≤ gradSq (u t) ^ (1 / 2 : ℝ) ∧
          gradSq (u t) ^ (1 / 2 : ℝ)
            ≤ ENNReal.ofReal (C₀ * ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ)) := by
  have hs := sol_smul ν (mem_Sol.1 hv₀)
  have hb : b = ν • ν⁻¹ • b := by rw [smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
  have hdiff : ν • v₀ - b = ν • (v₀ - ν⁻¹ • b) := by
    conv_lhs => rw [hb]
    rw [smul_sub]
  have hdiffx : ∀ x, (ν • v₀) x - b x = ν • (v₀ x - (ν⁻¹ • b) x) := fun x => congrFun hdiff x
  have hbound : ∀ {A A' L e : ℝ} {n : ℝ≥0∞}, 0 ≤ L → A' ≤ A → n ≤ ENNReal.ofReal (A' * L ^ e) →
      ENNReal.ofReal ν * n ≤ ENNReal.ofReal (A * ν * L ^ e) := by
    intro A A' L e n hL hA hn
    refine (mul_le_mul_right hn _).trans ?_
    rw [← ENNReal.ofReal_mul hν.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := mul_le_mul_of_nonneg_right hA (mul_nonneg hν.le (Real.rpow_nonneg hL e))
    linarith
  refine ⟨ν • v₀, fun t => ν • v (ν * t), fun t x => ν ^ 2 * r (ν * t) x, hs.1, hs.2, ?_, ?_, ?_,
    ?_, fun q hq hq3 => ?_, fun s hs0 hs1 => ?_, fun h hh => ?_, fun t ht => ?_⟩
  · have h := main_to_solution hν hc hv
    rwa [h0] at h
  · intro u' q' h' t ht
    have h1 : ν⁻¹ • u' (ν⁻¹ * 0) = v 0 := by
      rw [mul_zero, h'.initial, h0, smul_smul, inv_mul_cancel₀ hν.ne', one_smul]
    have h2 := classical_unique hce (main_to_classical hν hc h') hv h1 (ν * t)
      ((main_time_mem hν).2 ht)
    simp only [inv_mul_cancel_left₀ hν.ne'] at h2
    simp only
    rw [← h2, smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
  · rw [← hsing]
    ext x
    exact main_singular_iff hν
  · have h : {x | (ν • v₀) x ≠ b x} = {x | v₀ x ≠ (ν⁻¹ • b) x} := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, ← sub_ne_zero, hdiffx x, ← sub_ne_zero (a := v₀ x)]
      exact smul_ne_zero_iff_right hν.ne'
    rwa [h]
  · rw [hdiff, main_lqNorm_smul (by linarith) hν.le]
    exact hbound (Real.sqrt_nonneg _) (hCp q) (hlq q hq hq3)
  · rw [hdiff, main_sobolevNorm_smul hν]
    exact hbound (Real.sqrt_nonneg _) (hCs s) (hsob s hs0 hs1)
  · have h1 : ∀ x, ⟪(ν • v₀) x - b x, h x⟫_ℝ = ν * ⟪v₀ x - (ν⁻¹ • b) x, h x⟫_ℝ := fun x => by
      rw [hdiffx x, real_inner_smul_left]
    simp_rw [h1]
    rw [integral_const_mul, hharm h hh, mul_zero]
  · have ht' := (main_time_mem (T := T) (t := t) hν).2 ht
    have hd : 0 < T - t := sub_pos.2 ht.2
    have hf : 0 ≤ ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hν.le _) (Real.rpow_nonneg hd.le _)
    have hroot : ∀ a : ℝ, 0 < a → ENNReal.ofReal (√a * (ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ)))
        = (ENNReal.ofReal (ν ^ 2)
          * ENNReal.ofReal (a * (ν * T - ν * t) ^ (-(1 / 2) : ℝ))) ^ (1 / 2 : ℝ) := by
      intro a ha
      have hr := Real.rpow_nonneg (mul_pos hν hd).le (-(1 / 2) : ℝ)
      rw [← ENNReal.ofReal_mul (sq_nonneg ν), ← mul_sub, ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (sq_nonneg ν) (mul_nonneg ha.le hr)) (by norm_num), main_rate hν hd ha,
        mul_assoc]
    have h := hrate _ ht'
    rw [main_gradSq_smul hν.le (hv.smooth_u.slice ht')]
    constructor
    · refine (ENNReal.ofReal_le_ofReal ?_).trans ((hroot c₁ hc₁).le.trans
        (ENNReal.rpow_le_rpow (mul_le_mul_right h.1 _) (by norm_num)))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hcc hf
    · refine ((ENNReal.rpow_le_rpow (mul_le_mul_right h.2 _) (by norm_num)).trans
        (hroot C₁ hC₁).ge).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hCC hf

/-- **Theorem 1.2.** Given a profile `P` as in Hypothesis 1.1 and the three cited results `hAB1`, `hAB3`
and `hPV`, let `M` be a compact Hausdorff smooth three-manifold without boundary with a smooth
Riemannian metric and its Borel sets, `ν > 0`, `N ≥ 1`, and `b` a smooth solenoidal vector field on `M`.
There are `K, T₀ > 0`, `0 < c ≤ C`, `C_p` and `C_s` such that the following holds for both viscous
operators, for all `0 < T < T₀` and all points `p₁, …, p_N` with pairwise Riemannian distance at least `K √(ν T)`.
There is a smooth solenoidal initial velocity `u₀` with a solution `(u, q)` of the unforced equations,
smooth on `[0, T) × M`, whose velocity is unique among such solutions. Its singular points at time `T`
are exactly `p₁, …, p_N`. The support of `u₀ - b` lies in the geodesic balls of radius `K √(ν T) / 4` about
them. With `ℓ = √(ν T)` its norm is at most `C_p ν ℓ^(3/p - 1)` in `L^p` for `1 ≤ p < 3` and at most
`C_s ν ℓ^(1/2 - s)` in `H^s` for `0 ≤ s < 1/2`, and it is orthogonal to all harmonic fields. For `0 ≤ t < T` the `L²` norm of the covariant derivative of the velocity
lies between `c ν^(3/4) (T - t)^(-1/4)` and `C ν^(3/4) (T - t)^(-1/4)`. -/
theorem theorem_1_2 (hAB1 : Flat.AlpogeBuckmaster_4_1_and_4_2)
    (hAB3 : Flat.AlpogeBuckmaster_4_3) (hPV : Flat.PineauVicol_9_1) (P : Flat.Profile)
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
    [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
    (ν : ℝ) (hν : 0 < ν) (N : ℕ) (hN : 1 ≤ N) (b : VF M) (hb : IsSmooth b)
    (hb' : ∀ x, divg b x = 0) :
    ∃ (K T₀ c C : ℝ) (Cp Cs : ℝ → ℝ), 0 < K ∧ 0 < T₀ ∧ 0 < c ∧ c ≤ C ∧
      ∀ (𝒱 : Viscosity) (T : ℝ) (p : Fin N → M), 0 < T → T < T₀ →
      (∀ i j, i ≠ j → ENNReal.ofReal (K * √(ν * T)) ≤ riemannianEDist (𝓡 3) (p i) (p j)) →
      ∃ (u₀ : VF M) (u : ℝ → VF M) (q : ℝ → M → ℝ),
        IsSmooth u₀ ∧ (∀ x, divg u₀ x = 0) ∧ IsSolution ν 𝒱 T u₀ u q ∧
        (∀ u' q', IsSolution ν 𝒱 T u₀ u' q' → ∀ t ∈ Ico 0 T, u' t = u t) ∧
        {x | IsSingularAt T u x} = range p ∧
        closure {x | u₀ x ≠ b x} ⊆ ⋃ i, geoBall (p i) (K * √(ν * T) / 4) ∧
        (∀ q, 1 ≤ q → q < 3 →
          lqNorm q (u₀ - b) ≤ ENNReal.ofReal (Cp q * ν * √(ν * T) ^ (3 / q - 1))) ∧
        (∀ s, 0 ≤ s → s < 1 / 2 →
          sobolevNorm s (u₀ - b) ≤ ENNReal.ofReal (Cs s * ν * √(ν * T) ^ (1 / 2 - s))) ∧
        (∀ h : VF M, IsHarmonic h → ∫ x, ⟪u₀ x - b x, h x⟫_ℝ ∂(vol M) = 0) ∧
        ∀ t ∈ Ico 0 T,
          ENNReal.ofReal (c * ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ))
              ≤ gradSq (u t) ^ (1 / 2 : ℝ) ∧
            gradSq (u t) ^ (1 / 2 : ℝ)
              ≤ ENNReal.ofReal (C * ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨c, hc, hop⟩ := main_viscosity (M := M) .hodge
  obtain ⟨d, hd, hop'⟩ := main_viscosity (M := M) .deformation
  let b' : Sol M := ⟨ν⁻¹ • b, sol_smul ν⁻¹ ⟨hb, hb'⟩⟩
  obtain ⟨K₁, T₁, c₁, C₁, hK₁, hT₁, hc₁, hC₁, h₁⟩ := unit_viscosity hAB1 hAB3 hPV P hc N hN b'
  obtain ⟨K₂, T₂, c₂, C₂, hK₂, hT₂, hc₂, hC₂, h₂⟩ := unit_viscosity hAB1 hAB3 hPV P hd N hN b'
  obtain ⟨Cp₁, Cs₁, h₁⟩ := h₁ (max K₁ K₂) (le_max_left _ _)
  obtain ⟨Cp₂, Cs₂, h₂⟩ := h₂ (max K₁ K₂) (le_max_right _ _)
  refine ⟨max K₁ K₂, min T₁ T₂ / ν, √(min c₁ c₂), max √(min c₁ c₂) √(max C₁ C₂),
    fun q => max (Cp₁ q) (Cp₂ q), fun s => max (Cs₁ s) (Cs₂ s), lt_max_of_lt_left hK₁,
    div_pos (lt_min hT₁ hT₂) hν, Real.sqrt_pos.2 (lt_min hc₁ hc₂), le_max_left _ _, ?_⟩
  intro 𝒱 T p hT hTT hsep
  have hνT : 0 < ν * T := mul_pos hν hT
  have hlt : ν * T < min T₁ T₂ := by
    rw [lt_div_iff₀ hν] at hTT
    linarith
  cases 𝒱 with
  | hodge =>
    obtain ⟨v₀, v, r, hv₀, hv, h0, hsing, hsupp, hlq, hsob, hharm, hrate⟩ :=
      h₁ (ν * T) p hνT (hlt.trans_le (min_le_left _ _)) hsep
    exact main_transfer hc hop hν hc₁ hC₁ (Real.sqrt_le_sqrt (min_le_left _ _))
      ((Real.sqrt_le_sqrt (le_max_left _ _)).trans (le_max_right _ _)) (fun _ => le_max_left _ _)
      (fun _ => le_max_left _ _) hv₀ hv h0 hsing hsupp hlq hsob hharm hrate
  | deformation =>
    obtain ⟨v₀, v, r, hv₀, hv, h0, hsing, hsupp, hlq, hsob, hharm, hrate⟩ :=
      h₂ (ν * T) p hνT (hlt.trans_le (min_le_right _ _)) hsep
    exact main_transfer hd hop' hν hc₂ hC₂ (Real.sqrt_le_sqrt (min_le_right _ _))
      ((Real.sqrt_le_sqrt (le_max_right _ _)).trans (le_max_right _ _))
      (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) hv₀ hv h0 hsing hsupp hlq hsob hharm
      hrate

end ClosedNS
