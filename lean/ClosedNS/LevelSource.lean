-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelSource.Maps

/-!
# The quadratic term between the levels

The quadratic source and a term of order zero as bounded maps between the ranges of the powers
of `J`.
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
  [MeasurableSpace M] [BorelSpace M]

variable [CompactSpace M] [T2Space M]

variable {𝓜 : EnergyModel M} {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V}
    {J : 𝓜.H →L[ℝ] 𝓜.H} {T N D' : ℝ → 𝓜.H →L[ℝ] 𝓜.H} {U : 𝓜.V ≃ₗᵢ[ℝ] 𝓜.H} (hS : IsHeat 𝓜 S D)
    (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v))

/-- Two continuous maps of two variables that agree on dense sets are equal. -/
theorem levelSource_eq_of_dense {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {A B : Type*} {e₁ : A → X} {e₂ : B → X} (h₁ : DenseRange e₁) (h₂ : DenseRange e₂)
    {f g : X × X → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a b, f (e₁ a, e₂ b) = g (e₁ a, e₂ b)) (x y : X) : f (x, y) = g (x, y) :=
  congrFun ((h₁.prodMap h₂).equalizer hf hg (funext fun q => h q.1 q.2)) (x, y)

include hF hU in
/-- The element of `V` that belongs to a smooth field. -/
theorem levelSource_symm_eq {u : Sol M} {x : 𝓜.H} (h : 𝓜.toH u = J x) :
    U.symm x = 𝓜.toV u := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  refine hF.J_injective ?_
  rw [← h, ← hU, 𝓜.j_toV]

include hF hU in
/-- The source in `V` and its projection in `H`. -/
theorem levelSource_source_eq {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V} (hQ : IsSource 𝓜 Q) (u w : Sol M)
    {z : 𝓜.H} (hz : levelSource_Rep 𝓜 (levelSource_src u.1 w.1) z) :
    U (Q (𝓜.toV u) (𝓜.toV w)) = J (-z) := by
  have hd : DenseRange fun φ : Sol M => U (𝓜.toV φ) :=
    U.surjective.denseRange.comp 𝓜.dense_toV U.continuous
  refine hd.eq_of_inner_left ℝ ?_
  intro φ
  rw [U.inner_map_map, hQ u w φ, hF.J_symm, ← hU, 𝓜.j_toV, inner_neg_left, hz φ]
  rfl

/-- The maps for the quadratic term. -/
theorem levelSource_exists_quadratic (hS : IsHeat 𝓜 S D) (hF : IsRootFlow J T N D')
    (hU : ∀ v, 𝓜.j v = J (U v)) {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V} (hQ : IsSource 𝓜 Q) :
    ∃ (B : 𝓜.H →L[ℝ] 𝓜.H →L[ℝ] 𝓜.H) (C : ℝ), 0 < C ∧
      (∀ x y, U (Q (U.symm x) (U.symm (J y))) = J (B x y)) ∧
      (∀ x y, ‖B x y‖ ≤ C * ‖x‖ * (‖J y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ))) ∧
      ∀ m, 2 ≤ m → ∃ B' : 𝓜.H →L[ℝ] 𝓜.H →L[ℝ] 𝓜.H, ∀ x y,
        B ((J ^ (m - 1)) x) ((J ^ (m - 1)) y) = (J ^ m) (B' x y) := by
  obtain ⟨n, p, ℓ, A, Φ, G, χ, ha⟩ := levelSource_exists_atlas (M := M)
  obtain ⟨e₁, h₁, d₁⟩ := levelSource_exists_preimage hS hF hU 1
  obtain ⟨e₂, h₂, d₂⟩ := levelSource_exists_preimage hS hF hU 2
  obtain ⟨C, hC, H⟩ := levelSource_low hS hF hU ha
  obtain ⟨β, hβ⟩ := levelSource_mk_bilinear (levelSource_pow_injective hF 0) fun u w =>
    (H u w (e₁ u) (e₂ w) (h₁ u) (h₂ w)).imp fun _ h => h.1
  have hb : ∀ u w, ‖β u w‖ ≤ C * (‖e₁ u‖ * (‖J (e₂ w)‖ ^ (1 / 2 : ℝ) * ‖e₂ w‖ ^ (1 / 2 : ℝ))) := by
    intro u w
    obtain ⟨z, h1, h2⟩ := H u w (e₁ u) (e₂ w) (h₁ u) (h₂ w)
    rwa [levelSource_pow_injective hF 0 ((hβ u w).unique h1)]
  have hJ : ∀ y, ‖J y‖ ≤ ‖y‖ := fun y => (J.le_of_opNorm_le hF.J_norm y).trans (one_mul _).le
  have hb' : ∀ u w, ‖β u w‖ ≤ C * ‖e₁ u‖ * ‖e₂ w‖ := by
    intro u w
    refine (hb u w).trans ?_
    rw [mul_assoc]
    gcongr
    calc _ ≤ ‖e₂ w‖ ^ (1 / 2 : ℝ) * ‖e₂ w‖ ^ (1 / 2 : ℝ) := by
          gcongr
          exact hJ _
      _ = ‖e₂ w‖ := by
          rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (norm_nonneg _)]
  obtain ⟨B, hB⟩ := levelSource_extend_bilinear d₁ d₂ β hC.le hb'
  have hrep : ∀ u w, levelSource_Rep 𝓜 (levelSource_src u.1 w.1) (B (e₁ u) (e₂ w)) := by
    intro u w
    have h := hβ u w
    rw [pow_zero] at h
    rw [hB]
    exact h
  have hx : ∀ u : Sol M, 𝓜.toH u = J (e₁ u) := fun u => by rw [h₁ u, pow_one]
  have hy : ∀ w : Sol M, 𝓜.toH w = J (J (e₂ w)) := fun w => by rw [h₂ w, pow_two]; rfl
  refine ⟨-B, C, hC, ?_, ?_, fun m hm => ?_⟩
  · refine levelSource_eq_of_dense d₁ d₂ (f := fun q => U (Q (U.symm q.1) (U.symm (J q.2))))
      (g := fun q => J ((-B) q.1 q.2)) (by fun_prop) (by fun_prop) fun u w => ?_
    simp only [levelSource_symm_eq hF hU (hx u), levelSource_symm_eq hF hU (hy w)]
    exact levelSource_source_eq hF hU hQ u w (hrep u w)
  · intro x y
    have hc : IsClosed {q : 𝓜.H × 𝓜.H |
        ‖(-B) q.1 q.2‖ ≤ C * ‖q.1‖ * (‖J q.2‖ ^ (1 / 2 : ℝ) * ‖q.2‖ ^ (1 / 2 : ℝ))} := by
      refine isClosed_le (by fun_prop) ?_
      have c1 : Continuous fun q : 𝓜.H × 𝓜.H => ‖J q.2‖ ^ (1 / 2 : ℝ) :=
        Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by norm_num)
      have c2 : Continuous fun q : 𝓜.H × 𝓜.H => ‖q.2‖ ^ (1 / 2 : ℝ) :=
        Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by norm_num)
      exact (by fun_prop : Continuous fun q : 𝓜.H × 𝓜.H => C * ‖q.1‖).mul (c1.mul c2)
    refine (d₁.prodMap d₂).induction_on (p := fun q : 𝓜.H × 𝓜.H =>
      ‖(-B) q.1 q.2‖ ≤ C * ‖q.1‖ * (‖J q.2‖ ^ (1 / 2 : ℝ) * ‖q.2‖ ^ (1 / 2 : ℝ))) (x, y) hc
      fun q => ?_
    simp only [Prod.map_fst, Prod.map_snd, _root_.neg_apply, norm_neg]
    rw [hB, mul_assoc]
    exact hb q.1 q.2
  · obtain ⟨e₃, h₃, d₃⟩ := levelSource_exists_preimage hS hF hU m
    obtain ⟨e₄, h₄, d₄⟩ := levelSource_exists_preimage hS hF hU (m + 1)
    obtain ⟨C', hC', H'⟩ := levelSource_high hS hF hU ha hm
    have hi := levelSource_pow_injective hF m
    obtain ⟨γ, hγ⟩ := levelSource_mk_bilinear hi fun u w =>
      (H' u w (e₃ u) (e₄ w) (h₃ u) (h₄ w)).imp fun _ h => h.1
    have hg : ∀ u w, ‖γ u w‖ ≤ C' * ‖e₃ u‖ * ‖e₄ w‖ := by
      intro u w
      obtain ⟨z, h1, h2⟩ := H' u w (e₃ u) (e₄ w) (h₃ u) (h₄ w)
      rw [mul_assoc]
      rwa [hi ((hγ u w).unique h1)]
    obtain ⟨B', hB'⟩ := levelSource_extend_bilinear d₃ d₄ γ hC'.le hg
    refine ⟨-B', levelSource_eq_of_dense d₃ d₄
      (f := fun q => (-B) ((J ^ (m - 1)) q.1) ((J ^ (m - 1)) q.2))
      (g := fun q => (J ^ m) ((-B') q.1 q.2)) (by fun_prop) (by fun_prop) fun u w => ?_⟩
    have k₁ : (J ^ (m - 1)) (e₃ u) = e₁ u := by
      refine levelSource_pow_injective hF 1 ?_
      rw [← h₁ u, h₃ u, ← levelSource_pow_add, show 1 + (m - 1) = m by lia]
    have k₂ : (J ^ (m - 1)) (e₄ w) = e₂ w := by
      refine levelSource_pow_injective hF 2 ?_
      rw [← h₂ w, h₄ w, ← levelSource_pow_add, show 2 + (m - 1) = m + 1 by lia]
    simp only [k₁, k₂, _root_.neg_apply, map_neg]
    rw [hB', (hrep u w).unique (hγ u w)]

/-- The maps for the term of order zero. -/
theorem levelSource_exists_linear (hS : IsHeat 𝓜 S D) (hF : IsRootFlow J T N D')
    (hU : ∀ v, 𝓜.j v = J (U v))
    {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hc : SmoothEndo c)
    {Z : 𝓜.V →L[ℝ] 𝓜.V} (hZ : IsZeroOrder 𝓜 c Z) {Z₀ : 𝓜.V →L[ℝ] 𝓜.H}
    (hZ₀ : ∀ v w, ⟪Z v, w⟫_ℝ = ⟪Z₀ v, 𝓜.j w⟫_ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ Z' : 𝓜.H →L[ℝ] 𝓜.H, ∀ x, Z₀ (U.symm ((J ^ (m - 1)) x)) = (J ^ m) (Z' x) := by
  obtain ⟨n, p, ℓ, A, Φ, G, χ, ha⟩ := levelSource_exists_atlas (M := M)
  obtain ⟨e, h, d⟩ := levelSource_exists_preimage hS hF hU m
  obtain ⟨C, hC, H⟩ := levelSource_zero hS hF hU ha hc m
  have hi := levelSource_pow_injective hF m
  obtain ⟨ζ, hζ⟩ := levelSource_mk_linear hi hc fun u =>
    (H u (e u) (h u)).imp fun _ h => h.1
  have hb : ∀ u, ‖ζ u‖ ≤ C * ‖e u‖ := by
    intro u
    obtain ⟨z, h1, h2⟩ := H u (e u) (h u)
    rwa [hi ((hζ u).unique h1)]
  obtain ⟨Z', hZ'⟩ := levelSource_extend_linear d ζ hb
  refine ⟨Z', fun x => congrFun (d.equalizer (g := fun x => Z₀ (U.symm ((J ^ (m - 1)) x)))
    (h := fun x => (J ^ m) (Z' x)) (by fun_prop) (by fun_prop) (funext fun u => ?_)) x⟩
  have h1 : 𝓜.toH u = J ((J ^ (m - 1)) (e u)) := by
    have h2 := levelSource_pow_add J 1 (m - 1) (e u)
    rw [show 1 + (m - 1) = m by lia, pow_one] at h2
    rw [h u, h2]
  simp only [Function.comp_apply, levelSource_symm_eq hF hU h1, hZ']
  refine levelSource_Rep.unique (fun φ => ?_) (hζ u)
  rw [← 𝓜.j_toV φ, ← hZ₀, hZ u φ]
  rfl

include hS hF hU

theorem exists_level_maps {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V} (hQ : IsSource 𝓜 Q)
    {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hc : SmoothEndo c)
    {Z : 𝓜.V →L[ℝ] 𝓜.V} (hZ : IsZeroOrder 𝓜 c Z) {Z₀ : 𝓜.V →L[ℝ] 𝓜.H}
    (hZ₀ : ∀ v w, ⟪Z v, w⟫_ℝ = ⟪Z₀ v, 𝓜.j w⟫_ℝ) :
    ∃ (B : 𝓜.H →L[ℝ] 𝓜.H →L[ℝ] 𝓜.H) (B' : ℕ → 𝓜.H →L[ℝ] 𝓜.H →L[ℝ] 𝓜.H)
      (Z' : ℕ → 𝓜.H →L[ℝ] 𝓜.H) (C : ℝ), 0 < C ∧
      (∀ x y, U (Q (U.symm x) (U.symm (J y))) = J (B x y)) ∧
      (∀ x y, ‖B x y‖ ≤ C * ‖x‖ * (‖J y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ))) ∧
      (∀ m, 2 ≤ m → ∀ x y, B ((J ^ (m - 1)) x) ((J ^ (m - 1)) y) = (J ^ m) (B' m x y)) ∧
      ∀ m, 1 ≤ m → ∀ x, Z₀ (U.symm ((J ^ (m - 1)) x)) = (J ^ m) (Z' m x) := by
  obtain ⟨B, C, hC, h1, h2, h3⟩ := levelSource_exists_quadratic hS hF hU hQ
  have h4 : ∀ m : ℕ, ∃ B' : 𝓜.H →L[ℝ] 𝓜.H →L[ℝ] 𝓜.H, 2 ≤ m → ∀ x y,
      B ((J ^ (m - 1)) x) ((J ^ (m - 1)) y) = (J ^ m) (B' x y) := by
    intro m
    by_cases hm : 2 ≤ m
    · obtain ⟨B', hB'⟩ := h3 m hm
      exact ⟨B', fun _ => hB'⟩
    · exact ⟨0, fun h => absurd h hm⟩
  have h5 : ∀ m : ℕ, ∃ Z' : 𝓜.H →L[ℝ] 𝓜.H, 1 ≤ m → ∀ x,
      Z₀ (U.symm ((J ^ (m - 1)) x)) = (J ^ m) (Z' x) := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨Z', hZ'⟩ := levelSource_exists_linear hS hF hU hc hZ hZ₀ hm
      exact ⟨Z', fun _ => hZ'⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose B' hB' using h4
  choose Z' hZ' using h5
  exact ⟨B, B', Z', C, hC, h1, h2, hB', hZ'⟩

end ClosedNS
