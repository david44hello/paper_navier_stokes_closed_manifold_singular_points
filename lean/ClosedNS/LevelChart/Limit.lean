-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelChart.Step

/-!
# Limits of smooth solenoidal fields

An element that lies in the range of every power of `J` is the limit of a sequence of smooth
solenoidal fields whose derivatives of all orders converge uniformly in every chart. The limit is a
smooth solenoidal field.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

namespace Flat

/-- A pointwise limit of smooth functions is smooth if the differences of consecutive functions
have derivatives of every order that decay geometrically. -/
theorem levelChart_limit_smooth {f : ℕ → E → E} {g : E → E} (hs : ∀ n, ContDiff ℝ ∞ (f n))
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y,
      ‖iteratedFDeriv ℝ k (fun z => f (n + 1) z - f n z) y‖ ≤ C * (1 / 2) ^ n)
    (hl : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y))) : ContDiff ℝ ∞ g := by
  choose C hC using hb
  have hsum : ∀ k, Summable fun n : ℕ => C k * (1 / 2 : ℝ) ^ n := fun k =>
    summable_geometric_two.mul_left _
  have h1 : ContDiff ℝ ∞ fun y => ∑' n, (f (n + 1) y - f n y) := by
    refine contDiff_tsum_of_eventually (v := fun k n => C k * (1 / 2 : ℝ) ^ n)
      (fun n => (hs (n + 1)).sub (hs n)) (fun k _ => hsum k) fun k _ => ?_
    rw [Nat.cofinite_eq_atTop]
    exact hC k
  have h2 : g = fun y => f 0 y + ∑' n, (f (n + 1) y - f n y) := by
    funext y
    have h3 : Summable fun n => f (n + 1) y - f n y := by
      refine Summable.of_norm_bounded_eventually_nat (hsum 0) ?_
      filter_upwards [hC 0] with n hn
      have h4 := hn y
      rwa [norm_iteratedFDeriv_zero] at h4
    have h5 := h3.hasSum.tendsto_sum_nat
    simp only [Finset.sum_range_sub fun n => f n y] at h5
    have h6 := tendsto_nhds_unique h5 ((hl y).sub_const (f 0 y))
    rw [h6]
    abel
  rw [h2]
  exact (hs 0).add h1

end Flat

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {𝓜 : EnergyModel M} {J : 𝓜.H →L[ℝ] 𝓜.H} {T N D' : ℝ → 𝓜.H →L[ℝ] 𝓜.H}
  {U : 𝓜.V ≃ₗᵢ[ℝ] 𝓜.H}

/-- Smooth solenoidal fields that converge to `x`, with small differences in all levels. -/
theorem levelChart_seq (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) {x : 𝓜.H}
    (hx : ∀ m : ℕ, ∃ y, x = (J ^ m) y) : ∃ u : ℕ → Sol M,
      (∀ m n, m ≤ n → ∃ w, 𝓜.toH (u (n + 1) - u n) = (J ^ m) w ∧ ‖w‖ ≤ 2 * (1 / 2) ^ n) ∧
      Tendsto (fun n => 𝓜.toH (u n)) atTop (𝓝 x) := by
  choose y hy using hx
  have h1 : ∀ n : ℕ, ∃ (u : Sol M) (z : 𝓜.H), 𝓜.toH u = (J ^ n) z ∧
      ‖z - y n‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    obtain ⟨z, ⟨u, hu⟩, hz⟩ := (levelChart_dense hF hU n).exists_dist_lt (y n)
      (show (0 : ℝ) < (1 / 2) ^ n by positivity)
    exact ⟨u, z, hu, by rw [← dist_eq_norm, dist_comm]; exact hz.le⟩
  choose u z hz hzy using h1
  have h2 : ∀ n, 𝓜.toH (u n) - x = (J ^ n) (z n - y n) := fun n => by
    rw [map_sub, ← hy n, hz n]
  refine ⟨u, fun m n hmn => ⟨(J ^ (n + 1 - m)) (z (n + 1) - y (n + 1)) - (J ^ (n - m)) (z n - y n),
    ?_, ?_⟩, ?_⟩
  · rw [map_sub (J ^ m), ← levelChart_pow_add, ← levelChart_pow_add,
      show m + (n + 1 - m) = n + 1 by omega, show m + (n - m) = n by omega, ← h2, ← h2, map_sub]
    abel
  · have h3 := (levelChart_pow_norm hF (n + 1 - m) (z (n + 1) - y (n + 1))).trans (hzy (n + 1))
    have h4 := (levelChart_pow_norm hF (n - m) (z n - y n)).trans (hzy n)
    refine (norm_sub_le _ _).trans ((add_le_add h3 h4).trans ?_)
    rw [pow_succ]
    have h5 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    rw [h2]
    exact (levelChart_pow_norm hF n _).trans (hzy n)

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- Uniform bounds of the derivatives of a cut off field. -/
theorem levelChart_sup_chart (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v))
    (h : IsScaledChart p ℓ ρ A Φ G) (hsmall : A * ℓ * ρ ≤ 1 / 100) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Sol M) (w : 𝓜.H), 𝓜.toH v = (J ^ (k + 2)) w → ∀ y,
      ‖iteratedFDeriv ℝ k (levelChart_cut ℓ ρ Φ G χ v.1) y‖ ≤ C * ‖w‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := Flat.sobE_sup (F := E) k
  obtain ⟨C₂, hC₂, h2⟩ := Flat.levelChart_dom_exists
    (levelChart_all hF hU h hsmall (k + 2) χ hχ hs)
  refine ⟨C₁ * C₂, by positivity, fun v w hvw y => ?_⟩
  obtain ⟨hm, hmK⟩ := levelChart_cut_mem h hχ hs v.2.1
  have h3 := (h1 _ hm ((levelChart_K_compact h hs).of_isClosed_subset (isClosed_tsupport _) hmK)
    y).trans (mul_le_mul' le_rfl (h2 (v, w) hvw))
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC₂.le, ← ENNReal.ofReal_mul hC₁.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  rw [mul_assoc]
  exact h3

/-- The value of `hat` depends linearly on the value of the field. -/
theorem levelChart_hat_value (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (y : E) :
    ∃ L : TangentSpace (𝓡 3) (Φ y) →L[ℝ] E, ∀ u : VF M, hat ℓ Φ G u y = L (u (Φ y)) :=
  ⟨(ℓ ^ (3 / 2 : ℝ) * dens G y) • ((mfderiv (𝓡 3) (𝓡 3) Φ y).inverse :
    TangentSpace (𝓡 3) (Φ y) →L[ℝ] E), fun _ => rfl⟩

theorem levelChart_hat_injective (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ)
    {u v : VF M} (huv : hat ℓ Φ G u y = hat ℓ Φ G v y) : u (Φ y) = v (Φ y) := by
  have hc : ℓ ^ (3 / 2 : ℝ) * dens G y ≠ 0 := by
    have h1 := ((chart_dens h).2 y hy).1
    have h2 : 0 < dens G y := by linarith
    have h3 := Real.rpow_pos_of_pos h.scale_pos (3 / 2)
    positivity
  have h1 : chartPull Φ u y = chartPull Φ v y := smul_right_injective E hc huv
  exact (h.invertible y hy).inverse.injective h1

theorem levelChart_le_hat (h : IsScaledChart p ℓ ρ A Φ G) (u : VF M) {y : E}
    (hy : y ∈ ball 0 ρ) : ‖u (Φ y)‖ ≤ √(5 * ℓ⁻¹) * ‖hat ℓ Φ G u y‖ := by
  have hℓ := h.scale_pos
  have hd := (chart_dens h).2 y hy
  have h4 := chart_norm_sq h u hy
  set w := hat ℓ Φ G u y with hw
  have h1 : ⟪G y w, w⟫_ℝ ≤ 5 / 4 * ‖w‖ ^ 2 := by
    have h2 : ⟪G y w, w⟫_ℝ = ‖w‖ ^ 2 + ⟪(G y - 1) w, w⟫_ℝ := by
      rw [show (G y - 1) w = G y w - w from rfl, inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have h3 : |⟪(G y - 1) w, w⟫_ℝ| ≤ 1 / 4 * ‖w‖ * ‖w‖ :=
      (abs_real_inner_le_norm _ _).trans (by
        gcongr
        exact ((G y - 1).le_opNorm w).trans (by gcongr; exact h.small y hy))
    rw [h2]
    nlinarith [(abs_le.1 h3).2]
  have h5 : (dens G y)⁻¹ ^ 2 ≤ 4 := by
    have h6 : (dens G y)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h7 : 0 ≤ (dens G y)⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith
  have h8 : ‖u (Φ y)‖ ^ 2 ≤ 5 * ℓ⁻¹ * ‖w‖ ^ 2 := by
    rw [h4]
    have h9 : 0 < ℓ⁻¹ := inv_pos.2 hℓ
    calc ℓ⁻¹ * (dens G y)⁻¹ ^ 2 * ⟪G y w, w⟫_ℝ
        ≤ ℓ⁻¹ * (dens G y)⁻¹ ^ 2 * (5 / 4 * ‖w‖ ^ 2) := by gcongr
      _ ≤ ℓ⁻¹ * 4 * (5 / 4 * ‖w‖ ^ 2) := by gcongr
      _ = _ := by ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact h8

/-- A cutoff function that is one on the image of the unit ball. -/
theorem levelChart_unit_cutoff (h : IsScaledChart p ℓ 8 A Φ G) : ∃ χ : M → ℝ,
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ ∧ tsupport χ ⊆ Φ '' ball 0 8 ∧ ∀ y ∈ ball (0 : E) 1,
      χ (Φ y) = 1 := by
  have hsub : closedBall (0 : E) 1 ⊆ ball 0 8 := closedBall_subset_ball (by norm_num)
  obtain ⟨χ, hχ, hs, h1, -⟩ := levelChart_cutoff
    (((isCompact_closedBall (0 : E) 1).image_of_continuousOn
      ((levelChart_continuousOn h).mono hsub)).isClosed)
    (h.isOpen_image _ subset_rfl isOpen_ball) (image_mono hsub)
  exact ⟨χ, hχ, hs, fun y hy => (h1 _ ⟨y, ball_subset_closedBall hy, rfl⟩).self_of_nhds⟩

theorem levelChart_cut_unit {χ : M → ℝ} (h1 : ∀ y ∈ ball (0 : E) 1, χ (Φ y) = 1) (u : VF M)
    {y : E} (hy : y ∈ ball (0 : E) 1) : levelChart_cut ℓ 8 Φ G χ u y = hat ℓ Φ G u y := by
  have hy8 : y ∈ ball (0 : E) 8 := ball_subset_ball (by norm_num) hy
  rw [levelChart_cut_apply hy8, levelChart_rest, indicator_of_mem hy8, h1 y hy, one_smul]

/-- The maximum of a field in the second level. -/
theorem levelChart_sup (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Sol M) (w : 𝓜.H), 𝓜.toH v = (J ^ 2) w → ∀ q : M,
      ‖v.1 q‖ ≤ C * ‖w‖ := by
  obtain ⟨n, p, ℓ, A, Φ, G, hsmall, hch, hcov⟩ :=
    exists_atlas (M := M) (θ := 1 / 100) (by norm_num)
  have h1 : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ (v : Sol M) (w : 𝓜.H), 𝓜.toH v = (J ^ 2) w →
      ∀ y ∈ ball (0 : E) 1, ‖v.1 (Φ i y)‖ ≤ C * ‖w‖ := by
    intro i
    obtain ⟨χ, hχ, hs, hχ1⟩ := levelChart_unit_cutoff (hch i)
    obtain ⟨C, hC, hb⟩ := levelChart_sup_chart hF hU (hch i) hsmall hχ hs 0
    have hℓ := (hch i).scale_pos
    refine ⟨√(5 * ℓ⁻¹) * C, by positivity, fun v w hvw y hy => ?_⟩
    have h2 := hb v w hvw y
    rw [norm_iteratedFDeriv_zero, levelChart_cut_unit hχ1 v.1 hy] at h2
    refine (levelChart_le_hat (hch i) v.1 (ball_subset_ball (by norm_num) hy)).trans ?_
    rw [mul_assoc]
    gcongr
  choose C hC hb using h1
  refine ⟨∑ i, C i + 1, by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hC i).le
    linarith, fun v w hvw q => ?_⟩
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ q : q ∈ ⋃ i, Φ i '' ball 0 1)
  refine (hb i v w hvw y hy).trans ?_
  gcongr
  have := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ i)
  linarith

/-- The uniform limit of the sequence, as a vector field. -/
theorem levelChart_limit_exists (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v))
    {u : ℕ → Sol M} (hu : ∀ m n, m ≤ n → ∃ w, 𝓜.toH (u (n + 1) - u n) = (J ^ m) w ∧
      ‖w‖ ≤ 2 * (1 / 2) ^ n) :
    ∃ (v : VF M) (C : ℝ), (∀ q, Tendsto (fun n => (u n).1 q) atTop (𝓝 (v q))) ∧
      ∀ n q, ‖(u (n + 2)).1 q - v q‖ ≤ C * (1 / 2) ^ n := by
  obtain ⟨C, hC, hb⟩ := levelChart_sup hF hU
  have h1 : ∀ (q : M) (n : ℕ), dist ((u (n + 2)).1 q) ((u (n + 1 + 2)).1 q)
      ≤ C * (1 / 2) ^ n := by
    intro q n
    obtain ⟨w, hw, hwn⟩ := hu 2 (n + 2) (by omega)
    have h2 := hb _ w hw q
    rw [dist_comm, dist_eq_norm]
    refine h2.trans ?_
    gcongr
    refine hwn.trans ?_
    rw [pow_add]
    have h3 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith
  have h2 : ∀ q, ∃ a : TangentSpace (𝓡 3) q,
      Tendsto (fun n => (u (n + 2)).1 q) atTop (𝓝 a) := fun q => by
    have : CompleteSpace (TangentSpace (𝓡 3) q) := FiniteDimensional.completeSpace ℝ _
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) C (by norm_num) (h1 q))
  choose v hv using h2
  refine ⟨v, C / (1 - 1 / 2), fun q => (tendsto_add_atTop_iff_nat 2).1 (hv q), fun n q => ?_⟩
  have h3 := dist_le_of_le_geometric_of_tendsto (1 / 2) C (by norm_num) (h1 q) (hv q) n
  rw [dist_eq_norm] at h3
  exact h3.trans (le_of_eq (by ring))

/-- The limit field is smooth. -/
theorem levelChart_limit_isSmooth (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v))
    {u : ℕ → Sol M} (hu : ∀ m n, m ≤ n → ∃ w, 𝓜.toH (u (n + 1) - u n) = (J ^ m) w ∧
      ‖w‖ ≤ 2 * (1 / 2) ^ n) {v : VF M}
    (hv : ∀ q, Tendsto (fun n => (u n).1 q) atTop (𝓝 (v q))) : IsSmooth v := by
  obtain ⟨n, p, ℓ, A, Φ, G, hsmall, hch, hcov⟩ :=
    exists_atlas (M := M) (θ := 1 / 100) (by norm_num)
  intro q
  obtain ⟨i, y₀, hy₀, rfl⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ q : q ∈ ⋃ i, Φ i '' ball 0 1)
  have h := hch i
  obtain ⟨χ, hχ, hs, hχ1⟩ := levelChart_unit_cutoff h
  have hK := levelChart_K_compact h hs
  have hmem := fun n => levelChart_cut_mem h hχ hs (u n).2.1
  have hlim : ∀ y, Tendsto (fun n => levelChart_cut ℓ 8 (Φ i) (G i) χ (u n).1 y) atTop
      (𝓝 (levelChart_cut ℓ 8 (Φ i) (G i) χ v y)) := by
    intro y
    by_cases hy : y ∈ ball (0 : E) 8
    · simp only [levelChart_cut_apply hy]
      refine Tendsto.const_smul ?_ _
      obtain ⟨L, hL⟩ := levelChart_hat_value ℓ (Φ i) (G i) y
      simp only [hL]
      exact (L.continuous.tendsto _).comp (hv (Φ i y))
    · simp only [levelChart_cut, indicator_of_notMem hy]
      exact tendsto_const_nhds
  have hsmooth : ContDiff ℝ ∞ (levelChart_cut ℓ 8 (Φ i) (G i) χ v) := by
    refine Flat.levelChart_limit_smooth (fun n => (hmem n).1) (fun k => ?_) hlim
    obtain ⟨C, hC, hb⟩ := levelChart_sup_chart hF hU h hsmall hχ hs k
    refine ⟨C * 2, ?_⟩
    filter_upwards [eventually_ge_atTop (k + 2)] with n hn y
    obtain ⟨w, hw, hwn⟩ := hu (k + 2) n hn
    have h1 := hb _ w hw y
    have h2 : levelChart_cut ℓ 8 (Φ i) (G i) χ (u (n + 1) - u n : Sol M).1
        = fun z => levelChart_cut ℓ 8 (Φ i) (G i) χ (u (n + 1)).1 z
          - levelChart_cut ℓ 8 (Φ i) (G i) χ (u n).1 z := levelChart_cut_sub _ _
    rw [h2] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    gcongr
  have hsupp : tsupport (levelChart_cut ℓ 8 (Φ i) (G i) χ v) ⊆ levelChart_K 8 (Φ i) χ := by
    refine closure_minimal (fun y hy => ?_) hK.isClosed
    by_contra hyK
    refine hy (tendsto_nhds_unique (hlim y) ?_)
    have h1 : ∀ n, levelChart_cut ℓ 8 (Φ i) (G i) χ (u n).1 y = 0 := fun n =>
      image_eq_zero_of_notMem_tsupport fun h2 => hyK ((hmem n).2 h2)
    simp only [h1]
    exact tendsto_const_nhds
  obtain ⟨hP, -, hPh, -⟩ := chart_push h hsmooth
    (hK.of_isClosed_subset (isClosed_tsupport _) hsupp) (hsupp.trans levelChart_K_subset)
  refine smooth_at_congr (hP (Φ i y₀)) ?_
  filter_upwards [(h.isOpen_image _ (ball_subset_ball (by norm_num)) isOpen_ball).mem_nhds
    ⟨y₀, hy₀, rfl⟩] with x hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy8 : y ∈ ball (0 : E) 8 := ball_subset_ball (by norm_num) hy
  refine levelChart_hat_injective h hy8 ?_
  rw [hPh y hy8, levelChart_cut_unit hχ1 v hy]

theorem levelChart_inner_continuous {a b : VF M} (ha : IsSmooth a) (hb : IsSmooth b) :
    Continuous fun x => ⟪a x, b x⟫_ℝ :=
  (ContMDiff.inner_bundle (E := fun x : M => TangentSpace (𝓡 3) x) ha hb).continuous

/-- The inner product with a field that is uniformly small. -/
theorem levelChart_l2In_small {a b : VF M} {C ε : ℝ} (hC : ∀ x, ‖a x‖ ≤ C) (hε : ∀ x, ‖b x‖ ≤ ε)
    (hC0 : 0 ≤ C) : |l2In a b| ≤ C * ε * (vol M).real univ := by
  have := vol_finite (M := M)
  rw [l2In, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul (hC x) (hε x) (norm_nonneg _) hC0

theorem levelChart_bounded {a : VF M} (ha : IsSmooth a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖a x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (levelChart_normSq_continuous ha).continuousOn
  refine ⟨√(|C|), Real.sqrt_nonneg _, fun x => Real.le_sqrt_of_sq_le ?_⟩
  have h1 := hC x (mem_univ x)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
  exact h1.trans (le_abs_self C)

/-- The limit of solenoidal fields is solenoidal. -/
theorem levelChart_limit_divg {u : ℕ → Sol M} {v : VF M} (hv : IsSmooth v) {C : ℝ}
    (hb : ∀ n q, ‖(u (n + 2)).1 q - v q‖ ≤ C * (1 / 2) ^ n) (x : M) : divg v x = 0 := by
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (divg v) := divg_smooth hv
  have hg := grad_smooth hf
  obtain ⟨B, hB, hgB⟩ := levelChart_bounded hg
  have h1 : ∀ n, l2In (grad (divg v)) (u (n + 2)).1 = 0 := by
    intro n
    rw [l2In, integral_grad hf (u (n + 2)).2.1]
    simp [(u (n + 2)).2.2]
  have h2 : ∀ n : ℕ, |l2In (grad (divg v)) v|
      ≤ B * (C * (1 / 2) ^ n) * (vol M).real univ := by
    intro n
    have h3 := levelChart_l2In_small (b := (u (n + 2)).1 - v) hgB (hb n) hB
    have h4 : l2In (grad (divg v)) ((u (n + 2)).1 - v)
        = l2In (grad (divg v)) (u (n + 2)).1 - l2In (grad (divg v)) v := by
      rw [l2In, l2In, l2In, ← integral_sub
        (volume_integrable (levelChart_inner_continuous hg (u (n + 2)).2.1))
        (volume_integrable (levelChart_inner_continuous hg hv))]
      simp_rw [Pi.sub_apply, inner_sub_right]
    rwa [h4, h1, zero_sub, abs_neg] at h3
  have h5 : Tendsto (fun n : ℕ => B * (C * (1 / 2 : ℝ) ^ n) * (vol M).real univ) atTop (𝓝 0) := by
    have h6 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa using ((h6.const_mul C).const_mul B).mul_const ((vol M).real univ)
  have h7 : l2In (grad (divg v)) v = 0 :=
    abs_nonpos_iff.1 (ge_of_tendsto h5 (Eventually.of_forall h2))
  rw [l2In, integral_grad hf hv, neg_eq_zero] at h7
  have hc : Continuous fun x => divg v x * divg v x := hf.continuous.mul hf.continuous
  have := vol_open_pos (M := M)
  have h8 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)
    (volume_integrable hc)).1 h7
  exact mul_self_eq_zero.1 (congrFun ((hc.ae_eq_iff_eq (vol M) continuous_zero).1 h8) x)

/-- The limit field represents the limit in `H`. -/
theorem levelChart_limit_toH {u : ℕ → Sol M} {x : 𝓜.H}
    (hx : Tendsto (fun n => 𝓜.toH (u n)) atTop (𝓝 x)) {v : Sol M} {C : ℝ}
    (hb : ∀ n q, ‖(u (n + 2)).1 q - v.1 q‖ ≤ C * (1 / 2) ^ n) : 𝓜.toH v = x := by
  have hC : 0 ≤ C ∨ IsEmpty M := by
    rcases isEmpty_or_nonempty M with h | ⟨⟨q⟩⟩
    · exact Or.inr h
    · have h1 := (norm_nonneg _).trans (hb 0 q)
      rw [pow_zero, mul_one] at h1
      exact Or.inl h1
  have h1 : ∀ n, ‖𝓜.toH (u (n + 2)) - 𝓜.toH v‖ ^ 2
      ≤ (C * (1 / 2) ^ n) * (C * (1 / 2) ^ n) * (vol M).real univ := by
    intro n
    rw [← map_sub, levelChart_norm_zero]
    rcases hC with h0 | h0
    · exact (le_abs_self _).trans (levelChart_l2In_small (hb n) (hb n) (by positivity))
    · rw [l2In, Subsingleton.elim (vol M) 0]
      simp
  have h2 : Tendsto (fun n : ℕ => (C * (1 / 2 : ℝ) ^ n) * (C * (1 / 2) ^ n) * (vol M).real univ)
      atTop (𝓝 0) := by
    have h6 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa using ((h6.const_mul C).mul (h6.const_mul C)).mul_const ((vol M).real univ)
  have h3 : Tendsto (fun n => ‖𝓜.toH (u (n + 2)) - 𝓜.toH v‖ ^ 2) atTop (𝓝 (‖x - 𝓜.toH v‖ ^ 2)) :=
    (((tendsto_add_atTop_iff_nat 2).2 hx).sub_const _).norm.pow 2
  have h4 : ‖x - 𝓜.toH v‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto' h3 h2 h1
  have h5 : ‖x - 𝓜.toH v‖ = 0 := by
    have := sq_nonneg ‖x - 𝓜.toH v‖
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 this)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h5)).symm

theorem levelChart_limit (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v)) {x : 𝓜.H}
    (hx : ∀ m : ℕ, ∃ y, x = (J ^ m) y) : ∃ u : Sol M, 𝓜.toH u = x := by
  obtain ⟨u, hu, hlim⟩ := levelChart_seq hF hU hx
  obtain ⟨v, C, hv, hb⟩ := levelChart_limit_exists hF hU hu
  have hs := levelChart_limit_isSmooth hF hU hu hv
  exact ⟨⟨v, hs, levelChart_limit_divg hs hb⟩, levelChart_limit_toH hlim hb⟩

end ClosedNS
