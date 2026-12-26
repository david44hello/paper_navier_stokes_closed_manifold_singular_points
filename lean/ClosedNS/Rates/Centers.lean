-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Rates.Parts

/-!
# Unbounded velocity at the centers and better rates at other points

The integral of the sixth power of the field over a small ball about a center grows like
`(1-t)^(-3/2)`, which is impossible for a bounded field. Near a point that is not a center only
the remainder can grow.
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

theorem rates_ofReal_six {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) :
    304 * (32 * ENNReal.ofReal t + 32 * ENNReal.ofReal y)
      = ENNReal.ofReal (304 * (32 * t + 32 * y)) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  simp only [ENNReal.ofReal_ofNat]

/-- Near the final time a negative power of `1 - s` is large and `√(1 - s)` is small. -/
theorem rates_late {s₀ b ε K : ℝ} (hs₀ : s₀ < 1) (hε : 0 < ε) :
    ∃ s ∈ Ioo s₀ 1, 0 ≤ s ∧ b * √(1 - s) < ε ∧ K < (1 - s) ^ (-(3 / 2) : ℝ) := by
  have h1 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.2 hs
  have h3 := (tendsto_rpow_neg_nhdsGT_zero (y := -(3 / 2)) (by norm_num)).comp h1
  have h4 : Tendsto (fun s : ℝ => b * √(1 - s)) (𝓝[<] 1) (𝓝 0) := by
    have h5 : Tendsto (fun s : ℝ => b * √(1 - s)) (𝓝 1) (𝓝 (b * √(1 - 1))) :=
      (by fun_prop : Continuous fun s : ℝ => b * √(1 - s)).tendsto 1
    rw [sub_self, Real.sqrt_zero, mul_zero] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨h6, h7⟩, h9⟩ := (((h4.eventually_lt_const hε).and
    (h3.eventually_gt_atTop K)).and
      (Ioo_mem_nhdsLT (max_lt hs₀ one_pos : max s₀ 0 < 1))).exists
  exact ⟨s, ⟨(le_max_left _ _).trans_lt h9.1, h9.2⟩, (le_max_right _ _).trans h9.1.le, h6, h7⟩

variable [T2Space M] [CompactSpace M]

/-- The velocity is unbounded near every center. -/
theorem rates_unbounded (hAB1 : Flat.AlpogeBuckmaster_4_1_and_4_2) (P : Flat.Profile) {C' : ℝ}
    (hC' : 0 < C') (hctl : rates_Control 𝓜 C') :
    ∃ η₀ R₁ : ℝ, 0 < η₀ ∧ ∀ Cc A R : ℝ, R₁ ≤ R →
      ∀ (N : ℕ) (a : ℝ → E → E) (p : Fin N → M) (ℓ ρ : ℝ) (Φ : Fin N → E → M)
        (G : Fin N → E → E →L[ℝ] E), Flat.IsCutoff P Cc R a →
        (∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) → R ≤ ρ →
        (Pairwise fun i j => Disjoint (Φ i '' ball 0 R) (Φ j '' ball 0 R)) →
        ∀ (z : ℝ → 𝓜.V) (w : ℝ → VF M), (∀ s ∈ Ico (0 : ℝ) 1, w s ∈ Sol M) →
        (∀ s ∈ Ico (0 : ℝ) 1, ‖z s‖ ≤ η₀ * (1 - s) ^ (-(1 / 4) : ℝ)) →
        (∀ s ∈ Ico (0 : ℝ) 1, 𝓜.ofField (w s) = 𝓜.ofField (rates_total ℓ ρ Φ G (a s)) + z s) →
        ∀ j, ∀ O ∈ 𝓝 (p j), ∀ B s₀ : ℝ, s₀ < 1 →
          ∃ s ∈ Ioo s₀ 1, 0 ≤ s ∧ ∃ x ∈ O, B < ‖w s x‖ := by
  obtain ⟨b, c, hb, hc, hsix⟩ := rates_flat_six hAB1 P
  refine ⟨min 1 (c / (20000 * C')), 2 * b, by positivity, ?_⟩
  intro Cc A R hR₁ N a p ℓ ρ Φ G ha h hRρ hd z w hw hz hwz j O hO B s₀ hs₀
  set η := min 1 (c / (20000 * C'))
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (20000 * C') ≤ c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  by_contra hcon
  push Not at hcon
  have hfin : IsFiniteMeasure (vol M) := vol_finite
  set V : ℝ := (vol M univ).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVe : vol M univ = ENNReal.ofReal V := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hcont : ContinuousAt (Φ j) 0 :=
    (h j).smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (h j).radius_pos))
  have hpre : Φ j ⁻¹' O ∈ 𝓝 (0 : E) := hcont.preimage_mem_nhds (by rwa [(h j).center])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  obtain ⟨s, hs, hs0, hsε, hsK⟩ := rates_late (b := b) (K := 20000 * (|B| ^ 6 * V) / c) hs₀ hε
  have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs0, hs.2⟩
  have h1s : 0 < 1 - s := by linarith [hs.2]
  set Y := (1 - s) ^ (-(3 / 2) : ℝ) with hY
  have hY0 : 0 < Y := Real.rpow_pos_of_pos h1s _
  have hY2 : ((1 - s) ^ (-(1 / 4) : ℝ)) ^ 6 = Y := by
    rw [rates_rpow_pow h1s]
    norm_num [hY]
  have htest := ha.test s hs.2
  have hv := rates_total_mem h hRρ htest
  have hwB := hcon s hs hs0
  set v := rates_total ℓ ρ Φ G (a s) with hvd
  obtain ⟨r, hr, hrz⟩ := rates_rest 𝓜 (hw s hsI) hv (z := -z s) (by rw [hwz s hsI]; abel)
  have h1 : ∫⁻ x, ‖r.1 x‖ₑ ^ 6 ∂(vol M) ≤ ENNReal.ofReal (C' * η * Y) := by
    refine (hctl r).2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hrz, norm_neg, mul_assoc]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hz s hsI) 6
    rw [mul_pow, hY2] at h2
    have h3 : η ^ 6 ≤ η := pow_le_of_le_one hη0.le hη1 (by norm_num)
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) hC'.le
    gcongr
  have ht : b * √(1 - s) ≤ R := by
    have h2 : √(1 - s) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    nlinarith
  have hsub : Φ j '' ball 0 (b * √(1 - s)) ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    exact hball (ball_subset_ball hsε.le hy)
  have hm : Measurable fun x => ‖r.1 x‖ₑ ^ 6 :=
    (rates_enorm_continuous r.2.1).measurable.pow_const 6
  have himg : MeasurableSet (Φ j '' ball 0 (b * √(1 - s))) :=
    ((h j).isOpen_image _ (ball_subset_ball (ht.trans hRρ)) isOpen_ball).measurableSet
  have h2 : ∫⁻ x in Φ j '' ball 0 (b * √(1 - s)), ‖v x‖ₑ ^ 6 ∂(vol M)
      ≤ 32 * ENNReal.ofReal (|B| ^ 6 * V) + 32 * ENNReal.ofReal (C' * η * Y) := by
    calc _ ≤ ∫⁻ x in Φ j '' ball 0 (b * √(1 - s)),
          (32 * ENNReal.ofReal (|B| ^ 6) + 32 * ‖r.1 x‖ₑ ^ 6) ∂(vol M) := by
          refine setLIntegral_mono' himg fun x hx => ?_
          have h3 := rates_enorm_add_six (w s x) (r.1 x)
          have h4 : v x = w s x + r.1 x := congrFun hr x
          rw [h4]
          refine h3.trans ?_
          gcongr
          rw [rates_enorm_sq]
          refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 6)
          exact (hwB x (hsub hx)).trans (le_abs_self B)
      _ ≤ ∫⁻ x, (32 * ENNReal.ofReal (|B| ^ 6) + 32 * ‖r.1 x‖ₑ ^ 6) ∂(vol M) :=
          setLIntegral_le_lintegral _ _
      _ ≤ _ := by
          rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ hm, hVe,
            ENNReal.ofReal_mul (by positivity), mul_assoc]
          gcongr
  have h3 := (hsix Cc R a hR₁ ha s hsI).trans ((rates_total_six h hRρ hd htest j ht).trans
    (mul_le_mul_right h2 304))
  rw [rates_ofReal_six (by positivity) (by positivity)] at h3
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have h6 : 20000 * (|B| ^ 6 * V) < Y * c := (div_lt_iff₀ hc).1 hsK
  have h7 : C' * η * Y * 20000 ≤ c * Y := by nlinarith
  have h8 : 0 ≤ |B| ^ 6 * V := by positivity
  nlinarith

/-- Near a point that is not a center the field has a better rate. -/
theorem rates_regular {P : Flat.Profile} {Cc A R C' κ η : ℝ} (hC' : 0 < C') (hκ1 : κ < 1 / 4)
    (hctl : rates_Control 𝓜 C') {N : ℕ} {a : ℝ → E → E} {p : Fin N → M} {ℓ ρ : ℝ}
    {Φ : Fin N → E → M} {G : Fin N → E → E →L[ℝ] E} (ha : Flat.IsCutoff P Cc R a)
    (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hRρ : R ≤ ρ) {z : ℝ → 𝓜.V}
    {w : ℝ → VF M} (hw : ∀ s ∈ Ico (0 : ℝ) 1, w s ∈ Sol M)
    (hz : ∀ s ∈ Ico (0 : ℝ) 1, ‖z s‖ ≤ η * (1 - s) ^ (κ - 1 / 4))
    (hwz : ∀ s ∈ Ico (0 : ℝ) 1,
      𝓜.ofField (w s) = 𝓜.ofField (rates_total ℓ ρ Φ G (a s)) + z s) {x : M}
    (hx : x ∉ range p) : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∃ B : ℝ, ∀ s ∈ Ico (0 : ℝ) 1,
      ∫⁻ y in O, (nablaSq (w s) y + ‖w s y‖ₑ ^ 2) ∂(vol M)
          ≤ ENNReal.ofReal (B * (1 - s) ^ (-(1 / 2) + 2 * κ)) ∧
        ∫⁻ y in O, ‖w s y‖ₑ ^ 6 ∂(vol M)
          ≤ ENNReal.ofReal (B * (1 - s) ^ (-(3 / 2) + 6 * κ)) := by
  obtain ⟨O, hO, hxO, B, hB, hbd⟩ := rates_total_bounded h hRρ ha hx
  have hfin : IsFiniteMeasure (vol M) := vol_finite
  set V : ℝ := (vol M univ).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVe : vol M univ = ENNReal.ofReal V := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  set D₁ : ℝ := (2 * B + 2 * B ^ 2) * V + 2 * (C' * η ^ 2) with hD₁
  set D₂ : ℝ := 32 * B ^ 6 * V + 32 * (C' * η ^ 6) with hD₂
  have hD₁0 : 0 ≤ D₁ := by positivity
  have hD₂0 : 0 ≤ D₂ := by positivity
  refine ⟨O, hO, hxO, D₁ + D₂, fun s hs => ?_⟩
  have h1s : 0 < 1 - s := by linarith [hs.2]
  have hrate : ∀ n : ℕ, ((1 - s) ^ (κ - 1 / 4)) ^ n = (1 - s) ^ ((κ - 1 / 4) * n) :=
    rates_rpow_pow h1s _
  have hX : ((1 - s) ^ (κ - 1 / 4)) ^ 2 = (1 - s) ^ (-(1 / 2) + 2 * κ) := by
    rw [hrate]
    congr 1
    push_cast
    ring
  have hY : ((1 - s) ^ (κ - 1 / 4)) ^ 6 = (1 - s) ^ (-(3 / 2) + 6 * κ) := by
    rw [hrate]
    congr 1
    push_cast
    ring
  have hX1 : 1 ≤ (1 - s) ^ (-(1 / 2) + 2 * κ) :=
    rates_one_le h1s (by linarith [hs.1]) (by linarith)
  have hY1 : 1 ≤ (1 - s) ^ (-(3 / 2) + 6 * κ) :=
    rates_one_le h1s (by linarith [hs.1]) (by linarith)
  set X := (1 - s) ^ (-(1 / 2) + 2 * κ)
  set Y := (1 - s) ^ (-(3 / 2) + 6 * κ)
  have hv := rates_total_mem h hRρ (ha.test s hs.2)
  have hbs := hbd s hs
  beta_reduce at hbs
  set v := rates_total ℓ ρ Φ G (a s) with hvd
  obtain ⟨r, hr, hrz⟩ := rates_rest 𝓜 hv (hw s hs) (hwz s hs)
  obtain ⟨h1, h2⟩ := hctl r
  rw [hrz] at h1 h2
  have h3 : ‖z s‖ ^ 2 ≤ η ^ 2 * X := by
    rw [← hX, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz s hs) 2
  have h4 : ‖z s‖ ^ 6 ≤ η ^ 6 * Y := by
    rw [← hY, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz s hs) 6
  have hm1 : Measurable (nablaSq r.1) := (rates_nablaSq_continuous r.2.1).measurable
  have hm2 : ∀ n : ℕ, Measurable fun x => ‖r.1 x‖ₑ ^ n := fun n =>
    (rates_enorm_continuous r.2.1).measurable.pow_const n
  have hm3 : Measurable fun y => nablaSq r.1 y + ‖r.1 y‖ₑ ^ 2 := hm1.add (hm2 2)
  have hwv : ∀ y, w s y = v y + r.1 y := fun y => congrFun hr y
  have hvn : ∀ y ∈ O, ∀ n : ℕ, ‖v y‖ₑ ^ n ≤ ENNReal.ofReal (B ^ n) := fun y hy n => by
    rw [rates_enorm_sq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hbs y hy).2 n)
  constructor
  · calc _ ≤ ∫⁻ y in O, (ENNReal.ofReal (2 * B + 2 * B ^ 2)
            + 2 * (nablaSq r.1 y + ‖r.1 y‖ₑ ^ 2)) ∂(vol M) := by
          refine setLIntegral_mono' hO.measurableSet fun y hy => ?_
          have h5 := rates_nablaSq_add hv.1 r.2.1 y
          rw [← hr] at h5
          have h6 := rates_enorm_add_sq (v y) (r.1 y)
          rw [← hwv] at h6
          refine (add_le_add h5 h6).trans ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul two_pos.le,
            ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
          calc _ ≤ 2 * ENNReal.ofReal B + 2 * nablaSq r.1 y
                + (2 * ENNReal.ofReal (B ^ 2) + 2 * ‖r.1 y‖ₑ ^ 2) := by
                gcongr
                exacts [(hbs y hy).1, hvn y hy 2]
            _ = _ := by ring
      _ ≤ ∫⁻ y, (ENNReal.ofReal (2 * B + 2 * B ^ 2)
            + 2 * (nablaSq r.1 y + ‖r.1 y‖ₑ ^ 2)) ∂(vol M) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((2 * B + 2 * B ^ 2) * V) + 2 * (gradSq r.1 + l2Sq r.1) := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_const_mul _ hm3, lintegral_add_left hm1, hVe,
            ENNReal.ofReal_mul (by positivity)]
          rfl
      _ ≤ ENNReal.ofReal ((2 * B + 2 * B ^ 2) * V)
            + 2 * ENNReal.ofReal (C' * (η ^ 2 * X)) := by
          gcongr
          exact h1.trans (ENNReal.ofReal_le_ofReal (by gcongr))
      _ = ENNReal.ofReal ((2 * B + 2 * B ^ 2) * V + 2 * (C' * (η ^ 2 * X))) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul two_pos.le,
            ENNReal.ofReal_ofNat]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 : (2 * B + 2 * B ^ 2) * V ≤ (2 * B + 2 * B ^ 2) * V * X :=
            le_mul_of_one_le_right (by positivity) hX1
          have h6 : 0 ≤ D₂ * X := by positivity
          calc _ ≤ (2 * B + 2 * B ^ 2) * V * X + 2 * (C' * (η ^ 2 * X)) + D₂ * X := by linarith
            _ = _ := by rw [hD₁]; ring
  · calc _ ≤ ∫⁻ y in O, (ENNReal.ofReal (32 * B ^ 6) + 32 * ‖r.1 y‖ₑ ^ 6) ∂(vol M) := by
          refine setLIntegral_mono' hO.measurableSet fun y hy => ?_
          have h6 := rates_enorm_add_six (v y) (r.1 y)
          rw [← hwv] at h6
          refine h6.trans ?_
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          gcongr
          exact hvn y hy 6
      _ ≤ ∫⁻ y, (ENNReal.ofReal (32 * B ^ 6) + 32 * ‖r.1 y‖ₑ ^ 6) ∂(vol M) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (32 * B ^ 6 * V) + 32 * ∫⁻ y, ‖r.1 y‖ₑ ^ 6 ∂(vol M) := by
          rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ (hm2 6),
            hVe, ENNReal.ofReal_mul (q := V) (by positivity)]
      _ ≤ ENNReal.ofReal (32 * B ^ 6 * V) + 32 * ENNReal.ofReal (C' * (η ^ 6 * Y)) := by
          gcongr
          exact h2.trans (ENNReal.ofReal_le_ofReal (by gcongr))
      _ = ENNReal.ofReal (32 * B ^ 6 * V + 32 * (C' * (η ^ 6 * Y))) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32) (q := C' * (η ^ 6 * Y)),
            ENNReal.ofReal_ofNat]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 : 32 * B ^ 6 * V ≤ 32 * B ^ 6 * V * Y :=
            le_mul_of_one_le_right (by positivity) hY1
          have h6 : 0 ≤ D₁ * Y := by positivity
          calc _ ≤ 32 * B ^ 6 * V * Y + 32 * (C' * (η ^ 6 * Y)) + D₁ * Y := by linarith
            _ = _ := by rw [hD₂]; ring

end ClosedNS
