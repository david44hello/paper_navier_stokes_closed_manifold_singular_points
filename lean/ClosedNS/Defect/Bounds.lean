-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Path
public import ClosedNS.Defect.Decay
public import ClosedNS.Defect.Radius

/-!
# The two estimates in one chart

The norm of the shrinking field in `V`, with a constant that does not depend on the radius of the
cutoff, and the pairing of the residual with a test field.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- A good cutoff is a smooth family of solenoidal fields with supports in one smaller ball. -/
theorem defect_cutoff_family {P : Flat.Profile} {Cc R : ℝ} {a : ℝ → E → E} {ϖ : ℝ → E → ℝ}
    (h : Flat.IsGoodCutoff P Cc R a ϖ) : ∃ r < R, defect_Family r a ∧
      (∀ t < 1, ContDiff ℝ ∞ (ϖ t)) ∧ ∀ t < 1, ∀ x ∉ closedBall (0 : E) r, ϖ t x = 0 := by
  obtain ⟨r₁, hr₁, h₁⟩ := h.cutoff.support
  obtain ⟨r₂, hr₂, h₂⟩ := h.support_p
  refine ⟨max r₁ r₂, max_lt hr₁ hr₂, ⟨h.cutoff.smooth, fun t ht x hx => ?_, fun t ht x =>
    (h.cutoff.test t ht.2).div_free x⟩, fun t ht => ?_, fun t ht x hx => ?_⟩
  · exact image_eq_zero_of_notMem_tsupport fun hx' =>
      hx (closedBall_subset_closedBall (le_max_left _ _) (h₁ t ht hx'))
  · exact contDiffOn_univ.1 (h.smooth_p.comp (contDiff_prodMk_right t).contDiffOn
      fun x _ => ⟨ht, mem_univ x⟩)
  · exact image_eq_zero_of_notMem_tsupport fun hx' =>
      hx (closedBall_subset_closedBall (le_max_right _ _) (h₂ t ht hx'))

theorem defect_dist_pos {s : ℝ} (hs : s < 1) (y : E) : 0 < √(1 - s) + ‖y‖ :=
  add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by linarith)) (norm_nonneg y)

theorem defect_dist_le {s R : ℝ} (hs : 0 ≤ s) {y : E} (hy : y ∈ ball (0 : E) R) :
    √(1 - s) + ‖y‖ ≤ 1 + R := by
  have h1 : √(1 - s) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  linarith [mem_ball_zero_iff.1 hy]

/-- The pointwise bounds of the cutoff in the form that is used in the chart. -/
theorem defect_cutoff_ord {P : Flat.Profile} {Cc R ρ : ℝ} {a : ℝ → E → E} {ϖ : ℝ → E → ℝ}
    (h : Flat.IsGoodCutoff P Cc R a ϖ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (y : E) :
    defect_Ord (ball 0 ρ) y (√(1 - s) + ‖y‖) 2 1 (3 * |Cc|) (a s) := by
  have hd := defect_dist_pos hs.2 y
  have hC : Cc ≤ 3 * |Cc| := by linarith [le_abs_self Cc, abs_nonneg Cc]
  have hC' : 3 * Cc ≤ 3 * |Cc| := by linarith [le_abs_self Cc]
  refine ⟨(h.cutoff.test s hs.2).smooth.contDiffOn, fun i hi => ?_⟩
  set d := √(1 - s) + ‖y‖ with hdd
  have z : ∀ n : ℕ, d ^ (-(n : ℤ)) = d⁻¹ ^ n := fun n => by
    rw [zpow_neg, inv_pow, zpow_natCast]
  interval_cases i
  · rw [norm_iteratedFDeriv_zero, show (-(1 + ((0 : ℕ) : ℤ))) = -((1 : ℕ) : ℤ) by norm_num, z,
      pow_one]
    exact (h.bound_zero s hs y).trans (by gcongr)
  · rw [norm_iteratedFDeriv_one, show (-(1 + ((1 : ℕ) : ℤ))) = -((2 : ℕ) : ℤ) by norm_num, z]
    refine (Flat.cutoff_le_grad _ _).trans ?_
    calc _ ≤ 3 * (Cc * d⁻¹ ^ 2) := by gcongr; exact h.bound_one s hs y
      _ = 3 * Cc * d⁻¹ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · rw [show (-(1 + ((2 : ℕ) : ℤ))) = -((3 : ℕ) : ℤ) by norm_num, z]
    exact (h.bound_two s hs y).trans (by gcongr)

/-- The curl in the chart has the size of the flat one, with a constant that does not depend on
the radius. -/
theorem defect_curl_bound {ρ κ d D B c : ℝ} {W : E → E →L[ℝ] E} {m : E → ℝ} {a : E → E}
    (hW : defect_Metric ρ κ W m) (hκ : 0 ≤ κ) {y : E} (hy : y ∈ ball (0 : E) ρ) (hd : 0 < d)
    (hyd : ‖y‖ ≤ d) (hdD : d ≤ D) (hB : κ * D ≤ B) (ha : defect_Ord (ball 0 ρ) y d 2 1 c a) :
    ‖Flat.curl (fun x => W x (a x)) y‖
      ≤ ‖Flat.pulse_curlL‖ * (c + 2 * (B * c)) * d⁻¹ ^ 2 := by
  have hc := ha.nonneg hd
  have hU : IsOpen (ball (0 : E) ρ) := isOpen_ball
  have oE : defect_Ord (ball 0 ρ) y d 1 (-1) κ fun z => W z - 1 := by
    refine ⟨hW.smooth_W.sub contDiffOn_const, fun i hi => ?_⟩
    interval_cases i
    · rw [norm_iteratedFDeriv_zero]
      refine (hW.zero y hy).trans ?_
      norm_num
      gcongr
    · have h1 : ‖iteratedFDeriv ℝ (0 + 1) (fun z => W z - 1) y‖
          = ‖iteratedFDeriv ℝ (0 + 1) W y‖ := by
        rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
        congr 2
        funext z
        exact fderiv_sub_const _
      rw [zero_add] at h1
      rw [h1]
      refine (hW.one y hy).trans ?_
      norm_num
  have oEa : defect_Ord (ball 0 ρ) y d 1 0 (2 * (κ * c)) fun z => (W z - 1) (a z) := by
    refine (defect_Ord.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hU hy hd oE
      (ha.mono hd one_le_two le_rfl)).mono hd le_rfl ?_
    have hid : ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc _ ≤ 1 * (2 ^ 1 * (κ * c)) := by gcongr
      _ = _ := by ring
  have o1 := ((ha.mono hd one_le_two le_rfl).curl hU hy).norm_le
  have o2 := ((oEa.curl hU hy).weaken hd hdD).norm_le
  have hWa : (fun x => W x (a x)) = fun x => a x + (W x - 1) (a x) := by
    funext x; simp
  have z2 : d ^ (-(1 + 1) : ℤ) = d⁻¹ ^ 2 := by
    rw [show (-(1 + 1) : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, inv_pow, zpow_natCast]
  have z2' : d ^ (-(0 + 1 + 1) : ℤ) = d⁻¹ ^ 2 := by rw [zero_add]; exact z2
  rw [z2] at o1
  rw [z2'] at o2
  have hL : 0 ≤ ‖Flat.pulse_curlL‖ := norm_nonneg Flat.pulse_curlL
  rw [hWa, defect_curl_add
    ((ha.smooth.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
    ((oEa.smooth.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))]
  refine (norm_add_le _ _).trans ((add_le_add o1 o2).trans ?_)
  calc _ = ‖Flat.pulse_curlL‖ * (c + 2 * (κ * D * c)) * d⁻¹ ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem defect_weight {s : ℝ} (hs : s < 1) : √((√(1 - s))⁻¹) = (1 - s) ^ (-(1 / 4) : ℝ) := by
  have h1 : 0 ≤ 1 - s := by linarith
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg h1, ← Real.rpow_mul h1]
  norm_num

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable (𝓜 : EnergyModel M)

/-- The norm of the shrinking field in one chart. -/
theorem defect_norm_bound (Cc : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (P : Flat.Profile) (R : ℝ) (a : ℝ → E → E)
    (ϖ : ℝ → E → ℝ) (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E), 1 ≤ R →
    Flat.IsGoodCutoff P Cc R a ϖ → IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → 4 * R ≤ ρ → A * ℓ * R ≤ 1 →
    ∀ s ∈ Ico (0 : ℝ) 1,
      ‖𝓜.ofField (push ℓ ρ Φ G (a s))‖ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ) := by
  obtain ⟨Cm, hCm, hmet⟩ := defect_metric (M := M)
  obtain ⟨CM, hCM, hrad⟩ := defect_radius M
  obtain ⟨I, hI, hI4⟩ := defect_int_four
  set c : ℝ := 3 * |Cc| with hc
  have hc0 : 0 ≤ c := by positivity
  set K₁ : ℝ := ‖Flat.pulse_curlL‖ * (c + 2 * (2 * Cm * c)) with hK₁
  have hL : 0 ≤ ‖Flat.pulse_curlL‖ := norm_nonneg Flat.pulse_curlL
  have hK₁0 : 0 ≤ K₁ := by positivity
  set K₂ : ℝ := c * CM with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set T : ℝ := 5 / 2 * (K₁ ^ 2 + K₂ ^ 2) * I with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨√T + 1, by positivity, ?_⟩
  intro P R a ϖ p ℓ ρ A Φ G hR hcut h hℓ hRρ hA s hs
  have hℓ0 := h.scale_pos
  have hA0 := h.const_pos
  have hAℓ0 : 0 < A * ℓ := by positivity
  have hAℓ : A * ℓ ≤ 1 := le_trans (by nlinarith) hA
  have hW := hmet p ℓ ρ A Φ G h hℓ hAℓ
  obtain ⟨r, hr, hfam, -, -⟩ := defect_cutoff_family hcut
  have hRρ' : R < ρ := by linarith
  have hrρ : r < ρ := hr.trans hRρ'
  have hV := hfam.test hrρ hs
  have hδ : 0 < √(1 - s) := Real.sqrt_pos.2 (by linarith [hs.2])
  set w : E → ℝ := fun y => (√(1 - s) + ‖y‖)⁻¹ with hw
  have hw0 : ∀ y, 0 < w y := fun y => inv_pos.2 (defect_dist_pos hs.2 y)
  have hκ0 : 0 ≤ Cm * (A * ℓ) := by positivity
  -- the curl and the field are at most multiples of `w²`
  have p1 : ∀ y ∈ ball (0 : E) ρ, ‖chartCurl G (a s) y‖ ≤ K₁ * w y ^ 2 := fun y hy => by
    by_cases hyR : y ∈ ball (0 : E) R
    · refine defect_curl_bound hW hκ0 hy (defect_dist_pos hs.2 y)
        (by linarith [hδ]) (defect_dist_le hs.1 hyR) ?_ (defect_cutoff_ord hcut hs y)
      calc Cm * (A * ℓ) * (1 + R) ≤ Cm * (A * ℓ) * (2 * R) := by gcongr; linarith
        _ = 2 * Cm * (A * ℓ * R) := by ring
        _ ≤ 2 * Cm * 1 := by gcongr
        _ = _ := by ring
    · rw [defect_chartCurl_zero fun hy' => hyR (closedBall_subset_ball hr
        (hfam.tsupport_le hs.2 hy')), norm_zero]
      exact mul_nonneg hK₁0 (by positivity)
  have p2 : ∀ y ∈ ball (0 : E) ρ, ℓ * ‖a s y‖ ≤ K₂ * w y ^ 2 := fun y hy => by
    by_cases hyR : y ∈ ball (0 : E) R
    · have h1 := (defect_cutoff_ord (ρ := ρ) hcut hs y).norm_le
      rw [zpow_neg, zpow_one] at h1
      have h2 : ℓ ≤ CM * w y := by
        rw [hw, ← div_eq_mul_inv, le_div_iff₀ (defect_dist_pos hs.2 y)]
        calc _ ≤ ℓ * (1 + R) := mul_le_mul_of_nonneg_left (defect_dist_le hs.1 hyR) hℓ0.le
          _ ≤ ℓ * ρ := by gcongr; linarith
          _ ≤ CM := hrad p ℓ ρ A Φ G h
      calc _ ≤ (CM * w y) * (c * w y) := mul_le_mul h2 h1 (norm_nonneg _) (by
            have := hw0 y; positivity)
        _ = _ := by rw [hK₂]; ring
    · rw [hfam.off s hs.2 y fun hy' => hyR (closedBall_subset_ball hr hy'), norm_zero, mul_zero]
      exact mul_nonneg hK₂0 (by positivity)
  have hKρ : closedBall (0 : E) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
  have cW := hW.smooth_W.continuousOn
  have cV : ContinuousOn (a s) (ball 0 ρ) := hV.smooth.continuous.continuousOn
  have cY : ContinuousOn (chartCurl G (a s)) (ball 0 ρ) :=
    (defect_chartCurl_smooth h hV.smooth.contDiffOn).continuousOn
  have i1 : IntegrableOn (fun y => ⟪mat G y (chartCurl G (a s) y), chartCurl G (a s) y⟫_ℝ)
      (ball (0 : E) ρ) := defect_integrableOn (isCompact_closedBall (0 : E) r) hKρ
    (ContinuousOn.inner (𝕜 := ℝ) (cW.clm_apply cY) cY) fun x hx => by
      rw [defect_chartCurl_zero fun hx' => hx (hfam.tsupport_le hs.2 hx'), inner_zero_right]
  have i2 : IntegrableOn (fun y => ⟪mat G y (a s y), a s y⟫_ℝ)
      (ball (0 : E) ρ) := defect_integrableOn (isCompact_closedBall (0 : E) r) hKρ
    (ContinuousOn.inner (𝕜 := ℝ) (cW.clm_apply cV) cV) fun x hx => by
      rw [hfam.off s hs.2 x hx, inner_zero_right]
  have hquad : ∀ (f : E → ℝ) (K : ℝ), 0 ≤ K → IntegrableOn f (ball (0 : E) ρ) →
      (∀ y ∈ ball (0 : E) ρ, f y ≤ K * w y ^ 4) →
      ∫ y in ball (0 : E) ρ, f y ≤ K * (I * (√(1 - s))⁻¹) := fun f K hK hf hfK => by
    have hwi := (hI4 _ hδ).1
    calc _ ≤ ∫ y in ball (0 : E) ρ, K * w y ^ 4 :=
          setIntegral_mono_on hf (hwi.integrableOn.const_mul K) measurableSet_ball hfK
      _ = K * ∫ y in ball (0 : E) ρ, w y ^ 4 := integral_const_mul _ _
      _ ≤ K * ∫ y, w y ^ 4 := by
          refine mul_le_mul_of_nonneg_left (setIntegral_le_integral hwi
            (Eventually.of_forall fun y => ?_)) hK
          have := hw0 y
          change 0 ≤ w y ^ 4
          positivity
      _ ≤ _ := by gcongr; exact (hI4 _ hδ).2
  have q1 := hquad _ (5 / 2 * K₁ ^ 2) (by positivity) i1 fun y hy => by
    refine (defect_mat_upper h hy _).trans ?_
    calc _ ≤ 5 / 2 * (K₁ * w y ^ 2) ^ 2 := by gcongr; exact p1 y hy
      _ = _ := by ring
  have q2 := hquad _ (5 / 2 * K₂ ^ 2) (by positivity) (i2.const_mul (ℓ ^ 2)) fun y hy => by
    calc _ ≤ ℓ ^ 2 * (5 / 2 * ‖a s y‖ ^ 2) := by gcongr; exact defect_mat_upper h hy _
      _ = 5 / 2 * (ℓ * ‖a s y‖) ^ 2 := by ring
      _ ≤ 5 / 2 * (K₂ * w y ^ 2) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (p2 y hy) 2) (by norm_num)
      _ = _ := by ring
  rw [integral_const_mul] at q2
  have hsq : ‖𝓜.ofField (push ℓ ρ Φ G (a s))‖ ^ 2 ≤ T * (√(1 - s))⁻¹ := by
    rw [defect_ofField_norm 𝓜 h hV]
    refine (add_le_add q1 q2).trans (le_of_eq ?_)
    rw [hT]; ring
  have h1 := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul hT0, defect_weight hs.2] at h1
  refine h1.trans ?_
  have : 0 ≤ (1 - s) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (by linarith [hs.2]) _
  gcongr
  linarith

theorem defect_res_off {W : E → E →L[ℝ] E} {m : E → ℝ} {lam : ℝ} {a a' : E → E} {ϖ : E → ℝ}
    {K : Set E} (hK : IsClosed K) (ha : ∀ x ∉ K, a x = 0) (ha' : ∀ x ∉ K, a' x = 0)
    (hϖ : ∀ x ∉ K, ϖ x = 0) {y : E} (hy : y ∉ K) : defect_res W m lam a a' ϖ y = 0 := by
  have h1 : ∀ x ∉ K, Flat.curl (fun x => W x (a x)) x = 0 := fun x hx =>
    defect_curl_zero fun hx' => hx (defect_tsupport_le (f := fun x => W x (a x)) hK
      (fun z hz => by simp only [ha z hz, map_zero]) hx')
  have h2 : Flat.curl (fun z => W z (Flat.curl (fun x => W x (a x)) z)) y = 0 :=
    defect_curl_zero fun hx' => hy (defect_tsupport_le hK
      (fun z hz => by simp only [h1 z hz, map_zero]) hx')
  have h3 : Flat.heatPot_gradS ϖ y = 0 :=
    defect_gradS_zero fun hx' => hy (defect_tsupport_le hK hϖ hx')
  have h4 : Flat.heatPot_gradS (fun z => ‖a z‖ ^ 2 / 2) y = 0 :=
    defect_gradS_zero fun hx' => hy (defect_tsupport_le (f := fun z => ‖a z‖ ^ 2 / 2) hK
      (fun z hz => by simp [ha z hz]) hx')
  rw [defect_res, defect_field, ha' y hy, h2, h3, h4, ha y hy, defect_cross_eq]
  simp

/-- The pairing of the residual with a test field. -/
theorem defect_residual_pair (Cc : ℝ) : ∃ Ca : ℝ, 0 < Ca ∧ ∀ R : ℝ, 1 ≤ R → ∃ CR : ℝ, 0 < CR ∧
    ∀ (P : Flat.Profile) (a : ℝ → E → E) (ϖ : ℝ → E → ℝ) (p : M) (ℓ ρ A : ℝ) (Φ : E → M)
      (G : E → E →L[ℝ] E), Flat.IsGoodCutoff P Cc R a ϖ → IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 →
      4 * R ≤ ρ → A * ℓ * R ≤ 1 → ∀ s ∈ Ico (0 : ℝ) 1, ∀ φ : Sol M,
      |∫ y in ball (0 : E) ρ, ⟪defect_res (mat G) (fun y => (dens G y)⁻¹) (ℓ ^ 2) (a s)
          (fun x => deriv (fun t => a t x) s) (ϖ s) y, hat ℓ Φ G φ.1 y⟫_ℝ|
        ≤ ℓ⁻¹ * (Ca * R ^ (-(3 / 2) : ℝ) + CR * ((A + 1) * ℓ) * (1 - s) ^ (-(1 / 4) : ℝ))
          * ‖𝓜.toH φ‖ := by
  obtain ⟨Cm, hCm, hmet⟩ := defect_metric (M := M)
  obtain ⟨Cp, hCp, hpair⟩ := defect_pair
  refine ⟨2 * Cp * |Cc| + 1, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨C', hC', hres⟩ := defect_residual_bound (c := 3 * |Cc|) (B := Cm * (1 + R)) (D := 1 + R)
    (by positivity) (by linarith)
  refine ⟨2 * Cp * C' * (Cm * (1 + R) + 1), by positivity, ?_⟩
  intro P a ϖ p ℓ ρ A Φ G hcut h hℓ hRρ hA s hs φ
  have hℓ0 := h.scale_pos
  have hA0 := h.const_pos
  have hAℓ0 : 0 < A * ℓ := by positivity
  have hAℓ : A * ℓ ≤ 1 := le_trans (by nlinarith) hA
  have hW := hmet p ℓ ρ A Φ G h hℓ hAℓ
  obtain ⟨r, hr, hfam, hϖs, hϖ0⟩ := defect_cutoff_family hcut
  have hRρ' : R < ρ := by linarith
  have hδ : 0 < √(1 - s) := Real.sqrt_pos.2 (by linarith [hs.2])
  have hκ0 : 0 ≤ Cm * (A * ℓ) := by positivity
  have htest := hcut.cutoff.test s hs.2
  set e : ℝ := Cm * (A * ℓ) * (1 + R) + ℓ ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  have hmain := hpair R ρ (√(1 - s)) (|Cc| * R⁻¹ ^ 3) (C' * e)
    (defect_res (mat G) (fun y => (dens G y)⁻¹) (ℓ ^ 2) (a s)
      (fun x => deriv (fun t => a t x) s) (ϖ s)) (hat ℓ Φ G φ.1) hR0 hRρ' hδ (by positivity)
    (by positivity) (chart_hat_smooth h φ.2.1).continuousOn (fun y hy => ?_) (fun y hy => ?_)
  · refine hmain.trans ?_
    have h1 : √(R ^ 3) * R⁻¹ ^ 3 = R ^ (-(3 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast R 3, ← Real.rpow_neg hR0.le,
        ← Real.rpow_mul hR0.le, ← Real.rpow_add hR0]
      norm_num
    rw [defect_weight hs.2]
    set θ := (1 - s) ^ (-(1 / 4) : ℝ) with hθ
    have hθ0 : 0 ≤ θ := Real.rpow_nonneg (by linarith [hs.2]) _
    have hRp : 0 ≤ R ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hR0.le _
    have h2 := defect_dual 𝓜 h hRρ' φ
    have h3 : e ≤ (Cm * (1 + R) + 1) * ((A + 1) * ℓ) := by
      have h4 : ℓ ^ 2 ≤ ℓ := by nlinarith
      have h5 : 0 ≤ Cm * (1 + R) * ℓ := by positivity
      rw [he]; nlinarith
    calc _ ≤ Cp * (|Cc| * R⁻¹ ^ 3 * √(R ^ 3) + C' * e * θ) * (2 * ℓ⁻¹ * ‖𝓜.toH φ‖) := by
          gcongr
      _ = ℓ⁻¹ * (2 * Cp * |Cc| * (√(R ^ 3) * R⁻¹ ^ 3) + 2 * Cp * C' * e * θ) * ‖𝓜.toH φ‖ := by
          ring
      _ ≤ ℓ⁻¹ * ((2 * Cp * |Cc| + 1) * R ^ (-(3 / 2) : ℝ)
          + 2 * Cp * C' * ((Cm * (1 + R) + 1) * ((A + 1) * ℓ)) * θ) * ‖𝓜.toH φ‖ := by
          rw [h1]
          gcongr
          linarith
      _ = _ := by ring
  · have hyρ := ball_subset_ball hRρ'.le hy
    rw [defect_res_sub htest.smooth htest.compact htest.div_free]
    refine (norm_add_le _ _).trans (add_le_add ((hcut.defect s hs y).trans ?_) ?_)
    · have := le_abs_self Cc
      gcongr
    · have hκD : Cm * (A * ℓ) * (1 + R) ≤ Cm * (1 + R) := by
        have : 0 ≤ Cm * (1 + R) := by positivity
        nlinarith
      refine (hres ρ _ (ℓ ^ 2) (mat G) _ (a s) _ y (√(1 - s) + ‖y‖) hW hκ0 hκD (by positivity) hyρ
        (defect_dist_pos hs.2 y) (by linarith) (defect_dist_le hs.1 hy)
        (defect_cutoff_ord hcut hs y) ?_).1
      refine (hcut.bound_time s hs y).trans ?_
      have h1 := defect_dist_pos hs.2 y
      have h2 : Cc ≤ 3 * |Cc| := by linarith [le_abs_self Cc, abs_nonneg Cc]
      gcongr
  · exact defect_res_off isClosed_closedBall (hfam.off s hs.2) (fun x hx => hfam.deriv_off hs.2 hx)
      (hϖ0 s hs.2) fun hy' => hy (closedBall_subset_ball hr hy')

end ClosedNS
