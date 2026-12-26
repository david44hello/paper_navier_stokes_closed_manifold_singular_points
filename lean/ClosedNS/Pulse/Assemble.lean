-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.Smooth
public import ClosedNS.Pulse.Source

/-!
# The localized response for smooth sources

The comparison with the heat flow of the manifold with all constants, the linearity of the
localized response, and the comparison of the linearized sources.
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
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable (𝓜 : EnergyModel M) {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V} {p : M} {ℓ ρ A R : ℝ} {Φ : E → M}
  {G : E → E →L[ℝ] E}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The sizes for a chart with `A ℓ R ≤ 1`. -/
theorem pulse_size {Cm : ℝ} (hCm : 0 < Cm)
    (hmet : ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E), IsScaledChart p ℓ ρ A Φ G →
      ℓ ≤ 1 → A * ℓ ≤ 1 → defect_Metric ρ (Cm * (A * ℓ)) (mat G) fun y => (dens G y)⁻¹)
    (h : IsScaledChart p ℓ ρ A Φ G) (hℓ : ℓ ≤ 1) (hR : 1 ≤ R) (hρ : 4 * R ≤ ρ)
    (hA : A * ℓ * R ≤ 1) : A * ℓ ≤ 1 ∧
      pulse_Size ℓ ρ (Cm * (A * ℓ)) R (3 * Cm) (mat G) fun y => (dens G y)⁻¹ := by
  have h1 : 0 < A * ℓ := mul_pos h.const_pos h.scale_pos
  have h2 : A * ℓ ≤ 1 := (le_mul_of_one_le_right h1.le hR).trans hA
  refine ⟨h2, hmet p ℓ ρ A Φ G h hℓ h2, by positivity, hR, hρ, ?_, h.scale_pos, hℓ⟩
  calc _ = 3 * Cm * (A * ℓ * R) := by ring
    _ ≤ 3 * Cm * 1 := by gcongr
    _ = _ := mul_one _

section Flow

variable {CS : ℝ} {vel : Flat.L2G →L[ℝ] Flat.L6} {S' : ℝ → Flat.Xs univ →L[ℝ] Flat.Xs univ}
  {N' : ℝ → Flat.L2 →L[ℝ] Flat.Xs univ} {K' : ℝ → Flat.L32 →L[ℝ] Flat.Xs univ}

/-- The path of the localized field in `V`. -/
theorem pulse_field_cont {κ B CA : ℝ} (h : IsScaledChart p ℓ ρ A Φ G)
    (hs : pulse_Size ℓ ρ κ R B (mat G) fun y => (dens G y)⁻¹) {f : E → E} {P : ℝ → E → E}
    (hP : Flat.IsHeatPotential CA f P) :
    Continuous (fun s => pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_B P s)) ∧
      Continuous fun s => 𝓜.ofField (push ℓ ρ Φ G (Flat.pulse_Vt P 0 R s)) :=
  ⟨pulse_path_cont 𝓜 h hs (F := fun s => Flat.pulse_V (Flat.pulse_B P s) 0 R)
      (fun s => pulse_in_V (Flat.pulse_B_smooth hP s) hs.hR0) (Flat.pulse_V_JC hP 0 R 1),
    pulse_path_cont 𝓜 h hs (F := fun s => Flat.pulse_Vt P 0 R s)
      (fun s => pulse_in_V (Flat.pulse_contDiff_lap (Flat.pulse_B_smooth hP s)) hs.hR0)
      (Flat.pulse_Vt_JC hP 0 R 1)⟩

/-- The time derivative of the localized field, tested in `H`. -/
theorem pulse_field_deriv {κ B CA : ℝ} (h : IsScaledChart p ℓ ρ A Φ G)
    (hs : pulse_Size ℓ ρ κ R B (mat G) fun y => (dens G y)⁻¹) {f : E → E} {P : ℝ → E → E}
    (hP : Flat.IsHeatPotential CA f P) {s : ℝ} (hs1 : s ∈ Icc (0 : ℝ) 1) (χ : Sol M) :
    ⟪𝓜.j (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_B P s)), 𝓜.toH χ⟫_ℝ
      - ⟪𝓜.j (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_B P 0)), 𝓜.toH χ⟫_ℝ
      = ∫ σ in (0 : ℝ)..s,
        ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G (Flat.pulse_Vt P 0 R σ))), 𝓜.toH χ⟫_ℝ := by
  have hR := hs.hR0
  have hsw : ∀ V : E → E, ∫ y in ball (0 : E) ρ, ⟪mat G y (V y), hat ℓ Φ G χ.1 y⟫_ℝ
      = ∫ y in ball (0 : E) ρ, ⟪V y, mat G y (hat ℓ Φ G χ.1 y)⟫_ℝ := fun V =>
    setIntegral_congr_fun (s := ball (0 : E) ρ) measurableSet_ball fun y hy =>
      hs.hW.symm y hy _ _
  have hV : ∀ s, 𝓜.j (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_B P s))
      = 𝓜.j (𝓜.ofField (push ℓ ρ Φ G (Flat.pulse_V (Flat.pulse_B P s) 0 R))) := fun _ => rfl
  have e1 : ∀ s, ⟪𝓜.j (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_B P s)), 𝓜.toH χ⟫_ℝ
      = ℓ ^ 2 * ∫ y in ball (0 : E) ρ, ⟪Flat.pulse_V (Flat.pulse_B P s) 0 R y,
        mat G y (hat ℓ Φ G χ.1 y)⟫_ℝ := fun s => by
    rw [hV, defect_ofField_l2 𝓜 h ((pulse_in_V (Flat.pulse_B_smooth hP s) hR).ball hR hs.hρ) χ, hsw]
  have e2 : ∀ s, ⟪𝓜.j (𝓜.ofField (push ℓ ρ Φ G (Flat.pulse_Vt P 0 R s))), 𝓜.toH χ⟫_ℝ
      = ℓ ^ 2 * ∫ y in ball (0 : E) ρ, ⟪Flat.pulse_Vt P 0 R s y,
        mat G y (hat ℓ Φ G χ.1 y)⟫_ℝ := fun s => by
    have hT : Flat.IsTestField (ball 0 ρ) (Flat.pulse_Vt P 0 R s) :=
      (pulse_in_V (Flat.pulse_contDiff_lap (Flat.pulse_B_smooth hP s)) hR).ball hR hs.hρ
    rw [defect_ofField_l2 𝓜 h hT χ, hsw]
  have hg : ContinuousOn (fun y => mat G y (hat ℓ Φ G χ.1 y)) (closedBall 0 (3 * R)) :=
    (pulse_Wph_smooth hs (chart_hat_smooth h χ.2.1)).continuousOn.mono hs.closed
  have h1 := (pulse_time_pair hP hR hs.h3 hg).2 0 ⟨le_rfl, zero_le_one⟩ s hs1 hs1.1
  simp only [e1, e2]
  rw [intervalIntegral.integral_const_mul, ← mul_sub, Flat.pulse_B_eq P hs1.1,
    Flat.pulse_B_eq P le_rfl, h1]

/-- The comparison with the response of the manifold, for smooth sources. -/
theorem pulse_smooth_bound (hS : IsHeat 𝓜 S D) (hvel : Flat.IsVelocityMap vel)
    (h' : Flat.IsStokesFlow CS univ vel S' N' K') {CA : ℝ} (hCA : 0 < CA)
    (hP : ∀ f : E → E, ContDiff ℝ ∞ f → HasCompactSupport f →
      Flat.IsHeatPotential CA f (Flat.pulse_pot f)) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    ∃ CR : ℝ, 0 < CR ∧ ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E)
      (τ : Flat.L32 →L[ℝ] 𝓜.V), IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → 4 * R ≤ ρ → A * ℓ * R ≤ 1 →
      IsTau 𝓜 ℓ Φ G R τ → ∀ φ : Flat.pulse_F 0 R, ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot φ.1 t)
          - ℓ ^ 2 • D (ℓ ^ 2 * t) (τ (Flat.pulse_toLp 0 R φ))‖
          ≤ (C * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)
            + CR * ((A + 1) * ℓ) * t ^ (-(3 / 4) : ℝ)) * ‖Flat.pulse_toLp 0 R φ‖ := by
  obtain ⟨C, hC, hflat⟩ := Flat.pulse_flat hvel h' hCA hP
  obtain ⟨Cm, hCm, hmet⟩ := defect_metric (M := M)
  obtain ⟨Ct, hCt, hgrad⟩ := pulse_test_grad 𝓜
  refine ⟨(4 * (1 + 3 * Cm) + 2) * C, by positivity, fun R hR => ?_⟩
  obtain ⟨CR, hCR, hb⟩ := hflat R hR
  have hR0 : 0 < R := by linarith
  have hL0 := norm_nonneg Flat.pulse_curlL
  obtain ⟨Kw, hKw, hKw0⟩ : ∃ Kw, Kw = pulse_Kw (3 * Cm) C CR ∧ 0 ≤ Kw :=
    ⟨_, rfl, pulse_Kw_nonneg (by positivity) hC.le hCR.le⟩
  obtain ⟨Kz, hKz, hKz0⟩ : ∃ Kz, Kz = (5 * CR + 48 * ‖Flat.pulse_curlL‖ * C) * (4 + Ct) ∧ 0 ≤ Kz :=
    ⟨_, rfl, by positivity⟩
  refine ⟨16 * (3 * Cm * R * Kw + 2 * (1 + 3 * Cm) * CR) + 2 * (3 * Cm * R * Kz) + 1,
    by positivity, ?_⟩
  intro p ℓ ρ A Φ G τ h hℓ hρ hA hτ φ t ht
  obtain ⟨hAℓ, hs⟩ := pulse_size hCm hmet h hℓ hR hρ hA
  have hA0 := h.const_pos
  have hℓ0 := h.scale_pos
  have hPφ := hP φ.1 φ.2.1 φ.2.2.1
  set P := Flat.pulse_pot φ.1 with hPd
  set F := Flat.pulse_toLp 0 R φ with hF
  have hN := norm_nonneg F
  have hk0 : 0 ≤ Cm * (A * ℓ) * (3 * R) := by positivity
  obtain ⟨c1, c2⟩ := pulse_field_cont 𝓜 h hs hPφ
  have hα : ∀ s, 0 ≤ s → pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_B P s)
      = pulse_field 𝓜 ℓ ρ Φ G R (P s) := fun s hs => by rw [Flat.pulse_B_eq P hs]
  have hw := fun σ (hσ : σ ∈ Ioc (0 : ℝ) 1) χ =>
    pulse_smooth_weak 𝓜 h hs hPφ hC.le hCR.le hN (hb φ) hσ χ
  simp only [← hKw] at hw
  have p1 : 0 ≤ R ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hR0.le _
  have hd := pulse_duhamel 𝓜 hS hℓ0 (b₁ := 2 * (1 + 3 * Cm) * C * R ^ (-(5 / 2) : ℝ) * ‖F‖)
    (b₂ := (Cm * (A * ℓ) * (3 * R) * Kw + ℓ * (2 * (1 + 3 * Cm) * CR)) * ‖F‖) (by positivity)
    (by positivity) c1.continuousOn c2.continuousOn
    (fun s hs1 χ => pulse_field_deriv 𝓜 h hs hPφ hs1 χ)
    (fun σ hσ χ => by rw [hα σ hσ.1.le]; exact (hw σ hσ χ).1)
    (fun σ hσ χ => by rw [hα σ hσ.1.le]; exact (hw σ hσ χ).2) t ht
  rw [hα t ht.1.le, hα 0 le_rfl] at hd
  have hz := pulse_initial 𝓜 hS hℓ0 (b₃ := 2 * C * R ^ (-(1 / 2) : ℝ) * ‖F‖)
    (b₄ := Cm * (A * ℓ) * (3 * R) * ‖F‖ * Kz) (t := t)
    (by have := Real.rpow_nonneg hR0.le (-(1 / 2)); positivity) (by positivity) ht.1
    (pulse_field 𝓜 ℓ ρ Φ G R (P 0)) (τ F) fun χ => by
      have hq : ⟪τ F, 𝓜.toV χ⟫_ℝ = ∫ y in ball (0 : E) R, ⟪φ.1 y, hat ℓ Φ G χ.1 y⟫_ℝ := by
        rw [hτ F χ]
        exact integral_congr_ae (ae_restrict_of_ae ((Flat.pulse_toLp_coe 0 R φ).mono fun y hy => by
          simp only [hF, hy]))
      rw [hKz]
      exact pulse_smooth_zero 𝓜 hCt.le hgrad h hAℓ hs hPφ φ.2.1 φ.2.2.2 hC.le hCR.le hN (hb φ) ht
        (τ F) χ hq
  have htri := norm_add_le (pulse_field 𝓜 ℓ ρ Φ G R (P t)
    - S (ℓ ^ 2 * t) (pulse_field 𝓜 ℓ ρ Φ G R (P 0))) (S (ℓ ^ 2 * t)
      (pulse_field 𝓜 ℓ ρ Φ G R (P 0)) - ℓ ^ 2 • D (ℓ ^ 2 * t) (τ F))
  rw [sub_add_sub_cancel] at htri
  refine htri.trans ((add_le_add hd hz).trans ?_)
  -- the powers and the constants
  have q1 : R ^ (-(5 / 2) : ℝ) ≤ R ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have q2 : 1 ≤ t ^ (-(1 / 2) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)
  have q3 : 0 ≤ t ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg ht.1.le _
  have q4 : A * ℓ ≤ (A + 1) * ℓ := by gcongr; linarith
  have q5 : ℓ ≤ (A + 1) * ℓ := le_mul_of_one_le_left hℓ0.le (by linarith)
  have q6 : 0 < A * ℓ := by positivity
  generalize R ^ (-(5 / 2) : ℝ) = r' at p1 q1 ⊢
  generalize R ^ (-(1 / 2) : ℝ) = r at q1 ⊢
  generalize t ^ (-(1 / 2) : ℝ) = T' at q2 ⊢
  generalize t ^ (-(3 / 4) : ℝ) = T at q3 ⊢
  generalize ‖F‖ = N at hN ⊢
  generalize (A + 1) * ℓ = lam at q4 q5 ⊢
  generalize A * ℓ = x at q4 q6 ⊢
  have hr : 0 ≤ r := p1.trans q1
  have hlam : 0 ≤ lam := q6.le.trans q4
  have s1 : 2 * (2 * (1 + 3 * Cm) * C * r' * N) ≤ 4 * (1 + 3 * Cm) * C * (r * T') * N := by
    have : r' ≤ r * T' := q1.trans (le_mul_of_one_le_right hr q2)
    calc _ = 4 * (1 + 3 * Cm) * C * r' * N := by ring
      _ ≤ _ := by gcongr
  have s2 : 16 * ((Cm * x * (3 * R) * Kw + ℓ * (2 * (1 + 3 * Cm) * CR)) * N) * T
      ≤ 16 * (3 * Cm * R * Kw + 2 * (1 + 3 * Cm) * CR) * lam * T * N := by
    calc _ ≤ 16 * ((Cm * lam * (3 * R) * Kw + lam * (2 * (1 + 3 * Cm) * CR)) * N) * T := by gcongr
      _ = _ := by ring
  have s3 : 2 * (Cm * x * (3 * R) * N * Kz) * T ≤ 2 * (3 * Cm * R * Kz) * lam * T * N := by
    calc _ ≤ 2 * (Cm * lam * (3 * R) * N * Kz) * T := by gcongr
      _ = _ := by ring
  have s4 : 0 ≤ lam * T * N := by positivity
  linarith

end Flow

/-! ### Linearity and support -/

omit [IsManifold (𝓡 3) ∞ M] [IsContMDiffRiemannianBundle (𝓡 3) ∞ E
  (fun x : M => TangentSpace (𝓡 3) x)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [T2Space M] in
theorem pulse_push_linear (c : ℝ) (V V' : E → E) (y : M) :
    push ℓ ρ Φ G (fun z => c • V z + V' z) y = c • push ℓ ρ Φ G V y + push ℓ ρ Φ G V' y := by
  by_cases hy : y ∈ Φ '' ball 0 ρ
  · set z := Function.invFunOn Φ (ball 0 ρ) y with hz
    set b : ℝ := ℓ ^ (-(3 / 2) : ℝ) * (dens G z)⁻¹ with hb
    let L : E →L[ℝ] E := mfderiv (𝓡 3) (𝓡 3) Φ z
    have e : ∀ U : E → E, push ℓ ρ Φ G U y = (b • L (U z) : E) := fun U => ite_eq_left hy
    have h1 : b • L (c • V z + V' z) = c • (b • L (V z)) + b • L (V' z) := by
      rw [map_add, map_smul, smul_add, smul_comm]
    exact (e _).trans (h1.trans (congrArg₂ (fun v w : E => c • v + w) (e V).symm (e V').symm))
  · have e : ∀ U : E → E, push ℓ ρ Φ G U y = (0 : E) := fun U => ite_eq_right hy
    have h1 : (0 : E) = c • (0 : E) + 0 := by simp
    exact (e _).trans (h1.trans
      (congrArg₂ (fun v w : E => c • v + w) (e V).symm (e V').symm))

theorem pulse_field_linear (h : IsScaledChart p ℓ ρ A Φ G) (hR : 0 < R) (hρ : 4 * R ≤ ρ)
    {u v : E → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (c : ℝ) :
    pulse_field 𝓜 ℓ ρ Φ G R (c • u + v)
      = c • pulse_field 𝓜 ℓ ρ Φ G R u + pulse_field 𝓜 ℓ ρ Φ G R v := by
  have huv : ContDiff ℝ ∞ (c • u + v) := (Flat.pulse_contDiff_smul contDiff_const hu).add hv
  rw [pulse_field, pulse_field, pulse_field,
    defect_ofField 𝓜 h ((pulse_in_V huv hR).ball hR hρ),
    defect_ofField 𝓜 h ((pulse_in_V hu hR).ball hR hρ),
    defect_ofField 𝓜 h ((pulse_in_V hv hR).ball hR hρ), ← map_smul, ← map_add]
  congr 1
  refine Subtype.ext (funext fun y => ?_)
  change push ℓ ρ Φ G (Flat.pulse_V (c • u + v) 0 R) y = _
  rw [Flat.pulse_V_linear hu hv]
  exact pulse_push_linear c _ _ y

theorem pulse_field_supp (h : IsScaledChart p ℓ ρ A Φ G) (hR : 0 < R) (hρ : 4 * R ≤ ρ)
    {u : E → E} (hu : ContDiff ℝ ∞ u) :
    pulse_field 𝓜 ℓ ρ Φ G R u ∈ 𝓜.suppIn (Φ '' ball 0 (4 * R)) := by
  have hV := pulse_in_V hu hR
  have hT := hV.ball hR hρ
  refine subset_closure ⟨⟨_, defect_push_sol h hT⟩, fun x hx => ?_, (defect_ofField 𝓜 h hT).symm⟩
  exact defect_push_off h hT fun h' => hx (image_mono
    (hV.sub.trans (closedBall_subset_ball (by linarith))) h')

/-! ### The linearized source -/

section Theta

variable {CS : ℝ} {vel : Flat.L2G →L[ℝ] Flat.L6} {S' : ℝ → Flat.Xs univ →L[ℝ] Flat.Xs univ}
  {N' : ℝ → Flat.L2 →L[ℝ] Flat.Xs univ} {K' : ℝ → Flat.L32 →L[ℝ] Flat.Xs univ}
  {Qf : Flat.L2G →L[ℝ] Flat.L2G →L[ℝ] Flat.L32}

omit [IsManifold (𝓡 3) ∞ M] [IsContMDiffRiemannianBundle (𝓡 3) ∞ E
  (fun x : M => TangentSpace (𝓡 3) x)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [T2Space M] [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)] in
/-- The flat source in terms of derivatives. -/
theorem pulse_flat_source {a V : E → E} (x : E) :
    (2 : ℝ) • Flat.source a V (Flat.grad a) (Flat.grad V) x
      = -(fderiv ℝ a x (V x) + fderiv ℝ V x (a x)) := by
  rw [Flat.source, Flat.heatPot_apply_sum (fderiv ℝ a x) (V x),
    Flat.heatPot_apply_sum (fderiv ℝ V x) (a x), ← Finset.sum_add_distrib, smul_smul,
    show (2 : ℝ) * -(1 / 2) = -1 by norm_num, neg_one_smul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => add_comm _ _

/-- The source linearized about `a` on the manifold and in three-space, for smooth sources. -/
theorem pulse_theta_bound (hvel : Flat.IsVelocityMap vel)
    (h' : Flat.IsStokesFlow CS univ vel S' N' K')
    (hQf : ∀ g h, ⇑(Qf g h) =ᵐ[volume] Flat.pathSource vel g h) {CA : ℝ} (hCA : 0 < CA)
    (hP : ∀ f : E → E, ContDiff ℝ ∞ f → HasCompactSupport f →
      Flat.IsHeatPotential CA f (Flat.pulse_pot f)) {R : ℝ} (hR : 1 ≤ R) :
    ∃ CR : ℝ, 0 < CR ∧ ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E),
      IsScaledChart p ℓ ρ A Φ G → ℓ ≤ 1 → 4 * R ≤ ρ → A * ℓ * R ≤ 1 →
      ∀ φ : Flat.pulse_F 0 R, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ (a : E → E) (Θ : 𝓜.V →L[ℝ] Flat.L32)
        (g : Flat.Xs univ), Flat.IsTestField (ball 0 R) a → IsTheta 𝓜 ℓ Φ G a Θ →
        ⇑(g : Flat.L2G) =ᵐ[volume] Flat.grad a →
        ‖Θ (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot φ.1 t))
          - (2 : ℝ) • Qf g (K' t (Flat.pulse_toLp 0 R φ) : Flat.Xs univ)‖
          ≤ CR * ((A + 1) * ℓ) * ‖g‖ * t ^ (-(3 / 4) : ℝ) * ‖Flat.pulse_toLp 0 R φ‖ := by
  obtain ⟨Cm, hCm, hmet⟩ := defect_metric (M := M)
  obtain ⟨C₁, hC₁, hgrad⟩ := Flat.pulse_grad_bound h' hCA
  obtain ⟨K, hK, hsix⟩ := pulse_n_six (F := E) (3 * R)
  have hR0 : 0 < R := by linarith
  obtain ⟨Ks, hKs, hKs0⟩ : ∃ Ks, Ks = pulse_Ks (3 * Cm) ∧ 0 ≤ Ks :=
    ⟨_, rfl, pulse_Ks_nonneg (by positivity)⟩
  have hν := norm_nonneg vel
  refine ⟨Ks * (3 * Cm * R) * (2 * ‖vel‖ * K * ‖vel‖ + 2 * ‖vel‖) * C₁ + 1, by positivity, ?_⟩
  intro p ℓ ρ A Φ G h hℓ hρ hA φ t ht a Θ g ha hΘ hg
  obtain ⟨-, hs⟩ := pulse_size hCm hmet h hℓ hR hρ hA
  have hPφ := hP φ.1 φ.2.1 φ.2.2.1
  have hsm := hPφ.smooth t ht.1.le
  have hV := pulse_in_V hsm hR0
  have hT := hV.ball hR0 hρ
  set V := Flat.pulse_V (Flat.pulse_pot φ.1 t) 0 R with hVd
  set F := Flat.pulse_toLp 0 R φ with hF
  set v := Flat.pulse_cls univ V with hv
  have hvc : ⇑(v : Flat.L2G) =ᵐ[volume] Flat.grad V := Flat.pulse_cls_coe hV.test
  have hvv : ⇑(vel v) =ᵐ[volume] V := hvel.1 _ hV.test _ hvc
  have hau : Flat.IsTestField univ a := Flat.pulse_test_univ ha
  have hga : ⇑(vel g) =ᵐ[volume] a := hvel.1 _ hau _ hg
  obtain ⟨b, hb⟩ := Flat.pulse_exists_L2 ha.smooth.continuous ha.compact
  have hcen : ∀ᵐ x ∂(volume : Measure E), x ∈ ball (0 : E) (2 * R) →
      (v : Flat.L2G) x = (K' t F : Flat.L2G) x ∧ vel v x = vel (K' t F) x :=
    (Flat.pulse_center hCA hvel h' hR0 (subset_univ (closedBall (0 : E) (3 * R)))).1
      φ hPφ t ht v hvc
  -- the field on the manifold seen in the chart
  have hΘ' : ⇑(Θ (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot φ.1 t)))
      =ᵐ[volume] linSource G a (hat ℓ Φ G (push ℓ ρ Φ G V)) := by
    rw [pulse_field, defect_ofField 𝓜 h hT]
    exact hΘ ⟨_, defect_push_sol h hT⟩
  have ha0 : ∀ y ∉ ball (0 : E) R, y ∉ tsupport a := fun y hy h' => hy (ha.support h')
  have hκ0 : 0 ≤ Cm * (A * ℓ) * (3 * R) := mul_nonneg hs.hκ (by linarith)
  have hmain : ‖Θ (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot φ.1 t))
      - (2 : ℝ) • Qf g (K' t F : Flat.Xs univ)‖ ≤ Ks * (Cm * (A * ℓ) * (3 * R))
        * (2 * (‖vel v‖ * ‖b‖) + ‖vel v‖ * ‖(g : Flat.L2G)‖ + ‖vel g‖ * ‖(v : Flat.L2G)‖) := by
    refine pulse_prod_bound (by positivity) _ _ _ _ _ ?_
    filter_upwards [hΘ', hQf g (K' t F : Flat.Xs univ), hcen, hvc, hvv, hga, hg, hb,
      Lp.coeFn_sub (Θ (pulse_field 𝓜 ℓ ρ Φ G R (Flat.pulse_pot φ.1 t)))
        ((2 : ℝ) • Qf g (K' t F : Flat.Xs univ)),
      Lp.coeFn_smul (2 : ℝ) (Qf g (K' t F : Flat.Xs univ))] with y e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    rw [e9, Pi.sub_apply, e1, e10, Pi.smul_apply, e2, e4, e5, e6, e7, e8]
    by_cases hy : y ∈ ball (0 : E) R
    · have hy3 : y ∈ ball (0 : E) (3 * R) := ball_subset_ball (by linarith) hy
      have hyρ := hs.mem hy3
      obtain ⟨f1, f2⟩ := e3 (ball_subset_ball (by linarith) hy)
      have f3 : Flat.pathSource vel g (K' t F : Flat.Xs univ) y
          = Flat.source a V (Flat.grad a) (Flat.grad V) y := by
        simp only [Flat.pathSource, Flat.source]
        rw [e6, e7, ← f1, ← f2, e4, e5]
      have hhat : ∀ z ∈ ball (0 : E) ρ, hat ℓ Φ G (push ℓ ρ Φ G V) z = V z := fun z hz =>
        defect_hat_push h hT hz
      have f4 : (WithLp.toLp 2 fun i => fderiv ℝ (fun z => ⟪a z,
          hat ℓ Φ G (push ℓ ρ Φ G V) z⟫_ℝ) y (Flat.ee i) : E)
          = Flat.heatPot_gradS (fun z => ⟪a z, V z⟫_ℝ) y := by
        have : (fun z => ⟪a z, hat ℓ Φ G (push ℓ ρ Φ G V) z⟫_ℝ) =ᶠ[𝓝 y] fun z => ⟪a z, V z⟫_ℝ := by
          filter_upwards [isOpen_ball.mem_nhds hyρ] with z hz
          rw [hhat z hz]
        rw [this.fderiv_eq]
        rfl
      have f5 := pulse_adv_eq ha.smooth hV.test.smooth y
      have f6 := pulse_source_point hs ha.smooth hV.test.smooth hy3
      rw [f3, pulse_flat_source, ← f5, linSource, f4, hhat y hyρ,
        defect_chartCurl_congr hhat hyρ, hKs]
      have f7 : -((dens G y)⁻¹ • (cross (chartCurl G a y) (V y) + cross (chartCurl G V y) (a y)))
          - Flat.heatPot_gradS (fun z => ⟪a z, V z⟫_ℝ) y
          - -(cross (Flat.curl a y) (V y) + cross (Flat.curl V y) (a y)
            + Flat.heatPot_gradS (fun z => ⟪a z, V z⟫_ℝ) y)
          = -((dens G y)⁻¹ • (cross (Flat.curl (fun z => mat G z (a z)) y) (V y)
            + cross (Flat.curl (fun z => mat G z (V z)) y) (a y))
            - (cross (Flat.curl a y) (V y) + cross (Flat.curl V y) (a y))) := by
        simp only [chartCurl]
        abel
      rw [f7, norm_neg]
      exact f6.trans_eq (by ring)
    · have g1 := ha0 y hy
      have g2 : a y = 0 := image_eq_zero_of_notMem_tsupport g1
      have g3 : Flat.grad a y = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
        g1 (Flat.pulse_grad_support a h')
      have g4 : (WithLp.toLp 2 fun i => fderiv ℝ (fun z => ⟪a z,
          hat ℓ Φ G (push ℓ ρ Φ G V) z⟫_ℝ) y (Flat.ee i) : E) = 0 := by
        have : (fun z => ⟪a z, hat ℓ Φ G (push ℓ ρ Φ G V) z⟫_ℝ) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds g1] with z hz
          rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_left]
        rw [this.fderiv_eq]
        ext i; simp
      have g5 : linSource G a (hat ℓ Φ G (push ℓ ρ Φ G V)) y = 0 := by
        rw [linSource, g4, defect_chartCurl_zero g1, g2, defect_cross_eq, defect_cross_eq]
        simp
      have g6 : Flat.pathSource vel g (K' t F : Flat.Xs univ) y = 0 := by
        simp only [Flat.pathSource, Flat.source]
        rw [e6, e7, g2, g3]
        simp
      rw [g5, g6, smul_zero, sub_zero, norm_zero, g2, g3]
      simp
  -- the norms
  have n1 : ‖v‖ ≤ C₁ * t ^ (-(3 / 4) : ℝ) * ‖F‖ := hgrad R hR φ hPφ t ht
  have n2 : ‖vel v‖ ≤ ‖vel‖ * ‖v‖ := vel.le_opNorm _
  have n3 : ‖vel g‖ ≤ ‖vel‖ * ‖g‖ := vel.le_opNorm _
  have n4 : ‖b‖ ≤ K * ‖vel g‖ := by
    rw [pulse_norm_eq_n (r := 3 * R) hb fun y hy => image_eq_zero_of_notMem_tsupport
      (ha0 y fun h' => hy (ball_subset_ball (by linarith) h'))]
    exact hsix (vel g) a ha.smooth.continuous hga
  have m1 : ‖(g : Flat.L2G)‖ = ‖g‖ := rfl
  have m2 : ‖(v : Flat.L2G)‖ = ‖v‖ := rfl
  rw [m1, m2] at hmain
  refine hmain.trans ?_
  have hA0 := h.const_pos
  have hℓ0 := h.scale_pos
  have q4 : A * ℓ ≤ (A + 1) * ℓ := by gcongr; linarith
  have q6 : 0 < A * ℓ := by positivity
  have q7 : 0 ≤ t ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg ht.1.le _
  have hg0 := norm_nonneg g
  have hF0 := norm_nonneg F
  have hv0 := norm_nonneg v
  have n5 : 2 * (‖vel v‖ * ‖b‖) + ‖vel v‖ * ‖g‖ + ‖vel g‖ * ‖v‖
      ≤ (2 * ‖vel‖ * K * ‖vel‖ + 2 * ‖vel‖) * ‖v‖ * ‖g‖ := by
    calc _ ≤ 2 * ((‖vel‖ * ‖v‖) * (K * (‖vel‖ * ‖g‖))) + (‖vel‖ * ‖v‖) * ‖g‖
          + (‖vel‖ * ‖g‖) * ‖v‖ := by
          gcongr
          exact n4.trans (by gcongr)
      _ = _ := by ring
  generalize (A + 1) * ℓ = lam at q4 ⊢
  generalize A * ℓ = x at q4 q6 ⊢
  generalize t ^ (-(3 / 4) : ℝ) = T at n1 q7 ⊢
  have hlam : 0 ≤ lam := q6.le.trans q4
  calc _ ≤ Ks * (Cm * lam * (3 * R)) * ((2 * ‖vel‖ * K * ‖vel‖ + 2 * ‖vel‖)
        * (C₁ * T * ‖F‖) * ‖g‖) := by
        refine mul_le_mul (by gcongr) (n5.trans (by gcongr)) (by positivity) (by positivity)
    _ = Ks * (3 * Cm * R) * (2 * ‖vel‖ * K * ‖vel‖ + 2 * ‖vel‖) * C₁
        * (lam * ‖g‖ * T * ‖F‖) := by ring
    _ ≤ (Ks * (3 * Cm * R) * (2 * ‖vel‖ * K * ‖vel‖ + 2 * ‖vel‖) * C₁ + 1)
        * (lam * ‖g‖ * T * ‖F‖) := by gcongr; linarith
    _ = _ := by ring

end Theta

end ClosedNS
