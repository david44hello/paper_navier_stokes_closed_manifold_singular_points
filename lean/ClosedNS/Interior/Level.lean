-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Interior.Source
public import ClosedNS.Interior.Motion

/-!
# The two levels of the energy estimates

First the two-form of the velocity, then its codifferential, each on a smaller neighborhood.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {q : M} {ℓ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E} {V O : Set M}
  {c₀ c₁ c₂ c₃ c₄ χ : M → ℝ} {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-! ### Weighted integrals and integrals over an open set -/

theorem interior_local (hχ : interior_Cut V χ) (hO : IsOpen O) (hVO : V ⊆ O) {v : VF M}
    (hv : IsSmooth v) {H : ℝ} (hH : 0 ≤ H)
    (h : ∫⁻ x in O, (nablaSq v x + ‖v x‖ₑ ^ 2) ∂(vol M) ≤ ENNReal.ofReal H) :
    interior_R χ v ≤ 2 * H ∧ interior_L χ v ≤ H := by
  have hsq : ∀ x, χ x ^ 2 ≤ 1 := fun x => pow_le_one₀ (hχ.range x).1 (hχ.range x).2
  have hoff : ∀ x, x ∉ O → χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h1 => hx (hVO (hχ.supp h1))
  constructor
  · refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [interior_R, ofReal_integral_eq_lintegral_ofReal
      (volume_integrable (interior_R_cont hχ.smooth hv))
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (regular_two_nonneg _))]
    calc _ ≤ ∫⁻ x, O.indicator (fun x => 2 * (nablaSq v x + ‖v x‖ₑ ^ 2)) x ∂(vol M) := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ O
          · rw [indicator_of_mem hx]
            refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (regular_two_nonneg _)
              (hsq x))).trans ((interior_two_nabla v x).trans ?_)
            gcongr
            exact le_self_add
          · simp [hoff x hx]
      _ = 2 * ∫⁻ x in O, (nablaSq v x + ‖v x‖ₑ ^ 2) ∂(vol M) := by
          rw [lintegral_indicator hO.measurableSet, lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * ENNReal.ofReal H := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  · refine (ENNReal.ofReal_le_ofReal_iff hH).1 ?_
    rw [interior_L, ofReal_integral_eq_lintegral_ofReal
      (volume_integrable (interior_L_cont hχ.smooth hv)) (ae_of_all _ fun x => by positivity)]
    calc _ ≤ ∫⁻ x, O.indicator (fun x => nablaSq v x + ‖v x‖ₑ ^ 2) x ∂(vol M) := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ O
          · rw [indicator_of_mem hx, levelChart_enormSq]
            exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _)
              (hsq x))).trans le_add_self
          · simp [hoff x hx]
      _ = ∫⁻ x in O, (nablaSq v x + ‖v x‖ₑ ^ 2) ∂(vol M) := lintegral_indicator hO.measurableSet _
      _ ≤ _ := h

theorem interior_L_le_l2 (hχ : interior_Cut V χ) {v : VF M} (hv : IsSmooth v) :
    interior_L χ v ≤ l2In v v := by
  refine integral_mono (volume_integrable (interior_L_cont hχ.smooth hv))
    (regular_inner_int hv hv) fun x => ?_
  simp only [real_inner_self_eq_norm_sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ.range x).1 (hχ.range x).2)

/-! ### The first level -/

/-- The transport term at the first level. -/
theorem interior_static_one (h : IsScaledChart q ℓ 8 A Φ G) (hsmall : A * ℓ * 8 ≤ 1 / 100)
    (hV : V ⊆ Φ '' ball 0 1) (h01 : interior_Pair V c₀ c₁) (h12 : interior_Pair V c₁ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Sol M) (H U : ℝ), 0 ≤ H → interior_R c₁ v.1 ≤ 2 * H →
      interior_L c₀ v.1 ≤ H → interior_L c₀ v.1 ≤ U →
      interior_L c₂ (fun x => rot v.1 x (v.1 x)) ≤ C * √(interior_R c₂ v.1 + U)
        * (√(interior_L c₂ (codiff (rot v.1))) + √H) * interior_six ℓ Φ G c₁ v.1 ^ 2 := by
  obtain ⟨C₁, hC₁, b1⟩ := interior_L_le h hV h12.inner
  obtain ⟨C₂, hC₂, b2⟩ := interior_transport_zero h hV h12
  obtain ⟨C₃, hC₃, b3⟩ := interior_N_one_le h hV h12
  obtain ⟨C₄, hC₄, b4⟩ := interior_N_zero_le h hV h01
  obtain ⟨C₅, hC₅, b5⟩ := interior_N_one_le h hV h01
  obtain ⟨C₆, hC₆, b6⟩ := interior_N_two_le h hsmall hV h12
  refine ⟨C₁ * C₂ * (C₃ + C₄) * (C₆ + C₆ * (1 + 2 * C₅) + 2 * C₅), by positivity,
    fun v H U hH hR h0H h0U => ?_⟩
  have hv := v.2.1
  have l1 := h01.L_le hv
  have l2 := h12.L_le hv
  have hE := interior_R_nonneg c₂ v.1
  have hL1 := interior_L_nonneg c₁ v.1
  set P := √(interior_R c₂ v.1 + U) with hP
  set Y := √(interior_L c₂ (codiff (rot v.1))) with hY
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hH0 : 0 ≤ √H := Real.sqrt_nonneg _
  have e3 : interior_N ℓ Φ G 1 c₂ v.1 ≤ C₃ * P :=
    (b3 v).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hC₃.le)
  have e4 : interior_N ℓ Φ G 0 c₁ v.1 ≤ C₄ * P :=
    (b4 v.1 hv).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hC₄.le)
  have e5 : interior_N ℓ Φ G 1 c₁ v.1 ≤ 2 * C₅ * √H := by
    refine (b5 v).trans ?_
    have h1 : √(interior_R c₁ v.1 + interior_L c₀ v.1) ≤ 2 * √H := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hH]
      linarith
    calc _ ≤ C₅ * (2 * √H) := mul_le_mul_of_nonneg_left h1 hC₅.le
      _ = _ := by ring
  have e6 : interior_N ℓ Φ G 2 c₂ v.1 ≤ C₆ * (Y + √H + 2 * C₅ * √H) := by
    refine (b6 v).trans (mul_le_mul_of_nonneg_left ?_ hC₆.le)
    have h1 : √(interior_L c₂ v.1) ≤ √H := Real.sqrt_le_sqrt (by linarith)
    linarith
  have e7 : interior_N ℓ Φ G 1 c₂ v.1 + interior_N ℓ Φ G 0 c₁ v.1 ≤ (C₃ + C₄) * P := by linarith
  have e8 : interior_N ℓ Φ G 2 c₂ v.1 + interior_N ℓ Φ G 1 c₁ v.1
      ≤ (C₆ + C₆ * (1 + 2 * C₅) + 2 * C₅) * (Y + √H) := by
    have h1 : 0 ≤ C₆ * (1 + 2 * C₅) * Y := by positivity
    have h2 : 0 ≤ C₅ * Y := by positivity
    have h3 : 0 ≤ C₆ * √H := by positivity
    linarith
  have n1 := interior_N_nonneg (ℓ := ℓ) (Φ := Φ) (G := G) 2 c₂ v.1
  have n2 := interior_N_nonneg (ℓ := ℓ) (Φ := Φ) (G := G) 1 c₁ v.1
  have n3 : 0 ≤ (C₃ + C₄) * P := by positivity
  have e9 := mul_le_mul e7 e8 (add_nonneg n1 n2) n3
  refine (b1 _ (rot_smooth hv v.1 hv)).trans ?_
  calc _ ≤ C₁ * (C₂ * (((C₃ + C₄) * P)
        * ((C₆ + C₆ * (1 + 2 * C₅) + 2 * C₅) * (Y + √H))) * interior_six ℓ Φ G c₁ v.1 ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((b2 v.1 hv).trans ?_) hC₁.le
        gcongr
    _ = _ := by ring

/-- The powers of the distance to the final time at the first level. -/
theorem interior_power {s D κ τ : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D) (hτ : 0 < τ)
    (h : s ^ 6 ≤ D * τ ^ (-(3 / 2) + 6 * κ)) : s ^ 4 ≤ D ^ (2 / 3 : ℝ) * τ ^ (4 * κ - 1) := by
  have h1 := Real.rpow_le_rpow (by positivity) h (z := 2 / 3) (by norm_num)
  rw [Real.mul_rpow hD (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hs] at h1
  have e1 : ((6 : ℕ) : ℝ) * (2 / 3) = ((4 : ℕ) : ℝ) := by norm_num
  have e2 : (-(3 / 2) + 6 * κ) * (2 / 3) = 4 * κ - 1 := by ring
  rwa [e1, e2, Real.rpow_natCast] at h1

variable {T κ B : ℝ} {u : ℝ → VF M} {p : ℝ → M → ℝ}

/-- The first level: the two-form is bounded in `L²` and its codifferential is square integrable
in time and space. -/
theorem interior_level_one (hc : SmoothEndo c) (hκ : 0 < κ) (hcl : IsClassical c T u p)
    (hO : IsOpen O) (hB : 0 ≤ B)
    (hloc : ∀ t ∈ Ico 0 T, ∫⁻ x in O, (nablaSq (u t) x + ‖u t x‖ₑ ^ 2) ∂(vol M)
      ≤ ENNReal.ofReal (B * (T - t) ^ (-(1 / 2) + 2 * κ)))
    (hloc6 : ∀ t ∈ Ico 0 T, ∫⁻ x in O, ‖u t x‖ₑ ^ 6 ∂(vol M)
      ≤ ENNReal.ofReal (B * (T - t) ^ (-(3 / 2) + 6 * κ)))
    (h : IsScaledChart q ℓ 8 A Φ G) (hsmall : A * ℓ * 8 ≤ 1 / 100) (hV : V ⊆ Φ '' ball 0 1)
    (hVO : V ⊆ O) (h01 : interior_Pair V c₀ c₁) (h12 : interior_Pair V c₁ c₂) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ t ∈ Ico 0 T, interior_R c₂ (u t) ≤ K) ∧
      interior_Prim T (fun t => interior_L c₂ (codiff (rot (u t)))) K := by
  obtain ⟨U, hU, hen⟩ := interior_energy hc hcl
  obtain ⟨C₁, hC₁, b1⟩ := interior_static_one h hsmall hV h01 h12
  obtain ⟨C₂, hC₂, b2⟩ := interior_F_L hc h12.inner
  obtain ⟨C₃, hC₃, b3⟩ := interior_six_pow h hV h01.inner hO hVO
  obtain ⟨C₄, e', hC₄, b4⟩ := interior_motion_one hc hcl h12
  set D := (C₃ * B) ^ (2 / 3 : ℝ) with hD
  have hD0 : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  set A₁ := (12 * C₁) ^ 2 * D with hA₁
  set A₃ := (1 / 2 + 4 * C₂ + 2 * C₄) * B with hA₃
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₃0 : 0 ≤ A₃ := by positivity
  have hτ : ∀ t ∈ Ico 0 T, 0 < T - t := fun t ht => by linarith [ht.2]
  have hpow : ∀ t ∈ Ico 0 T, ∀ s : ℝ, 0 ≤ (T - t) ^ s := fun t ht s =>
    Real.rpow_nonneg (hτ t ht).le s
  have hsol : ∀ t ∈ Ico 0 T, u t ∈ Sol M := fun t ht => ⟨hcl.smooth_u.slice ht, hcl.div_free t ht⟩
  have hjj := regular_joint_codiff hcl.smooth_u hcl.div_free
  have hχj : JointSmoothFun (Ico 0 T) fun (_ : ℝ) x => c₂ x :=
    (h12.inner.smooth.comp contMDiff_snd).contMDiffOn
  have hcont : ContinuousOn (fun t => interior_L c₂ (codiff (rot (u t)))) (Ico 0 T) := by
    have h1 := regular_l2In_cont (hχj.smul hjj) (hχj.smul hjj)
    simpa only [interior_L_eq] using h1
  have key : ∀ t ∈ Ico 0 T, e' t + 1 / 2 * interior_L c₂ (codiff (rot (u t)))
      ≤ A₁ * (T - t) ^ (4 * κ - 1) * interior_R c₂ (u t)
        + (A₁ * U * (T - t) ^ (4 * κ - 1) + A₃ * (T - t) ^ (1 / 2 + 2 * κ - 1)) := by
    intro t ht
    have hut := hcl.smooth_u.slice ht
    have hexp : (T - t) ^ (-(1 / 2) + 2 * κ) = (T - t) ^ (1 / 2 + 2 * κ - 1) := by
      congr 1
      ring
    set H := B * (T - t) ^ (1 / 2 + 2 * κ - 1) with hH
    have hH0 : 0 ≤ H := mul_nonneg hB (hpow t ht _)
    have hl := hloc t ht
    rw [hexp] at hl
    obtain ⟨l1, -⟩ := interior_local h01.inner hO hVO hut hH0 hl
    obtain ⟨-, l2⟩ := interior_local h01.outer hO hVO hut hH0 hl
    obtain ⟨-, l3⟩ := interior_local h12.inner hO hVO hut hH0 hl
    have l4 := (interior_L_le_l2 h01.outer hut).trans (hen t ht)
    have e1 := b1 ⟨u t, hsol t ht⟩ H U hH0 l1 l2 l4
    have e2 := b2 (u t) hut
    have e3 := b3 (u t) hut _ (mul_nonneg hB (hpow t ht _)) (hloc6 t ht)
    rw [← mul_assoc] at e3
    have e4 := interior_power (interior_six_nonneg _ _) (by positivity) (hτ t ht) e3
    have e5 := (b4 t ht).2
    simp only at e1
    set s := interior_six ℓ Φ G c₁ (u t) with hs
    set R := interior_R c₂ (u t) with hR
    set Y := interior_L c₂ (codiff (rot (u t))) with hY
    have hR0 : 0 ≤ R := interior_R_nonneg _ _
    have hY0 : 0 ≤ Y := interior_L_nonneg _ _
    have f1 := Real.sq_sqrt (add_nonneg hR0 hU)
    have f2 := Real.sq_sqrt hY0
    have f3 := Real.sq_sqrt hH0
    have f4 : 12 * (C₁ * √(R + U) * (√Y + √H) * s ^ 2)
        ≤ 1 / 2 * (Y + H) + (12 * C₁) ^ 2 * (R + U) * s ^ 4 := by
      have g1 : (12 * C₁) ^ 2 * (R + U) * s ^ 4 = (12 * C₁ * √(R + U) * s ^ 2) ^ 2 := by
        rw [show (12 * C₁ * √(R + U) * s ^ 2) ^ 2
          = (12 * C₁) ^ 2 * √(R + U) ^ 2 * s ^ 4 by ring, f1]
      rw [g1]
      nlinarith [sq_nonneg (√Y + √H - 2 * (12 * C₁ * √(R + U) * s ^ 2)), sq_nonneg (√Y - √H)]
    have f5 : (12 * C₁) ^ 2 * (R + U) * s ^ 4 ≤ A₁ * (T - t) ^ (4 * κ - 1) * (R + U) := by
      rw [hA₁]
      calc _ ≤ (12 * C₁) ^ 2 * (R + U) * (D * (T - t) ^ (4 * κ - 1)) := by
            refine mul_le_mul_of_nonneg_left e4 (by positivity)
        _ = _ := by ring
    have f6 : C₂ * interior_L c₂ (u t) ≤ C₂ * H := mul_le_mul_of_nonneg_left l3 hC₂.le
    have f7 : C₄ * interior_R c₁ (u t) ≤ C₄ * (2 * H) := mul_le_mul_of_nonneg_left l1 hC₄.le
    have f8 : A₃ * (T - t) ^ (1 / 2 + 2 * κ - 1) = (1 / 2 + 4 * C₂ + 2 * C₄) * H := by
      rw [hA₃, hH]
      ring
    rw [f8]
    linarith
  obtain ⟨K, hK, r1, r2⟩ := interior_gronwall (fun t ht => (b4 t ht).1)
    (fun t _ => interior_R_nonneg c₂ (u t)) (hcont.const_smul (1 / 2 : ℝ))
    (fun t _ => mul_nonneg (by norm_num) (interior_L_nonneg _ _))
    (interior_prim_mul hA₁0 (interior_prim_rpow (T := T) (s := 4 * κ) (by positivity)))
    (fun t ht => mul_nonneg hA₁0 (hpow t ht _))
    (interior_prim_add
      (interior_prim_mul (mul_nonneg hA₁0 hU)
        (interior_prim_rpow (T := T) (s := 4 * κ) (by positivity)))
      (interior_prim_mul hA₃0 (interior_prim_rpow (T := T) (s := 1 / 2 + 2 * κ) (by positivity))))
    (fun t ht => add_nonneg (mul_nonneg (mul_nonneg hA₁0 hU) (hpow t ht _))
      (mul_nonneg hA₃0 (hpow t ht _))) key
  refine ⟨2 * K, by positivity, fun t ht => (r1 t ht).trans (by linarith), ?_⟩
  have r3 := interior_prim_mul (c := 2) (by norm_num) r2
  have r4 : (fun t => 2 * ((1 / 2 : ℝ) • fun t => interior_L c₂ (codiff (rot (u t)))) t)
      = fun t => interior_L c₂ (codiff (rot (u t))) := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rwa [r4] at r3

/-! ### The second level -/

theorem interior_alg_sq {r : ℝ} (hr : 0 ≤ r) : (1 + √r) ^ 2 ≤ 2 * (1 + r) := by
  nlinarith [Real.sq_sqrt hr, sq_nonneg (1 - √r)]

theorem interior_alg_one {r : ℝ} (hr : 0 ≤ r) : 1 + √r ≤ 2 * (1 + r) := by
  nlinarith [Real.sq_sqrt hr, sq_nonneg (1 - √r), Real.sqrt_nonneg r]

theorem interior_alg_low {F F' k a t n m : ℝ} (hF : 0 < F) (hF' : 0 < F') (hk : 0 ≤ k)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hm : m ≤ k) {l : ℝ} (hl : l ≤ a) (h : n ≤ F * (t + m + l)) :
    n ≤ (F + F') * (1 + k + a) * (1 + t) := by
  have h1 : F * (t + m + l) ≤ F * (t + k + a) := by gcongr
  have h2 : t + k + a ≤ (1 + k + a) * (1 + t) := by
    nlinarith [mul_nonneg hk ht, mul_nonneg ha ht]
  calc n ≤ F * (t + k + a) := h.trans h1
    _ ≤ (F + F') * ((1 + k + a) * (1 + t)) :=
        mul_le_mul (by linarith) h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- The norms of `v` at the second level. -/
theorem interior_static_low (h : IsScaledChart q ℓ 8 A Φ G)
    (hsmall : A * ℓ * 8 ≤ 1 / 100) (hV : V ⊆ Φ '' ball 0 1) (h12 : interior_Pair V c₁ c₂)
    (h23 : interior_Pair V c₂ c₃) (h34 : interior_Pair V c₃ c₄) (K : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ v : Sol M, interior_R c₂ v.1 ≤ K → interior_L c₁ v.1 ≤ K →
      (interior_N ℓ Φ G 1 c₂ v.1 ≤ a ∧ interior_N ℓ Φ G 1 c₃ v.1 ≤ a ∧
        interior_N ℓ Φ G 1 c₄ v.1 ≤ a) ∧
      interior_N ℓ Φ G 2 c₃ v.1 ≤ b * (1 + √(interior_L c₃ (codiff (rot v.1)))) ∧
      interior_N ℓ Φ G 2 c₄ v.1 ≤ b * (1 + √(interior_L c₄ (codiff (rot v.1)))) := by
  obtain ⟨D₂, hD₂, n2⟩ := interior_N_one_le h hV h12
  obtain ⟨D₃, hD₃, n3⟩ := interior_N_one_le h hV h23
  obtain ⟨D₄, hD₄, n4⟩ := interior_N_one_le h hV h34
  obtain ⟨F₃, hF₃, m3⟩ := interior_N_two_le h hsmall hV h23
  obtain ⟨F₄, hF₄, m4⟩ := interior_N_two_le h hsmall hV h34
  obtain ⟨a, ha⟩ : ∃ a, a = (D₂ + D₃ + D₄) * √(2 * K) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  refine ⟨a, (F₃ + F₄) * (1 + √K + a), ha0, by positivity, fun v hR hL => ?_⟩
  have hv := v.2.1
  have hR3 := h23.R_le hv
  have hR4 := h34.R_le hv
  have hL2 := h12.L_le hv
  have hL3 := h23.L_le hv
  have hL4 := h34.L_le hv
  have hq0 : 0 ≤ √(2 * K) := Real.sqrt_nonneg _
  have low : ∀ {D n r : ℝ}, 0 < D → D ≤ D₂ + D₃ + D₄ → r ≤ 2 * K → n ≤ D * √r → n ≤ a := by
    intro D n r hD hD' hr hn
    rw [ha]
    exact hn.trans (mul_le_mul hD' (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _) (by positivity))
  have o2 := low hD₂ (by linarith) (by linarith) (n2 v)
  have o3 := low hD₃ (by linarith) (by linarith) (n3 v)
  have o4 := low hD₄ (by linarith) (by linarith) (n4 v)
  refine ⟨⟨o2, o3, o4⟩, ?_, ?_⟩
  · exact interior_alg_low hF₃ hF₄ (Real.sqrt_nonneg _) ha0 (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (by linarith)) o2 (m3 v)
  · rw [add_comm F₃ F₄]
    exact interior_alg_low hF₄ hF₃ (Real.sqrt_nonneg _) ha0 (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (by linarith)) o3 (m4 v)

theorem interior_alg_transport {Q L J a b e y z n m r : ℝ} (hQ : 0 < Q) (hL : 0 < L) (hJ : 0 < J)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hy : 0 ≤ y) (hz : 0 ≤ z) (hn0 : 0 ≤ n)
    (hn : n ≤ J * (b * (1 + √y) * (b * (1 + √z) + a))) (hm : m ≤ e * (b * (1 + √y) + a))
    (hr : r ≤ Q * (n ^ 2 + L * m)) :
    r ≤ Q * (16 * (J * b * (b + a)) ^ 2 + 2 * L * e * (b + a)) * ((1 + y) * (1 + z)) := by
  have sy := Real.sqrt_nonneg y
  have sz := Real.sqrt_nonneg z
  have h1 : n ≤ J * b * (b + a) * ((1 + √y) * (1 + √z)) := by
    refine hn.trans ?_
    have h2 : b * (1 + √z) + a ≤ (b + a) * (1 + √z) := by nlinarith [mul_nonneg ha sz]
    calc _ ≤ J * (b * (1 + √y) * ((b + a) * (1 + √z))) := by gcongr
      _ = _ := by ring
  have h3 : n ^ 2 ≤ 16 * (J * b * (b + a)) ^ 2 * ((1 + y) * (1 + z)) := by
    have h4 := pow_le_pow_left₀ hn0 h1 2
    have h5 := mul_le_mul (interior_alg_sq hy) (interior_alg_sq hz) (sq_nonneg _) (by positivity)
    have h6 : 0 ≤ (J * b * (b + a)) ^ 2 * ((1 + y) * (1 + z)) := by positivity
    calc n ^ 2 ≤ (J * b * (b + a)) ^ 2 * ((1 + √y) ^ 2 * (1 + √z) ^ 2) := by
          refine h4.trans (le_of_eq ?_)
          ring
      _ ≤ (J * b * (b + a)) ^ 2 * (2 * (1 + y) * (2 * (1 + z))) :=
          mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _ = 4 * ((J * b * (b + a)) ^ 2 * ((1 + y) * (1 + z))) := by ring
      _ ≤ 16 * ((J * b * (b + a)) ^ 2 * ((1 + y) * (1 + z))) := by linarith
      _ = _ := by ring
  have h7 : m ≤ 2 * e * (b + a) * ((1 + y) * (1 + z)) := by
    have h8 : b * (1 + √y) + a ≤ (b + a) * (1 + √y) := by nlinarith [mul_nonneg ha sy]
    have h9 : 1 + √y ≤ 2 * ((1 + y) * (1 + z)) := by
      nlinarith [interior_alg_one hy, mul_nonneg hy hz]
    calc m ≤ e * ((b + a) * (2 * ((1 + y) * (1 + z)))) := by
          refine hm.trans (mul_le_mul_of_nonneg_left (h8.trans ?_) he)
          gcongr
      _ = _ := by ring
  calc r ≤ Q * (16 * (J * b * (b + a)) ^ 2 * ((1 + y) * (1 + z))
        + L * (2 * e * (b + a) * ((1 + y) * (1 + z)))) := by
        refine hr.trans ?_
        gcongr
    _ = _ := by ring

/-- The transport term at the second level. -/
theorem interior_static_transport (h : IsScaledChart q ℓ 8 A Φ G) (hV : V ⊆ Φ '' ball 0 1)
    (h23 : interior_Pair V c₂ c₃) (h34 : interior_Pair V c₃ c₄) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : ∃ X : ℝ, 0 ≤ X ∧ ∀ (v : VF M) (y z : ℝ), IsSmooth v → 0 ≤ y → 0 ≤ z →
      interior_N ℓ Φ G 1 c₂ v ≤ a → interior_N ℓ Φ G 1 c₃ v ≤ a →
      interior_N ℓ Φ G 2 c₃ v ≤ b * (1 + √y) → interior_N ℓ Φ G 2 c₄ v ≤ b * (1 + √z) →
      interior_R c₄ (fun x => rot v x (v x)) ≤ X * ((1 + y) * (1 + z)) := by
  obtain ⟨S, hS, s2⟩ := interior_six_le h hV h23.outer
  obtain ⟨J₁, hJ₁, t1⟩ := interior_transport_one h hV h34
  obtain ⟨J₀, hJ₀, t0⟩ := interior_transport_zero h hV h23
  obtain ⟨L₃, hL₃, l3⟩ := interior_L_le h hV h34.outer
  obtain ⟨Q, hQ, r4⟩ := interior_R_le h hV h34
  refine ⟨Q * (16 * (J₁ * b * (b + a)) ^ 2 + 2 * L₃ * (J₀ * (a + a) * (S * a) ^ 2) * (b + a)),
    by positivity, fun v y z hv hy hz o2 o3 w3 w4 => ?_⟩
  have hvc := rot_smooth hv v hv
  have nn := fun (m : ℕ) (χ : M → ℝ) (X : VF M) =>
    interior_N_nonneg (ℓ := ℓ) (Φ := Φ) (G := G) m χ X
  have p2 : interior_N ℓ Φ G 0 c₂ v ≤ a :=
    (interior_N_mono h hV h23.outer zero_le_one hv).trans o2
  have sy := Real.sqrt_nonneg y
  have sz := Real.sqrt_nonneg z
  refine interior_alg_transport hQ hL₃ hJ₁ ha hb (by positivity) hy hz
    (nn 1 c₄ fun x => rot v x (v x))
    (m := interior_N ℓ Φ G 0 c₃ (fun x => rot v x (v x)) ^ 2) ?_ ?_ ?_
  · refine (t1 v hv).trans (mul_le_mul_of_nonneg_left ?_ hJ₁.le)
    exact mul_le_mul w3 (add_le_add w4 o3) (add_nonneg (nn _ _ _) (nn _ _ _)) (by positivity)
  · refine (t0 v hv).trans ?_
    have h2 : interior_six ℓ Φ G c₂ v ≤ S * a :=
      (s2 v hv).trans (mul_le_mul_of_nonneg_left o2 hS.le)
    have h3 := pow_le_pow_left₀ (interior_six_nonneg _ _) h2 2
    have h5 := mul_le_mul (add_le_add o3 p2) (add_le_add w3 o2)
      (add_nonneg (nn _ _ _) (nn _ _ _)) (add_nonneg ha ha)
    calc _ ≤ J₀ * ((a + a) * (b * (1 + √y) + a)) * (S * a) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h5 hJ₀.le) h3 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  · exact (r4 _ hvc).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (l3 _ hvc)) hQ.le)

/-- The term of order zero at the second level. -/
theorem interior_static_endo (hc : SmoothEndo c) (h : IsScaledChart q ℓ 8 A Φ G)
    (hV : V ⊆ Φ '' ball 0 1) (h34 : interior_Pair V c₃ c₄) (a : ℝ) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ v : VF M, IsSmooth v → interior_N ℓ Φ G 1 c₃ v ≤ a →
      interior_N ℓ Φ G 1 c₄ v ≤ a → interior_R c₄ (fun x => c x (v x)) ≤ X := by
  obtain ⟨L₃, hL₃, l3⟩ := interior_L_le h hV h34.outer
  obtain ⟨Q, hQ, r4⟩ := interior_R_le h hV h34
  obtain ⟨Z₁, hZ₁, z1⟩ := interior_endo_N h hV h34.inner hc 1
  obtain ⟨Z₀, hZ₀, z0⟩ := interior_endo_N h hV h34.outer hc 0
  refine ⟨Q * ((Z₁ * a) ^ 2 + L₃ * (Z₀ * a) ^ 2), by positivity, fun v hv o3 o4 => ?_⟩
  have hcv := hc v hv
  have p3 := (interior_N_mono h hV h34.outer zero_le_one hv).trans o3
  refine (r4 _ hcv).trans ?_
  have h1 := pow_le_pow_left₀ (interior_N_nonneg _ _ _)
    ((z1 v hv).trans (mul_le_mul_of_nonneg_left o4 hZ₁.le)) 2
  have h2 := pow_le_pow_left₀ (interior_N_nonneg _ _ _)
    ((z0 v hv).trans (mul_le_mul_of_nonneg_left p3 hZ₀.le)) 2
  exact mul_le_mul_of_nonneg_left (add_le_add h1 ((l3 _ hcv).trans
    (mul_le_mul_of_nonneg_left h2 hL₃.le))) hQ.le

/-- The estimates at a fixed time at the second level. -/
theorem interior_static_two (hc : SmoothEndo c) (h : IsScaledChart q ℓ 8 A Φ G)
    (hsmall : A * ℓ * 8 ≤ 1 / 100) (hV : V ⊆ Φ '' ball 0 1) (h12 : interior_Pair V c₁ c₂)
    (h23 : interior_Pair V c₂ c₃) (h34 : interior_Pair V c₃ c₄) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Sol M, interior_R c₂ v.1 ≤ K → interior_L c₁ v.1 ≤ K →
      interior_R c₄ (interior_F c v.1) ≤ C * (1 + interior_L c₃ (codiff (rot v.1)))
        * (1 + interior_L c₄ (codiff (rot v.1))) ∧
      interior_N ℓ Φ G 2 c₄ v.1 ≤ C * (1 + interior_L c₄ (codiff (rot v.1))) := by
  obtain ⟨a, b, ha, hb, low⟩ := interior_static_low h hsmall hV h12 h23 h34 K
  obtain ⟨X₁, hX₁, tr⟩ := interior_static_transport h hV h23 h34 ha hb
  obtain ⟨X₂, hX₂, en⟩ := interior_static_endo hc h hV h34 a
  refine ⟨3 * (X₁ + K + X₂) + 2 * b + 1, by positivity, fun v hR hL => ?_⟩
  have hv := v.2.1
  obtain ⟨⟨o2, o3, o4⟩, w3, w4⟩ := low v hR hL
  have hR4 := (h34.R_le hv).trans ((h23.R_le hv).trans hR)
  have hy := interior_L_nonneg c₃ (codiff (rot v.1))
  have hz := interior_L_nonneg c₄ (codiff (rot v.1))
  have g3 := tr v.1 _ _ hv hy hz o2 o3 w3 w4
  have g4 := en v.1 hv o3 o4
  have g5 := interior_F_R hc h34.inner hv
  generalize interior_L c₃ (codiff (rot v.1)) = y at *
  generalize interior_L c₄ (codiff (rot v.1)) = z at *
  have hprod : 1 ≤ (1 + y) * (1 + z) := by nlinarith [mul_nonneg hy hz]
  constructor
  · refine g5.trans ?_
    have h2 : K + X₂ ≤ (K + X₂) * ((1 + y) * (1 + z)) :=
      le_mul_of_one_le_right (by positivity) hprod
    have h3 : 0 ≤ (2 * b + 1) * ((1 + y) * (1 + z)) := by positivity
    rw [mul_assoc]
    linarith
  · refine w4.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (interior_alg_one hz) hb
    have h2 : 0 ≤ (3 * (X₁ + K + X₂) + 1) * (1 + z) := by positivity
    linarith

/-- The second level: the velocity is bounded where the smallest weight is one. -/
theorem interior_level_two (hc : SmoothEndo c) (hcl : IsClassical c T u p)
    (h : IsScaledChart q ℓ 8 A Φ G) (hsmall : A * ℓ * 8 ≤ 1 / 100) (hV : V ⊆ Φ '' ball 0 1)
    (h12 : interior_Pair V c₁ c₂) (h23 : interior_Pair V c₂ c₃) (h34 : interior_Pair V c₃ c₄)
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hR : ∀ t ∈ Ico 0 T, interior_R c₂ (u t) ≤ K₁)
    (hY : interior_Prim T (fun t => interior_L c₂ (codiff (rot (u t)))) K₁) :
    ∃ B' : ℝ, ∀ t ∈ Ico 0 T, ∀ x, c₄ x = 1 → ‖u t x‖ ≤ B' := by
  obtain ⟨U, hU, hen⟩ := interior_energy hc hcl
  obtain ⟨C, hC, st⟩ := interior_static_two hc h hsmall hV h12 h23 h34 (add_nonneg hK₁ hU)
  obtain ⟨C₄, e', hC₄, b4⟩ := interior_motion_two hc hcl h34
  obtain ⟨C₅, hC₅, b5⟩ := interior_sup h hV h34.inner
  have hsol : ∀ t ∈ Ico 0 T, u t ∈ Sol M := fun t ht => ⟨hcl.smooth_u.slice ht, hcl.div_free t ht⟩
  have st' := fun (t : ℝ) (ht : t ∈ Ico 0 T) => st ⟨u t, hsol t ht⟩ ((hR t ht).trans (by linarith))
    (((interior_L_le_l2 h12.outer (hcl.smooth_u.slice ht)).trans (hen t ht)).trans (by linarith))
  have hy0 := fun t => interior_L_nonneg c₂ (codiff (rot (u t)))
  have key : ∀ t ∈ Ico 0 T, e' t + 0 ≤ (4 * C + 4 * C * interior_L c₂ (codiff (rot (u t))))
      * interior_L c₄ (codiff (rot (u t)))
        + (4 * C + (4 * C + C₄) * interior_L c₂ (codiff (rot (u t)))) := by
    intro t ht
    have h1 := (b4 t ht).2
    have h2 := (st' t ht).1
    have hj : IsSmooth (codiff (rot (u t))) := codiff_smooth (rot_smooth (hcl.smooth_u.slice ht))
    have h3 := h23.L_le hj
    have h4 := interior_L_nonneg c₄ (codiff (rot (u t)))
    simp only at h2
    set y := interior_L c₂ (codiff (rot (u t)))
    set y' := interior_L c₃ (codiff (rot (u t)))
    set z := interior_L c₄ (codiff (rot (u t)))
    have h5 : C * (1 + y') * (1 + z) ≤ C * (1 + y) * (1 + z) := by gcongr
    have h6 : C₄ * y' ≤ C₄ * y := mul_le_mul_of_nonneg_left h3 hC₄.le
    linarith
  obtain ⟨K₂, hK₂, r1, -⟩ := interior_gronwall (d := fun _ => 0) (fun t ht => (b4 t ht).1)
    (fun t _ => interior_L_nonneg c₄ (codiff (rot (u t)))) continuousOn_const (fun _ _ => le_rfl)
    (interior_prim_add (interior_prim_const (by positivity))
      (interior_prim_mul (c := 4 * C) (by positivity) hY))
    (fun t _ => add_nonneg (by positivity) (mul_nonneg (by positivity) (hy0 t)))
    (interior_prim_add (interior_prim_const (by positivity))
      (interior_prim_mul (c := 4 * C + C₄) (by positivity) hY))
    (fun t _ => add_nonneg (by positivity) (mul_nonneg (by positivity) (hy0 t))) key
  refine ⟨C₅ * (C * (1 + K₂)), fun t ht x hx => (b5 _ (hcl.smooth_u.slice ht) x hx).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ((st' t ht).2.trans ?_) hC₅.le
  have := r1 t ht
  simp only
  gcongr

end ClosedNS
