-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelChart.Cut
public import ClosedNS.Flat.LocalReg
public import ClosedNS.Flat.Flow.Sobolev

/-!
# The first order system in a chart

In a chart whose metric matrix is close to the identity, the curl and the divergence of a field
that is cut off are controlled by the two-form, the divergence and the length of the field on the
manifold, up to a small multiple of the derivative.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- The two-form, the divergence and the field itself, pointwise. -/
def sobolev_F (u : VF M) (x : M) : ℝ :=
  twoInner (rot u x) (rot u x) + divg u x ^ 2 + ‖u x‖ ^ 2

theorem sobolev_two_nonneg (u : VF M) (x : M) : 0 ≤ twoInner (rot u x) (rot u x) :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)

theorem sobolev_F_nonneg (u : VF M) (x : M) : 0 ≤ sobolev_F u x := by
  have := sobolev_two_nonneg u x
  rw [sobolev_F]
  positivity

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem sobolev_G_bounds (h : IsScaledChart p ℓ ρ A Φ G) {y : E} (hy : y ∈ ball 0 ρ) (w : E) :
    3 / 4 * ‖w‖ ^ 2 ≤ ⟪G y w, w⟫_ℝ ∧ ⟪G y w, w⟫_ℝ ≤ 5 / 4 * ‖w‖ ^ 2 := by
  have h2 : ⟪G y w, w⟫_ℝ = ‖w‖ ^ 2 + ⟪(G y - 1) w, w⟫_ℝ := by
    rw [show (G y - 1) w = G y w - w from rfl, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  have h3 : |⟪(G y - 1) w, w⟫_ℝ| ≤ 1 / 4 * ‖w‖ * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (by
      gcongr
      exact ((G y - 1).le_opNorm w).trans (by gcongr; exact h.small y hy))
  rw [h2]
  constructor <;> nlinarith [(abs_le.1 h3).1, (abs_le.1 h3).2]

/-- The length of the field in the chart and on the manifold. -/
theorem sobolev_hat_le (h : IsScaledChart p ℓ ρ A Φ G) (u : VF M) {y : E} (hy : y ∈ ball 0 ρ) :
    ‖hat ℓ Φ G u y‖ ^ 2 ≤ 6 * ℓ * ‖u (Φ y)‖ ^ 2 ∧
      ‖u (Φ y)‖ ^ 2 ≤ 5 * ℓ⁻¹ * ‖hat ℓ Φ G u y‖ ^ 2 := by
  have hℓ := h.scale_pos
  have hd := (chart_dens h).2 y hy
  obtain ⟨h1, h2⟩ := sobolev_G_bounds h hy (hat ℓ Φ G u y)
  have h4 := chart_norm_sq h u hy
  set w := hat ℓ Φ G u y with hw
  have hd0 : 0 < dens G y := by linarith
  have h5 : ⟪G y w, w⟫_ℝ = ℓ * dens G y ^ 2 * ‖u (Φ y)‖ ^ 2 := by
    rw [h4]
    field_simp
  have h6 : dens G y ^ 2 ≤ 4 := by nlinarith
  have h7 : ℓ * dens G y ^ 2 * ‖u (Φ y)‖ ^ 2 ≤ ℓ * 4 * ‖u (Φ y)‖ ^ 2 := by gcongr
  refine ⟨by nlinarith [mul_nonneg hℓ.le (sq_nonneg ‖u (Φ y)‖)], ?_⟩
  have h8 : (dens G y)⁻¹ ^ 2 ≤ 4 := by
    have h9 : (dens G y)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hd0 (by norm_num)]
      linarith
    have h10 : 0 ≤ (dens G y)⁻¹ := by positivity
    nlinarith
  have h11 : 0 ≤ ⟪G y w, w⟫_ℝ := le_trans (by positivity) h1
  rw [h4]
  calc ℓ⁻¹ * (dens G y)⁻¹ ^ 2 * ⟪G y w, w⟫_ℝ ≤ ℓ⁻¹ * 4 * (5 / 4 * ‖w‖ ^ 2) := by gcongr
    _ = 5 * ℓ⁻¹ * ‖w‖ ^ 2 := by ring

/-- The curl, the divergence and the length in the chart are controlled on the manifold. -/
theorem sobolev_F_lower [T2Space M] (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} (hu : IsSmooth u)
    {y : E} (hy : y ∈ ball 0 ρ) :
    ‖chartCurl G (hat ℓ Φ G u) y‖ ^ 2 + Flat.divg (hat ℓ Φ G u) y ^ 2 + ‖hat ℓ Φ G u y‖ ^ 2
      ≤ (6 * ℓ + 6 * ℓ ^ 3) * sobolev_F u (Φ y) := by
  have hℓ := h.scale_pos
  have hd := (chart_dens h).2 y hy
  have hd0 : 0 < dens G y := by linarith
  have hd4 : dens G y ^ 2 ≤ 4 := by nlinarith
  have h1 := (sobolev_hat_le h u hy).1
  have h2 : Flat.divg (hat ℓ Φ G u) y ^ 2 ≤ 6 * ℓ ^ 3 * divg u (Φ y) ^ 2 := by
    rw [chart_hat_divg h hu hy, mul_pow, mul_pow, chartCalc_scale_sq hℓ]
    have h3 : 0 ≤ ℓ ^ 3 * divg u (Φ y) ^ 2 := by positivity
    nlinarith
  have h3 : ‖chartCurl G (hat ℓ Φ G u) y‖ ^ 2
      ≤ 6 * ℓ ^ 3 * twoInner (rot u (Φ y)) (rot u (Φ y)) := by
    have h4 := chart_twoInner h hu hu hy
    set c := chartCurl G (hat ℓ Φ G u) y with hc
    have h5 := (sobolev_G_bounds h hy c).1
    have h6 : ⟪G y c, c⟫_ℝ
        = dens G y ^ 2 * (ℓ ^ 3 * twoInner (rot u (Φ y)) (rot u (Φ y))) := by
      rw [h4, mat, _root_.smul_apply, real_inner_smul_left]
      field_simp
    have h7 : 0 ≤ ℓ ^ 3 * twoInner (rot u (Φ y)) (rot u (Φ y)) :=
      mul_nonneg (by positivity) (sobolev_two_nonneg u (Φ y))
    nlinarith
  have h4 := sobolev_two_nonneg u (Φ y)
  have h5 : 0 ≤ ℓ ^ 3 * ‖u (Φ y)‖ ^ 2 := by positivity
  have h6 : 0 ≤ ℓ * divg u (Φ y) ^ 2 := by positivity
  have h7 : 0 ≤ ℓ * twoInner (rot u (Φ y)) (rot u (Φ y)) := by positivity
  rw [sobolev_F]
  nlinarith

/-- The constant of `sobolev_point`. -/
def sobolev_K (R R₁ R₂ : ℝ) : ℝ :=
  4 * R ^ 2 + 4 * (‖Flat.heatPot_curlL‖ * (R₁ * 2) + ‖Flat.heatPot_curlL‖ * R₂) ^ 2
    + 2 * (‖Flat.heatPot_divL‖ * R₁) ^ 2 + 1

theorem sobolev_K_pos (R R₁ R₂ : ℝ) : 0 < sobolev_K R R₁ R₂ := by
  rw [sobolev_K]
  positivity

section Point

variable {m Dv Dw : E →L[ℝ] E} {N : E →L[ℝ] E →L[ℝ] E} {dr : E →L[ℝ] ℝ} {t g R R₁ R₂ : ℝ} {v : E}

/-- The product rule for the curl, with the matrix `m` in front of the field. -/
theorem sobolev_curl_split (hDw : Dw = t • Dv + dr.smulRight v) :
    Flat.heatPot_curlL Dw = t • Flat.heatPot_curlL (m ∘L Dv + N.flip v)
      + Flat.heatPot_curlL ((1 - m) ∘L Dw) + Flat.heatPot_curlL (dr.smulRight (m v))
      - Flat.heatPot_curlL ((t • N).flip v) := by
  rw [← map_smul, ← map_add, ← map_add, ← map_sub]
  congr 1
  have h1 : ∀ z : E, (1 : E →L[ℝ] E) z = z := fun _ => rfl
  refine ContinuousLinearMap.ext fun z => ?_
  rw [hDw]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, h1, map_add, map_smul]
  module

theorem sobolev_curl_bound (hDw : Dw = t • Dv + dr.smulRight v) (hm : ‖m - 1‖ ≤ 1)
    (hm' : ‖Flat.heatPot_curlL‖ * (‖m - 1‖ * 3) ≤ 1 / 4) (ht : ‖t‖ ≤ R) (hdr : ‖dr‖ ≤ R₁)
    (hN : ‖t • N‖ ≤ R₂) (hg : ‖Dw‖ ≤ 3 * g) (hg0 : 0 ≤ g) :
    ‖Flat.heatPot_curlL Dw‖ ≤ 1 / 4 * g + (R * ‖Flat.heatPot_curlL (m ∘L Dv + N.flip v)‖
      + (‖Flat.heatPot_curlL‖ * (R₁ * 2) + ‖Flat.heatPot_curlL‖ * R₂) * ‖v‖) := by
  have hR₁ : 0 ≤ R₁ := (norm_nonneg _).trans hdr
  have hmn : ‖m v‖ ≤ 2 * ‖v‖ := by
    have h1 : m v = (m - 1) v + v := by simp
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 := (m - 1).le_of_opNorm_le hm v
    linarith
  have hc1 : ‖Flat.heatPot_curlL ((1 - m) ∘L Dw)‖ ≤ 1 / 4 * g := by
    have h2 := (1 - m).opNorm_comp_le Dw
    rw [norm_sub_rev] at h2
    calc _ ≤ ‖Flat.heatPot_curlL‖ * (‖m - 1‖ * (3 * g)) := by
          refine (Flat.heatPot_curlL.le_opNorm _).trans ?_
          gcongr
          exact h2.trans (by gcongr)
      _ = ‖Flat.heatPot_curlL‖ * (‖m - 1‖ * 3) * g := by ring
      _ ≤ _ := by gcongr
  have hc2 : ‖Flat.heatPot_curlL (dr.smulRight (m v))‖
      ≤ ‖Flat.heatPot_curlL‖ * (R₁ * 2) * ‖v‖ := by
    refine (Flat.heatPot_curlL.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc _ ≤ ‖Flat.heatPot_curlL‖ * (R₁ * (2 * ‖v‖)) := by gcongr
      _ = _ := by ring
  have hc3 : ‖Flat.heatPot_curlL ((t • N).flip v)‖ ≤ ‖Flat.heatPot_curlL‖ * R₂ * ‖v‖ := by
    refine (Flat.heatPot_curlL.le_opNorm _).trans ?_
    rw [mul_assoc]
    gcongr
    refine ((t • N).flip.le_opNorm v).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    gcongr
  have hc4 : ‖t • Flat.heatPot_curlL (m ∘L Dv + N.flip v)‖
      ≤ R * ‖Flat.heatPot_curlL (m ∘L Dv + N.flip v)‖ := by
    rw [norm_smul]
    gcongr
  rw [sobolev_curl_split (m := m) (N := N) hDw]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_add₃_le (a := t • Flat.heatPot_curlL (m ∘L Dv + N.flip v))
    (b := Flat.heatPot_curlL ((1 - m) ∘L Dw)) (c := Flat.heatPot_curlL (dr.smulRight (m v)))
  linarith

theorem sobolev_div_bound (hDw : Dw = t • Dv + dr.smulRight v) (ht : ‖t‖ ≤ R) (hdr : ‖dr‖ ≤ R₁) :
    |Flat.heatPot_divL Dw| ≤ R * |Flat.heatPot_divL Dv| + ‖Flat.heatPot_divL‖ * R₁ * ‖v‖ := by
  rw [hDw, map_add, map_smul, smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    gcongr
    exact ht
  · rw [← Real.norm_eq_abs]
    refine (Flat.heatPot_divL.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, mul_assoc]
    gcongr

/-- The squares of the two bounds. -/
theorem sobolev_squares {a b c d e n B B' : ℝ} (ha : 0 ≤ a)
    (h1 : a ≤ 1 / 4 * g + (R * c + B * n)) (h2 : |b| ≤ R * |d| + B' * n)
    (he : e = 4 * R ^ 2 + 4 * B ^ 2 + 2 * B' ^ 2 + 1) :
    a ^ 2 + b ^ 2 ≤ 1 / 8 * g ^ 2 + e * (c ^ 2 + d ^ 2 + n ^ 2) := by
  have h3 : a ^ 2 ≤ 1 / 8 * g ^ 2 + 4 * (R * c) ^ 2 + 4 * (B * n) ^ 2 := by
    refine (pow_le_pow_left₀ ha h1 2).trans ?_
    nlinarith [sq_nonneg (1 / 4 * g - (R * c + B * n)), sq_nonneg (R * c - B * n)]
  have h4 : b ^ 2 ≤ 2 * (R * |d|) ^ 2 + 2 * (B' * n) ^ 2 := by
    rw [← sq_abs b]
    refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans ?_
    nlinarith [sq_nonneg (R * |d| - B' * n)]
  rw [mul_pow, mul_pow] at h3 h4
  rw [sq_abs] at h4
  have e1 : 0 ≤ (4 * B ^ 2 + 2 * B' ^ 2 + 1) * c ^ 2 := by positivity
  have e2 : 0 ≤ (2 * R ^ 2 + 4 * B ^ 2 + 2 * B' ^ 2 + 1) * d ^ 2 := by positivity
  have e3 : 0 ≤ (4 * R ^ 2 + 1) * n ^ 2 := by positivity
  rw [he]
  linarith

end Point

/-- A field that is smooth on an open set is bounded after multiplication with a cutoff. -/
theorem sobolev_cut_bounded {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E → F}
    {W : Set E} (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W) {r : E → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrc : HasCompactSupport r) (hs : tsupport r ⊆ W) : ∃ B : ℝ, ∀ y, ‖r y • a y‖ ≤ B :=
  (Flat.localReg_cut_smooth hW ha hr hs).continuous.bounded_above_of_compact_support
    (Flat.localReg_cut_compact a hrc)

variable {χ : M → ℝ}

theorem sobolev_mat_smooth (h : IsScaledChart p ℓ ρ A Φ G) :
    ContDiffOn ℝ ∞ (mat G) (ball 0 ρ) :=
  ((chart_dens h).1.inv fun _ hy => (chartCalc_dens_pos h hy).ne').smul h.smooth_G

/-- The curl and the divergence of the cut off field, up to a small multiple of its derivative. -/
theorem sobolev_cut_system [CompactSpace M] [T2Space M] (h : IsScaledChart p ℓ ρ A Φ G)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ Φ '' ball 0 ρ)
    (hm : ∀ y ∈ ball (0 : E) ρ, ‖mat G y - 1‖ ≤ 1 ∧
      ‖Flat.heatPot_curlL‖ * (‖mat G y - 1‖ * 3) ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : VF M, IsSmooth u → ∀ y ∈ ball (0 : E) ρ,
      ‖Flat.curl (levelChart_cut ℓ ρ Φ G χ u) y‖ ^ 2
          + Flat.divg (levelChart_cut ℓ ρ Φ G χ u) y ^ 2
        ≤ 1 / 8 * ‖Flat.grad (levelChart_cut ℓ ρ Φ G χ u) y‖ ^ 2
          + C * (‖chartCurl G (hat ℓ Φ G u) y‖ ^ 2 + Flat.divg (hat ℓ Φ G u) y ^ 2
            + ‖hat ℓ Φ G u y‖ ^ 2) := by
  obtain ⟨hrs, hrK⟩ := levelChart_rest_mem h hχ hs
  set r := levelChart_rest ρ Φ χ with hr
  have hrc : HasCompactSupport r :=
    (levelChart_K_compact h hs).of_isClosed_subset (isClosed_tsupport _) hrK
  obtain ⟨R, hR⟩ := hrs.continuous.bounded_above_of_compact_support hrc
  obtain ⟨R₁, hR₁⟩ := (hrs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hrc.fderiv (𝕜 := ℝ))
  obtain ⟨R₂, hR₂⟩ := sobolev_cut_bounded isOpen_ball
    ((sobolev_mat_smooth h).fderiv_of_isOpen isOpen_ball (by simp)) hrs hrc
    (hrK.trans levelChart_K_subset)
  refine ⟨sobolev_K R R₁ R₂, sobolev_K_pos _ _ _, fun u hu y hy => ?_⟩
  set v := hat ℓ Φ G u with hv
  set w := levelChart_cut ℓ ρ Φ G χ u with hw
  have hvd : DifferentiableAt ℝ v y :=
    ((chart_hat_smooth h hu).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hmd : DifferentiableAt ℝ (mat G) y :=
    ((sobolev_mat_smooth h).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hDw : fderiv ℝ w y = r y • fderiv ℝ v y + (fderiv ℝ r y).smulRight (v y) := by
    have h1 : w =ᶠ[𝓝 y] fun z => r z • v z := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact levelChart_cut_apply hz
    rw [h1.fderiv_eq]
    exact ((hrs.differentiable (by simp) y).hasFDerivAt.smul hvd.hasFDerivAt).fderiv
  have hDmv : chartCurl G v y = Flat.heatPot_curlL
      ((mat G y) ∘L fderiv ℝ v y + (fderiv ℝ (mat G) y).flip (v y)) := by
    rw [chartCurl, Flat.heatPot_curl_eq]
    congr 1
    exact (hmd.hasFDerivAt.clm_apply hvd.hasFDerivAt).fderiv
  rw [Flat.heatPot_curl_eq, Flat.heatPot_divg_eq, Flat.heatPot_divg_eq, hDmv]
  exact sobolev_squares (norm_nonneg _)
    (sobolev_curl_bound hDw (hm y hy).1 (hm y hy).2 (hR y) (hR₁ y) (hR₂ y)
      (Flat.flow_norm_fderiv_le w y) (norm_nonneg _))
    (sobolev_div_bound hDw (hR y) (hR₁ y)) rfl

end ClosedNS
