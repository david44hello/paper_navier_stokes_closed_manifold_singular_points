-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Chart
public import ClosedNS.Volume
public import ClosedNS.Flat.Pieces
public import ClosedNS.Flat.HeatPotential.Curl
public import ClosedNS.ChartCalc.Norms

/-!
# Vector calculus in a chart

The field `hat u` in a chart: the components of `u`, multiplied by `ℓ^(3/2)` and the density of the
normalized metric, so that a solenoidal field becomes solenoidal in the ordinary sense. The operations
of the manifold are written in terms of it, with the scale, the matrix `mat G`, the density, and
ordinary derivatives.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- The components of a vector field in the chart `Φ`. -/
def chartPull (Φ : E → M) (u : VF M) (y : E) : E :=
  (mfderiv (𝓡 3) (𝓡 3) Φ y).inverse (u (Φ y))

/-- The components, multiplied by the volume density and a power of the scale. -/
def hat (ℓ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (u : VF M) (y : E) : E :=
  (ℓ ^ (3 / 2 : ℝ) * dens G y) • chartPull Φ u y

/-- The vector field on `M` with `hat (push V) = V` in the chart, and zero outside. -/
def push (ℓ ρ : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E) (V : E → E) : VF M := fun x =>
  open scoped Classical in
  if x ∈ Φ '' ball 0 ρ then
    let y := Function.invFunOn Φ (ball 0 ρ) x
    ((ℓ ^ (-(3 / 2) : ℝ) * (dens G y)⁻¹) • (mfderiv (𝓡 3) (𝓡 3) Φ y (V y) : E) : E)
  else (0 : E)

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem chart_dens (h : IsScaledChart p ℓ ρ A Φ G) : ContDiffOn ℝ ∞ (dens G) (ball 0 ρ) ∧
    ∀ y ∈ ball 0 ρ, 1 / 2 ≤ dens G y ∧ dens G y ≤ 2 := by
  refine ⟨chartCalc_dens_smooth h, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := chartCalc_det_bounds (h.symm y hy) (h.small y hy)
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

/-- The components of a smooth field are smooth. -/
theorem chartCalc_pull_smoothAt (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} (hu : IsSmooth u)
    {y : E} (hy : y ∈ ball 0 ρ) : ContDiffAt ℝ ∞ (chartPull Φ u) y := by
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, E) ∞
      (fun x => mvfderiv (𝓡 3) (chartCalc_inv ρ Φ) x (u x)) (Φ y) :=
    (chartCalc_inv_smoothAt h hy).mvfderiv (hu (Φ y)) (m := ∞) (by simp)
  have h2 := contMDiffAt_iff_contDiffAt.1 (h1.comp y (chartCalc_smoothAt h hy))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  exact (chartCalc_inv_mfderiv h hz (u (Φ z))).symm

theorem chartCalc_pull_diffAt (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} (hu : IsSmooth u)
    {y : E} (hy : y ∈ ball 0 ρ) : DifferentiableAt ℝ (chartPull Φ u) y :=
  (chartCalc_pull_smoothAt h hu hy).differentiableAt (by simp)

theorem chartCalc_D_pull (h : IsScaledChart p ℓ ρ A Φ G) (u : VF M) {y : E} (hy : y ∈ ball 0 ρ) :
    u (Φ y) = chartCalc_D Φ y (chartPull Φ u y) := (chartCalc_D_Di h hy (u (Φ y))).symm

/-- The components in terms of `hat u`. -/
theorem chartCalc_pull_eq (h : IsScaledChart p ℓ ρ A Φ G) (u : VF M) {y : E} (hy : y ∈ ball 0 ρ) :
    chartPull Φ u y = (ℓ ^ (3 / 2 : ℝ) * dens G y)⁻¹ • hat ℓ Φ G u y := by
  have h1 := (Real.rpow_pos_of_pos h.scale_pos (3 / 2)).ne'
  have h2 := (chartCalc_dens_pos h hy).ne'
  rw [hat, smul_smul, inv_mul_cancel₀ (mul_ne_zero h1 h2), one_smul]

theorem chartCalc_scale_sq (hl : 0 < ℓ) : (ℓ ^ (3 / 2 : ℝ)) ^ 2 = ℓ ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_natCast]
  norm_num

theorem chartCalc_scale_half (hl : 0 < ℓ) :
    ℓ ^ (1 / 2 : ℝ) * ℓ ^ (3 / 2 : ℝ) = ℓ ^ 2 := by
  rw [← Real.rpow_add hl, ← Real.rpow_natCast]
  norm_num

theorem chartCalc_scale_neg (hl : 0 < ℓ) :
    ℓ ^ (-(5 / 2) : ℝ) * ℓ ^ 3 = ℓ ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hl]
  norm_num

theorem chart_hat_smooth (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} (hu : IsSmooth u) :
    ContDiffOn ℝ ∞ (hat ℓ Φ G u) (ball 0 ρ) := by
  intro y hy
  have h1 : ContDiffAt ℝ ∞ (fun z => ℓ ^ (3 / 2 : ℝ) * dens G z) y :=
    contDiffAt_const.mul ((chartCalc_dens_smooth h).contDiffAt (isOpen_ball.mem_nhds hy))
  have h2 : ContDiffAt ℝ ∞ (hat ℓ Φ G u) y := h1.smul (chartCalc_pull_smoothAt h hu hy)
  exact h2.contDiffWithinAt

theorem chart_hat_divg [T2Space M] (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} (hu : IsSmooth u)
    {y : E} (hy : y ∈ ball 0 ρ) :
    Flat.divg (hat ℓ Φ G u) y = ℓ ^ (3 / 2 : ℝ) * dens G y * divg u (Φ y) := by
  exact chartCalc_divg_dens h hy (volume_diffAt_of_smooth hu _) (chartCalc_pull_diffAt h hu hy)
    (fun z hz => chartCalc_D_pull h u hz) _

/-- The length of a vector in the chart. -/
theorem chart_norm_sq (h : IsScaledChart p ℓ ρ A Φ G) (u : VF M) {y : E} (hy : y ∈ ball 0 ρ) :
    ‖u (Φ y)‖ ^ 2 = ℓ⁻¹ * (dens G y)⁻¹ ^ 2 * ⟪G y (hat ℓ Φ G u y), hat ℓ Φ G u y⟫_ℝ := by
  have hl := h.scale_pos.ne'
  have hm := (chartCalc_dens_pos h hy).ne'
  have h1 := chartCalc_scale_sq h.scale_pos
  have h2 := (Real.rpow_pos_of_pos h.scale_pos (3 / 2)).ne'
  rw [← real_inner_self_eq_norm_sq, chartCalc_D_pull h u hy, chartCalc_metric h hy, hat, map_smul,
    real_inner_smul_left, real_inner_smul_right]
  generalize ⟪G y (chartPull Φ u y), chartPull Φ u y⟫_ℝ = q
  calc ℓ ^ 2 * q = ℓ⁻¹ * ℓ ^ 3 * q := by field_simp
    _ = ℓ⁻¹ * (dens G y)⁻¹ ^ 2 *
        (ℓ ^ (3 / 2 : ℝ) * dens G y * (ℓ ^ (3 / 2 : ℝ) * dens G y * q)) := by
      rw [← h1]
      field_simp

theorem chart_inner (h : IsScaledChart p ℓ ρ A Φ G) (u v : VF M) {y : E} (hy : y ∈ ball 0 ρ) :
    ⟪u (Φ y), v (Φ y)⟫_ℝ
      = ℓ⁻¹ * (dens G y)⁻¹ * ⟪mat G y (hat ℓ Φ G u y), hat ℓ Φ G v y⟫_ℝ := by
  have hl := h.scale_pos.ne'
  have hm := (chartCalc_dens_pos h hy).ne'
  have h1 := chartCalc_scale_sq h.scale_pos
  rw [chartCalc_D_pull h u hy, chartCalc_D_pull h v hy, chartCalc_metric h hy, hat, hat, map_smul,
    real_inner_smul_left, real_inner_smul_right, mat, _root_.smul_apply, real_inner_smul_left]
  generalize ⟪G y (chartPull Φ u y), chartPull Φ v y⟫_ℝ = q
  calc ℓ ^ 2 * q = ℓ⁻¹ * ℓ ^ 3 * q := by field_simp
    _ = ℓ⁻¹ * (dens G y)⁻¹ * (ℓ ^ (3 / 2 : ℝ) * dens G y * (ℓ ^ (3 / 2 : ℝ) * dens G y *
        ((dens G y)⁻¹ * q))) := by
      rw [← h1]
      field_simp

/-- The curl in the chart of the one-form dual to `u`. -/
def chartCurl (G : E → E →L[ℝ] E) (v : E → E) (y : E) : E :=
  Flat.curl (fun z => mat G z (v z)) y

theorem chartCalc_cross_smul_left (k : ℝ) (v w : E) : cross (k • v) w = k • cross v w := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

theorem chartCalc_cross_smul_right (k : ℝ) (v w : E) : cross v (k • w) = k • cross v w := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The two-form of `u` on vectors in the chart. -/
theorem chartCalc_rot_curl [T2Space M] (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M}
    (hu : IsSmooth u) {y : E} (hy : y ∈ ball 0 ρ) (v w : E) :
    ⟪rot u (Φ y) (chartCalc_D Φ y v), chartCalc_D Φ y w⟫_ℝ
      = ⟪cross (ℓ ^ (1 / 2 : ℝ) • chartCurl G (hat ℓ Φ G u) y) v, w⟫_ℝ := by
  have h1 : (fun z => ℓ ^ 2 • G z (chartPull Φ u z))
      =ᶠ[𝓝 y] ℓ ^ (1 / 2 : ℝ) • fun z => mat G z (hat ℓ Φ G u z) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    have hm := (chartCalc_dens_pos h hz).ne'
    rw [Pi.smul_apply, hat, mat, _root_.smul_apply, map_smul, smul_smul, smul_smul,
      ← chartCalc_scale_half h.scale_pos]
    congr 1
    field_simp
  rw [chartCalc_rot h hy (volume_diffAt_of_smooth hu _) (chartCalc_pull_diffAt h hu hy)
    (fun z hz => chartCalc_D_pull h u hz), Flat.heatPot_curl_eq, h1.fderiv_eq,
    fderiv_const_smul_field, Pi.smul_apply, map_smul]
  rfl

/-- The two-form of `u` in the chart. -/
theorem chart_rot [T2Space M] (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} (hu : IsSmooth u)
    (v w : VF M) {y : E} (hy : y ∈ ball 0 ρ) :
    ⟪rot u (Φ y) (v (Φ y)), w (Φ y)⟫_ℝ = ℓ ^ (-(5 / 2) : ℝ) * (dens G y)⁻¹ ^ 2 *
      ⟪cross (chartCurl G (hat ℓ Φ G u) y) (hat ℓ Φ G v y), hat ℓ Φ G w y⟫_ℝ := by
  have hm := (chartCalc_dens_pos h hy).ne'
  have h1 := chartCalc_scale_sq h.scale_pos
  have h2 := chartCalc_scale_neg h.scale_pos
  have h3 := (Real.rpow_pos_of_pos h.scale_pos (3 / 2)).ne'
  rw [chartCalc_D_pull h v hy, chartCalc_D_pull h w hy, chartCalc_rot_curl h hu hy, hat, hat,
    chartCalc_cross_smul_left, chartCalc_cross_smul_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, ← h2, ← h1]
  field_simp

theorem chart_twoInner [T2Space M] (h : IsScaledChart p ℓ ρ A Φ G) {u v : VF M}
    (hu : IsSmooth u) (hv : IsSmooth v) {y : E} (hy : y ∈ ball 0 ρ) :
    twoInner (rot u (Φ y)) (rot v (Φ y)) = ℓ⁻¹ ^ 3 * (dens G y)⁻¹ *
      ⟪mat G y (chartCurl G (hat ℓ Φ G u) y), chartCurl G (hat ℓ Φ G v) y⟫_ℝ := by
  have hl := h.scale_pos.ne'
  have hm := (chartCalc_dens_pos h hy).ne'
  have h1 : ℓ ^ (1 / 2 : ℝ) * ℓ ^ (1 / 2 : ℝ) = ℓ := by
    rw [← Real.rpow_add h.scale_pos]
    norm_num
  rw [chartCalc_twoInner h hy (chartCalc_rot_curl h hu hy) (chartCalc_rot_curl h hv hy),
    map_smul, real_inner_smul_left, real_inner_smul_right, mat, _root_.smul_apply,
    real_inner_smul_left, ← mul_assoc (ℓ ^ (1 / 2 : ℝ)), h1]
  field_simp

theorem chartCalc_nablaSq_eq (u : VF M) (x : M) :
    nablaSq u x = ENNReal.ofReal (∑ i, ‖nabla u x (frame x i)‖ ^ 2) := by
  rw [nablaSq, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem chartCalc_grad_sq (V : E → E) (y : E) :
    ‖Flat.grad V y‖ ^ 2 = ∑ j, ‖fderiv ℝ V y (Flat.ee j)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem chartCalc_sq_le {V : Type*} [NormedAddCommGroup V] {v w : V} {r : ℝ}
    (h : ‖v - w‖ ≤ r) : ‖v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * r ^ 2 := by
  have h1 : ‖v‖ ≤ ‖w‖ + r := by
    have h2 := norm_add_le (v - w) w
    rw [sub_add_cancel] at h2
    linarith
  have h3 := pow_le_pow_left₀ (norm_nonneg v) h1 2
  nlinarith [sq_nonneg (‖w‖ - r)]

/-- The derivative of `hat u` is the covariant derivative up to terms without derivatives. -/
theorem chartCalc_hat_deriv (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M} (hu : IsSmooth u)
    {y : E} (hy : y ∈ ball 0 ρ) (w : E) :
    ‖(ℓ ^ (3 / 2 : ℝ) * dens G y) • (fderiv ℝ (chartPull Φ u) y w
        + chartCalc_Gam ρ Φ y w (chartPull Φ u y)) - fderiv ℝ (hat ℓ Φ G u) y w‖
      ≤ 8 * (A * ℓ) * ‖w‖ * ‖hat ℓ Φ G u y‖ := by
  set c := chartPull Φ u with hc
  have hm := chartCalc_dens_pos h hy
  have ha : 0 < ℓ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h.scale_pos _
  set a := ℓ ^ (3 / 2 : ℝ) with hadef
  have hd := ((chartCalc_dens_diffAt h hy).hasFDerivAt.const_mul a).smul
    (chartCalc_pull_diffAt h hu hy).hasFDerivAt
  have h1 : fderiv ℝ (hat ℓ Φ G u) y w
      = (a * dens G y) • fderiv ℝ c y w + (a * fderiv ℝ (dens G) y w) • c y := by
    have h2 : fderiv ℝ (hat ℓ Φ G u) y = _ := hd.fderiv
    rw [h2]
    simp [hc]
  have h3 : ‖hat ℓ Φ G u y‖ = a * dens G y * ‖c y‖ := by
    rw [hat, norm_smul, Real.norm_of_nonneg (mul_pos ha hm).le]
  have h4 := chartCalc_Gam_norm h hy w (c y)
  have h5 := chartCalc_dens_deriv_le h hy w
  have h6 : (a * dens G y) • (fderiv ℝ c y w + chartCalc_Gam ρ Φ y w (c y))
      - fderiv ℝ (hat ℓ Φ G u) y w
      = (a * dens G y) • chartCalc_Gam ρ Φ y w (c y) - (a * fderiv ℝ (dens G) y w) • c y := by
    rw [h1]
    module
  rw [h6, h3]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_pos ha hm).le, norm_mul,
    Real.norm_of_nonneg ha.le, Real.norm_eq_abs]
  have h7 : a * dens G y * ‖chartCalc_Gam ρ Φ y w (c y)‖
      ≤ a * dens G y * (2 * (A * ℓ) * ‖w‖ * ‖c y‖) :=
    mul_le_mul_of_nonneg_left h4 (mul_pos ha hm).le
  have h8 : a * |fderiv ℝ (dens G) y w| * ‖c y‖
      ≤ a * (dens G y * (6 * (A * ℓ) * ‖w‖)) * ‖c y‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 ha.le) (norm_nonneg _)
  refine (add_le_add h7 h8).trans (le_of_eq ?_)
  ring

theorem chartCalc_nabla_compare [T2Space M] (h : IsScaledChart p ℓ ρ A Φ G) {u : VF M}
    (hu : IsSmooth u) {y : E} (hy : y ∈ ball 0 ρ) :
    ∑ i, ‖nabla u (Φ y) (frame (Φ y) i)‖ ^ 2 ≤ 7680 * ℓ⁻¹ ^ 3 *
        (‖Flat.grad (hat ℓ Φ G u) y‖ ^ 2 + (A * ℓ) ^ 2 * ‖hat ℓ Φ G u y‖ ^ 2) ∧
      ‖Flat.grad (hat ℓ Φ G u) y‖ ^ 2 ≤ 7680 * ℓ ^ 3 *
        ∑ i, ‖nabla u (Φ y) (frame (Φ y) i)‖ ^ 2 + 7680 * (A * ℓ) ^ 2 * ‖hat ℓ Φ G u y‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := chartCalc_endo_norm h hy (chartCalc_nabla h hy (volume_diffAt_of_smooth hu _)
    (chartCalc_pull_diffAt h hu hy) (fun z hz => chartCalc_D_pull h u hz))
  have hd := fun j => chartCalc_hat_deriv h hu hy (Flat.ee j)
  simp only [chartCalc_norm_ee, mul_one] at hd
  have hm := (chart_dens h).2 y hy
  have hl3 : 0 < ℓ ^ 3 := pow_pos h.scale_pos 3
  set N := ∑ i, ‖nabla u (Φ y) (frame (Φ y) i)‖ ^ 2 with hN
  set S : Fin 3 → E := fun j => fderiv ℝ (chartPull Φ u) y (Flat.ee j)
    + chartCalc_Gam ρ Φ y (Flat.ee j) (chartPull Φ u y) with hS
  set K := ∑ j, ‖S j‖ ^ 2 with hK
  set t := ℓ ^ (3 / 2 : ℝ) * dens G y with ht
  set X := (A * ℓ) ^ 2 * ‖hat ℓ Φ G u y‖ ^ 2 with hX
  have ht2 : t ^ 2 = ℓ ^ 3 * dens G y ^ 2 := by rw [ht, mul_pow, chartCalc_scale_sq h.scale_pos]
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hX0 : 0 ≤ X := by positivity
  have hd' : ∀ j, ‖t • S j - fderiv ℝ (hat ℓ Φ G u) y (Flat.ee j)‖
      ≤ 8 * (A * ℓ) * ‖hat ℓ Φ G u y‖ := hd
  have hts : ∀ j, ‖t • S j‖ ^ 2 = t ^ 2 * ‖S j‖ ^ 2 := fun j => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [mul_assoc 7680 ((A * ℓ) ^ 2), ← hX, chartCalc_grad_sq]
  set g := ∑ j, ‖fderiv ℝ (hat ℓ Φ G u) y (Flat.ee j)‖ ^ 2 with hg
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e1 : t ^ 2 * K ≤ 2 * g + 384 * X := by
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => chartCalc_sq_le (hd' j)
    simp only [hts, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
    refine h3.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hX]
    ring
  have e2 : g ≤ 2 * (t ^ 2 * K) + 384 * X := by
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      chartCalc_sq_le ((norm_sub_rev _ _).trans_le (hd' j))
    simp only [hts, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
    refine h3.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hX]
    ring
  have m1 : 1 / 4 ≤ dens G y ^ 2 := by nlinarith [hm.1]
  have m2 : dens G y ^ 2 ≤ 4 := by nlinarith [hm.1, hm.2]
  have hlK : 0 ≤ ℓ ^ 3 * K := mul_nonneg hl3.le hK0
  have e3 : ℓ ^ 3 * K ≤ 4 * (t ^ 2 * K) := by
    rw [ht2]
    nlinarith
  have e4 : t ^ 2 * K ≤ 4 * (ℓ ^ 3 * K) := by
    rw [ht2]
    nlinarith
  constructor
  · have h3 : ℓ ^ 3 * N ≤ 7680 * (g + X) := by
      have h4 := mul_le_mul_of_nonneg_left h1 hl3.le
      linarith
    calc N = ℓ⁻¹ ^ 3 * (ℓ ^ 3 * N) := by
          have := h.scale_pos.ne'
          field_simp
      _ ≤ ℓ⁻¹ ^ 3 * (7680 * (g + X)) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg (inv_nonneg.2 h.scale_pos.le) 3)
      _ = 7680 * ℓ⁻¹ ^ 3 * (g + X) := by ring
  · have h4 := mul_le_mul_of_nonneg_left h2 hl3.le
    have h5 := mul_nonneg hl3.le hN0
    linarith

/-- The gradient of `u` and the ordinary derivative of `hat u` are comparable up to the size of
`hat u`, with a factor that measures the curvature. -/
theorem chart_nablaSq [T2Space M] : ∃ C : ℝ, 0 < C ∧ ∀ (p : M) (ℓ ρ A : ℝ) (Φ : E → M)
    (G : E → E →L[ℝ] E), IsScaledChart p ℓ ρ A Φ G → ∀ (u : VF M), IsSmooth u →
    ∀ y ∈ ball (0 : E) ρ,
      nablaSq u (Φ y) ≤ ENNReal.ofReal (C * ℓ⁻¹ ^ 3 *
        (‖Flat.grad (hat ℓ Φ G u) y‖ ^ 2 + (A * ℓ) ^ 2 * ‖hat ℓ Φ G u y‖ ^ 2)) ∧
      ENNReal.ofReal (‖Flat.grad (hat ℓ Φ G u) y‖ ^ 2) ≤ ENNReal.ofReal (C * ℓ ^ 3) *
        nablaSq u (Φ y) + ENNReal.ofReal (C * (A * ℓ) ^ 2 * ‖hat ℓ Φ G u y‖ ^ 2) := by
  refine ⟨7680, by norm_num, fun p ℓ ρ A Φ G h u hu y hy => ?_⟩
  obtain ⟨h1, h2⟩ := chartCalc_nabla_compare h hu hy
  have hl := h.scale_pos
  have hA := h.const_pos
  rw [chartCalc_nablaSq_eq]
  refine ⟨ENNReal.ofReal_le_ofReal h1, ?_⟩
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h2

end ClosedNS
