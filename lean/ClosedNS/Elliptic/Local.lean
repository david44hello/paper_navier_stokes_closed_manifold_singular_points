-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Elliptic.Chart
public import ClosedNS.Flat.LocalReg

/-!
# The weak solution is smooth in a chart

In a chart that is flat enough the limit of the approximating fields solves a system to which the
interior regularity in flat space applies.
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
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

theorem elliptic_H_memLp (h : IsScaledChart p ℓ ρ A Φ G) {ψ : E → E} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball 0 ρ) :
    MemLp (Flat.elliptic_H1 (mat G) (fun z => (dens G z)⁻¹) ψ) 2 (volume.restrict (ball 0 ρ)) ∧
      MemLp (Flat.elliptic_H2 (ℓ ^ 2) (mat G) ψ) 2 (volume.restrict (ball 0 ρ)) := by
  have hB := levelChart_mat_smooth h
  have hd := levelChart_dens_inv h
  have hg := Flat.elliptic_grad_mem hψ
  have hψm : ψ ∈ Flat.levelChart_T (tsupport ψ) E := ⟨hψ, subset_rfl⟩
  have hK : IsCompact (tsupport ψ) := hc
  constructor
  · exact (Flat.elliptic_memLp_mul isOpen_ball hK hs
      (Flat.elliptic_adj_smooth (Flat.elliptic_A_smooth hB hd)) hg).add
      (Flat.elliptic_memLp_mul isOpen_ball hK hs
        (Flat.elliptic_adj_smooth (Flat.elliptic_b_smooth isOpen_ball hB)) hψm)
  · exact (Flat.elliptic_memLp_mul isOpen_ball hK hs
      (Flat.elliptic_adj_smooth (Flat.elliptic_c_smooth isOpen_ball hB)) hg).add
      (Flat.elliptic_memLp_mul isOpen_ball hK hs
        (Flat.elliptic_adj_smooth (Flat.elliptic_e_smooth isOpen_ball (ℓ ^ 2) hB)) hψm)

theorem elliptic_sys_integral (h : IsScaledChart p ℓ ρ A Φ G) {ψ : E → E} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball 0 ρ) {w : E → E} {Dw : E → Flat.G}
    (hw : MemLp w 2 (volume.restrict (ball 0 ρ))) (hD : MemLp Dw 2 (volume.restrict (ball 0 ρ))) :
    ∫ y in ball 0 ρ, Flat.elliptic_sys (ℓ ^ 2) (mat G) (fun z => (dens G z)⁻¹) y (Dw y) (w y)
        (Flat.grad ψ y) (ψ y)
      = (∫ y in ball 0 ρ, inner ℝ (Dw y) (Flat.elliptic_H1 (mat G) (fun z => (dens G z)⁻¹) ψ y))
        + ∫ y in ball 0 ρ, inner ℝ (w y) (Flat.elliptic_H2 (ℓ ^ 2) (mat G) ψ y) := by
  obtain ⟨m1, m2⟩ := elliptic_H_memLp h hψ hc hs
  rw [← integral_add (Flat.elliptic_integrable_inner hD m1) (Flat.elliptic_integrable_inner hw m2)]
  exact integral_congr_ae (ae_of_all _ fun y => Flat.elliptic_sys_pair _ _ _ _ _ _ _)

/-- The limit of the approximating fields in the chart solves the system. -/
theorem elliptic_limit_eq (h : IsScaledChart p ℓ ρ A Φ G) {f : VF M} (hf : IsSmooth f)
    {u : ℕ → VF M} (hu : ∀ n, IsSmooth (u n))
    (hl : ∀ φ, IsSmooth φ → Tendsto (fun n => elliptic_form (u n) φ) atTop (𝓝 (l2In f φ)))
    {w : E → E} {Dw : E → Flat.G}
    (hw : MemLp w 2 (volume.restrict (ball 0 ρ))) (hD : MemLp Dw 2 (volume.restrict (ball 0 ρ)))
    (h1 : Tendsto (fun n => eLpNorm (hat ℓ Φ G (u n) - w) 2 (volume.restrict (ball (0 : E) ρ)))
      atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (Flat.grad (hat ℓ Φ G (u n)) - Dw) 2
      (volume.restrict (ball (0 : E) ρ))) atTop (𝓝 0))
    {ψ : E → E} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball 0 ρ) :
    ∫ y in ball 0 ρ, Flat.elliptic_sys (ℓ ^ 2) (mat G) (fun z => (dens G z)⁻¹) y (Dw y) (w y)
        (Flat.grad ψ y) (ψ y)
      = ∫ y in ball 0 ρ, ℓ ^ 2 * ⟪mat G y (hat ℓ Φ G f y), ψ y⟫_ℝ := by
  obtain ⟨m1, m2⟩ := elliptic_H_memLp h hψ hc hs
  have h3 := (Flat.elliptic_tendsto_inner (fun n => (elliptic_hat_memLp h (hu n)).2) hD m1 h2).add
    (Flat.elliptic_tendsto_inner (fun n => (elliptic_hat_memLp h (hu n)).1) hw m2 h1)
  rw [← elliptic_sys_integral h hψ hc hs hw hD] at h3
  have h4 := hl _ (chart_push h hψ hc hs).1
  rw [elliptic_chart_l2 h hf hψ hc hs] at h4
  refine tendsto_nhds_unique h3 (h4.congr fun n => ?_)
  obtain ⟨k1, k2⟩ := elliptic_hat_memLp h (hu n)
  rw [elliptic_chart_form h (hu n) hψ hc hs, elliptic_sys_integral h hψ hc hs k1 k2]

/-- In charts that are flat enough the approximating fields converge to a smooth field. -/
theorem elliptic_local : ∃ δ : ℝ, 0 < δ ∧ ∀ (p : M) (ℓ A : ℝ) (Φ : E → M) (G : E → E →L[ℝ] E),
    IsScaledChart p ℓ 8 A Φ G → A * ℓ * 8 ≤ δ → ∀ (f : VF M) (u : ℕ → VF M), IsSmooth f →
    (∀ n, IsSmooth (u n)) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, elliptic_form (u m - u n) (u m - u n) < ε) →
    (∀ φ, IsSmooth φ → Tendsto (fun n => elliptic_form (u n) φ) atTop (𝓝 (l2In f φ))) →
    ∃ w : E → E, ContDiffOn ℝ ∞ w (ball 0 2) ∧
      Tendsto (fun n => eLpNorm (hat ℓ Φ G (u n) - w) 2 (volume.restrict (ball (0 : E) 2)))
        atTop (𝓝 0) := by
  obtain ⟨θ, hθ, hreg⟩ := Flat.weak_smooth
  obtain ⟨δ, hδ, hcl⟩ := Flat.elliptic_A_close hθ
  refine ⟨δ, hδ, fun p ℓ A Φ G h8 hA f u hf hu hc hl => ?_⟩
  have h : IsScaledChart p ℓ 4 A Φ G := chart_mono h8 (by norm_num) (by norm_num) le_rfl
  obtain ⟨w, Dw, hw, hD, h1, h2⟩ := elliptic_chart_limit h hu hc
  have hB := levelChart_mat_smooth h
  have hd := levelChart_dens_inv h
  have hweak : Flat.elliptic_Weak (ball 0 4) w Dw := Flat.elliptic_weak_limit
    (fun n => (elliptic_hat_memLp h (hu n)).1) (fun n => (elliptic_hat_memLp h (hu n)).2) hw hD
    h1 h2 fun n => Flat.elliptic_weak_smooth isOpen_ball (chart_hat_smooth h (hu n))
  obtain ⟨w', hw', hww'⟩ := hreg
    (fun y => Flat.elliptic_A (mat G y) (dens G y)⁻¹) (Flat.elliptic_b (mat G))
    (Flat.elliptic_c (mat G)) (Flat.elliptic_e (ℓ ^ 2) (mat G))
    (fun y => ℓ ^ 2 • mat G y (hat ℓ Φ G f y)) w Dw
    (Flat.elliptic_A_smooth hB hd) (Flat.elliptic_b_smooth isOpen_ball hB)
    (Flat.elliptic_c_smooth isOpen_ball hB) (Flat.elliptic_e_smooth isOpen_ball (ℓ ^ 2) hB)
    ((levelChart_mat_mul_smooth h (chart_hat_smooth h hf)).const_smul (ℓ ^ 2))
    (fun y hy => by
      refine hcl (G y) ((h.close y hy).trans (le_trans ?_ hA))
      have h3 := mem_ball_zero_iff.1 hy
      have h4 := mul_pos h.const_pos h.scale_pos
      gcongr
      linarith)
    hw hD hweak
    (fun ψ hψ hψc hs => by
      have h3 := elliptic_limit_eq h hf hu hl hw hD h1 h2 hψ hψc hs
      refine Eq.trans h3 (integral_congr_ae (ae_of_all _ fun y => ?_))
      exact (real_inner_smul_left _ _ _).symm)
  refine ⟨w', hw', ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
    fun n => ?_
  have h3 : hat ℓ Φ G (u n) - w' =ᵐ[volume.restrict (ball (0 : E) 2)] hat ℓ Φ G (u n) - w := by
    filter_upwards [hww'] with y hy
    rw [Pi.sub_apply, Pi.sub_apply, hy]
  simp only []
  rw [eLpNorm_congr_ae h3]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl)

end ClosedNS
