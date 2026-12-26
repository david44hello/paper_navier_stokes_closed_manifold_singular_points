-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Regular.Cut
public import ClosedNS.Regular.Path
public import ClosedNS.Regular.Time

/-!
# A path that is smooth at every level is smooth in time and space

The local inverse of a chart, and the return from the components in a chart to the field on the
manifold.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

set_option linter.unusedSectionVars false

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

variable {p : M} {ℓ ρ A : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}

/-- A chart has a smooth local inverse. -/
theorem regular_inverse (h : IsScaledChart p ℓ ρ A Φ G) {y₀ : E} (hy : y₀ ∈ ball (0 : E) ρ) :
    ∃ κ : M → E, ContMDiffAt (𝓡 3) (𝓡 3) ∞ κ (Φ y₀) ∧ κ (Φ y₀) = y₀ ∧
      ∀ᶠ x in 𝓝 (Φ y₀), Φ (κ x) = x := by
  set x₀ := Φ y₀ with hx₀
  have hΦ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ y₀ := (h.smooth y₀ hy).contMDiffAt
    (isOpen_ball.mem_nhds hy)
  have hs : x₀ ∈ (extChartAt (𝓡 3) x₀).source := mem_extChartAt_source x₀
  have he : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) x₀) x₀ := contMDiffAt_extChartAt
  set ψ : E → E := fun y => extChartAt (𝓡 3) x₀ (Φ y) with hψ
  have h1 : ContDiffAt ℝ ∞ ψ y₀ := (he.comp y₀ hΦ).contDiffAt
  have h2 : (mfderiv (𝓡 3) (𝓡 3) ψ y₀).IsInvertible := by
    have h3 := mfderiv_comp y₀ (he.mdifferentiableAt (by simp)) (hΦ.mdifferentiableAt (by simp))
    have h4 : mfderiv (𝓡 3) (𝓡 3) ψ y₀
      = mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀) x₀ ∘L mfderiv (𝓡 3) (𝓡 3) Φ y₀ := h3
    rw [h4]
    exact (isInvertible_mfderiv_extChartAt hs).comp (h.invertible y₀ hy)
  rw [mfderiv_eq_fderiv] at h2
  simp only [ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv] at h2
  obtain ⟨B, hB⟩ := h2
  have h3 : HasFDerivAt ψ (B : E →L[ℝ] E) y₀ := by
    have := (h1.differentiableAt (by simp)).hasFDerivAt
    rw [← hB] at this
    exact this
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set θ := h1.localInverse h3 hn with hθ
  have t1 : ContDiffAt ℝ ∞ θ (ψ y₀) := h1.to_localInverse h3 hn
  have t2 : θ (ψ y₀) = y₀ := h1.localInverse_apply_image h3 hn
  have t3 : ∀ᶠ z in 𝓝 (ψ y₀), ψ (θ z) = z :=
    (h1.hasStrictFDerivAt h3 hn).eventually_right_inverse
  refine ⟨fun x => θ (extChartAt (𝓡 3) x₀ x), ?_, t2, ?_⟩
  · exact ContMDiffAt.comp x₀ (g := θ) t1.contMDiffAt he
  · have c1 : Tendsto (extChartAt (𝓡 3) x₀) (𝓝 x₀) (𝓝 (ψ y₀)) := he.continuousAt
    have c2 : Tendsto (fun x => Φ (θ (extChartAt (𝓡 3) x₀ x))) (𝓝 x₀) (𝓝 x₀) := by
      have c3 : Tendsto θ (𝓝 (ψ y₀)) (𝓝 y₀) := by
        have := t1.continuousAt.tendsto
        rwa [t2] at this
      exact hΦ.continuousAt.tendsto.comp (c3.comp c1)
    have c4 : (extChartAt (𝓡 3) x₀).source ∈ 𝓝 x₀ := extChartAt_source_mem_nhds x₀
    filter_upwards [c1.eventually t3, c2 c4, c4] with x e1 e2 e3
    exact (extChartAt (𝓡 3) x₀).injOn e2 e3 e1

/-- The field in terms of its components in the chart. -/
theorem regular_push_hat (h : IsScaledChart p ℓ ρ A Φ G) (u : VF M) {y : E}
    (hy : y ∈ ball (0 : E) ρ) (hd : dens G y ≠ 0) :
    (⟨Φ y, u (Φ y)⟩ : TangentBundle (𝓡 3) M) = tangentMap (𝓡 3) (𝓡 3) Φ
      ⟨y, (ℓ ^ (3 / 2 : ℝ) * dens G y)⁻¹ • hat ℓ Φ G u y⟩ := by
  have h1 : ℓ ^ (3 / 2 : ℝ) * dens G y ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos h.scale_pos _).ne' hd
  have h2 : (ℓ ^ (3 / 2 : ℝ) * dens G y)⁻¹ • hat ℓ Φ G u y = chartPull Φ u y := by
    rw [hat, smul_smul, inv_mul_cancel₀ h1, one_smul]
  rw [h2]
  obtain ⟨B, hB⟩ := h.invertible y hy
  have h3 : mfderiv (𝓡 3) (𝓡 3) Φ y (chartPull Φ u y) = u (Φ y) := by
    rw [chartPull, ← hB, ContinuousLinearMap.inverse_equiv]
    exact B.apply_symm_apply _
  change _ = (⟨Φ y, mfderiv (𝓡 3) (𝓡 3) Φ y (chartPull Φ u y)⟩ : TangentBundle (𝓡 3) M)
  rw [h3]

theorem regular_comp_aux {T : ℝ} {f : ℝ × E → E} (hf : ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ univ))
    {κ : M → E} {x₀ : M} (hκ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ κ x₀) {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun z : ℝ × M => f (z.1, κ z.2))
      (Ico 0 T ×ˢ univ) (t₀, x₀) := by
  have h1 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun z : ℝ × M => κ z.2)
      (Ico 0 T ×ˢ univ) (t₀, x₀) :=
    (ContMDiffAt.comp (t₀, x₀) (g := κ) hκ contMDiffAt_snd).contMDiffWithinAt
  have h2 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => z.1)
      (Ico 0 T ×ˢ univ) (t₀, x₀) := contMDiffWithinAt_fst
  have h3 : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ f (Ico 0 T ×ˢ univ) (t₀, κ x₀) :=
    (hf (t₀, κ x₀) ⟨ht₀, mem_univ _⟩).contMDiffWithinAt
  have h4 : MapsTo (fun z : ℝ × M => (z.1, κ z.2)) (Ico 0 T ×ˢ univ) (Ico 0 T ×ˢ univ) :=
    fun z hz => ⟨hz.1, mem_univ _⟩
  exact h3.comp (t₀, x₀) (h2.prodMk_space h1) h4

theorem regular_lift_aux {S : Set (ℝ × M)} {z₀ : ℝ × M} {f g : ℝ × M → E}
    (hf : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ f S z₀)
    (hg : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ g S z₀) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
      (fun z : ℝ × M => (⟨f z, g z⟩ : TangentBundle (𝓡 3) E)) S z₀ := by
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨hf, ?_⟩
  simpa only [trivializationAt_model_space_apply] using hg

/-- The derivative of a chart is smooth on the tangent bundle. -/
theorem regular_tangent_aux (h : IsScaledChart p ℓ ρ A Φ G) (z₀ : TangentBundle (𝓡 3) E)
    (hz : z₀.proj ∈ ball (0 : E) ρ) :
    ContMDiffAt (𝓡 3).tangent (𝓡 3).tangent ∞ (tangentMap (𝓡 3) (𝓡 3) Φ) z₀ := by
  have hopen : IsOpen (π E (TangentSpace (𝓡 3) : E → Type _) ⁻¹' ball (0 : E) ρ) :=
    isOpen_ball.preimage (FiberBundle.continuous_proj E _)
  have d1 := h.smooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    isOpen_ball.uniqueMDiffOn
  have d2 := (d1 z₀ hz).contMDiffAt (hopen.mem_nhds hz)
  refine d2.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hz] with z hz
  exact (tangentMapWithin_eq_tangentMap (isOpen_ball.uniqueMDiffWithinAt hz)
    ((h.smooth z.proj hz).contMDiffAt (isOpen_ball.mem_nhds hz)
      |>.mdifferentiableAt (by simp))).symm

/-- Smoothness in time and space of the components in a chart gives smoothness of the field. -/
theorem regular_local_smooth (h : IsScaledChart p ℓ ρ A Φ G) {T : ℝ} {u : ℝ → VF M} {χ : M → ℝ}
    (hL : ContDiffOn ℝ ∞ (fun z : ℝ × E => regular_cut ℓ ρ Φ G χ (u z.1) z.2) (Ico 0 T ×ˢ univ))
    {y₀ : E} (hy : y₀ ∈ ball (0 : E) ρ) (hχ : ∀ᶠ x in 𝓝 (Φ y₀), χ x = 1) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ico 0 T) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
      (fun z : ℝ × M => (⟨z.2, u z.1 z.2⟩ : TangentBundle (𝓡 3) M)) (Ico 0 T ×ˢ univ)
      (t₀, Φ y₀) := by
  obtain ⟨κ, k1, k2, k3⟩ := regular_inverse h hy
  obtain ⟨hdens, hdens'⟩ := chart_dens h
  have hball : ball (0 : E) ρ ∈ 𝓝 y₀ := isOpen_ball.mem_nhds hy
  set S : Set (ℝ × M) := Ico 0 T ×ˢ univ with hS
  have hsnd : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun z : ℝ × M => κ z.2) S
      (t₀, Φ y₀) :=
    (ContMDiffAt.comp (t₀, Φ y₀) (g := κ) k1 contMDiffAt_snd).contMDiffWithinAt
  -- the coefficient
  have ha : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => (ℓ ^ (3 / 2 : ℝ) * dens G (κ z.2))⁻¹) S (t₀, Φ y₀) := by
    have a1 : ContDiffAt ℝ ∞ (fun y => (ℓ ^ (3 / 2 : ℝ) * dens G y)⁻¹) (κ (Φ y₀)) := by
      rw [k2]
      refine (contDiffAt_const.mul (hdens.contDiffAt hball)).inv ?_
      have := (hdens' y₀ hy).1
      exact mul_ne_zero (Real.rpow_pos_of_pos h.scale_pos _).ne' (by linarith)
    exact ContMDiffAt.comp_contMDiffWithinAt (t₀, Φ y₀)
      (g := fun y : E => (ℓ ^ (3 / 2 : ℝ) * dens G y)⁻¹) a1.contMDiffAt hsnd
  -- the components
  have hb : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E) ∞
      (fun z : ℝ × M => regular_cut ℓ ρ Φ G χ (u z.1) (κ z.2)) S (t₀, Φ y₀) :=
    regular_comp_aux hL k1 ht₀
  -- the lift to the tangent bundle of the chart
  have hc : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
      (fun z : ℝ × M => (⟨κ z.2, (ℓ ^ (3 / 2 : ℝ) * dens G (κ z.2))⁻¹ •
        regular_cut ℓ ρ Φ G χ (u z.1) (κ z.2)⟩ : TangentBundle (𝓡 3) E)) S (t₀, Φ y₀) :=
    regular_lift_aux hsnd (ha.smul hb)
  have hd : ContMDiffAt (𝓡 3).tangent (𝓡 3).tangent ∞ (tangentMap (𝓡 3) (𝓡 3) Φ)
      (⟨κ (Φ y₀), (ℓ ^ (3 / 2 : ℝ) * dens G (κ (Φ y₀)))⁻¹ •
        regular_cut ℓ ρ Φ G χ (u t₀) (κ (Φ y₀))⟩ : TangentBundle (𝓡 3) E) :=
    regular_tangent_aux h _ (by rw [k2]; exact hy)
  have he := ContMDiffAt.comp_contMDiffWithinAt (t₀, Φ y₀) (g := tangentMap (𝓡 3) (𝓡 3) Φ) hd hc
  have hκ : ∀ᶠ x in 𝓝 (Φ y₀), κ x ∈ ball (0 : E) ρ :=
    k1.continuousAt.eventually (by rw [k2]; exact hball)
  have hev : ∀ᶠ x in 𝓝 (Φ y₀), ∀ t, (⟨x, u t x⟩ : TangentBundle (𝓡 3) M)
      = tangentMap (𝓡 3) (𝓡 3) Φ ⟨κ x, (ℓ ^ (3 / 2 : ℝ) * dens G (κ x))⁻¹ •
        regular_cut ℓ ρ Φ G χ (u t) (κ x)⟩ := by
    filter_upwards [hκ, k3, hχ] with x x1 x2 x3 t
    have x4 : dens G (κ x) ≠ 0 := by
      have := (hdens' _ x1).1
      linarith
    rw [regular_cut_apply (u t) x1 (by rw [x2, x3]), ← regular_push_hat h (u t) x1 x4]
    exact congrArg (fun x => (⟨x, u t x⟩ : TangentBundle (𝓡 3) M)) x2.symm
  have hev' : ∀ᶠ z : ℝ × M in 𝓝[S] (t₀, Φ y₀), (⟨z.2, u z.1 z.2⟩ : TangentBundle (𝓡 3) M)
      = tangentMap (𝓡 3) (𝓡 3) Φ ⟨κ z.2, (ℓ ^ (3 / 2 : ℝ) * dens G (κ z.2))⁻¹ •
        regular_cut ℓ ρ Φ G χ (u z.1) (κ z.2)⟩ := by
    have := (continuous_snd.tendsto (t₀, Φ y₀)).eventually hev
    filter_upwards [nhdsWithin_le_nhds this] with z hz using hz z.1
  exact he.congr_of_eventuallyEq hev' (hev.self_of_nhds t₀)

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

variable {𝓜 : EnergyModel M} {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V}
    {J : 𝓜.H →L[ℝ] 𝓜.H} {F N D' : ℝ → 𝓜.H →L[ℝ] 𝓜.H} {U : 𝓜.V ≃ₗᵢ[ℝ] 𝓜.H} (hS : IsHeat 𝓜 S D)
    (hF : IsRootFlow J F N D') (hU : ∀ v, 𝓜.j v = J (U v))
include hS hF hU

/-- A path of solenoidal fields that is smooth in time at every level is smooth in time and
space. -/
theorem regular_joint {T : ℝ} {w : ℝ → Sol M}
    (hw : ∀ m : ℕ, ∃ y : ℝ → 𝓜.H, ContDiffOn ℝ ∞ y (Ico 0 T) ∧
      ∀ t ∈ Ico 0 T, 𝓜.toH (w t) = (J ^ m) (y t)) : JointSmooth (Ico 0 T) fun t => (w t).1 := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  obtain ⟨n, q, ℓ, A, Φ, G, hθ, hch, hcov⟩ := exists_atlas (M := M) (θ := 1 / 100) (by norm_num)
  obtain ⟨i, y₀, hy₀, hx⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ x₀ : x₀ ∈ ⋃ i, Φ i '' ball 0 1)
  have hy : y₀ ∈ ball (0 : E) 8 := ball_subset_ball (by norm_num) hy₀
  have himg : Φ i '' ball 0 8 ∈ 𝓝 x₀ :=
    ((hch i).isOpen_image _ subset_rfl isOpen_ball).mem_nhds ⟨y₀, hy, hx⟩
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) x₀).mem_iff.1 himg
  have hsm := χ.contMDiff
  have hL := regular_path_joint (uniqueDiffOn_Ico 0 T) 𝓜.toH (fun m => J ^ m)
    (regular_cutL ℓ 8 (Φ i) (G i) χ)
    (fun u => regular_cut_smooth (hch i) hsm hχ u.2.1) (fun u => regular_cut_support (hch i) hχ u.1)
    (fun m => level_dense hS hF hU m)
    (fun m k hk => regular_cut_bound hS hF hU (hch i) hθ hsm hχ m k hk) hw
  have h1 := regular_local_smooth (hch i) (u := fun t => (w t).1) (χ := χ) hL hy
    (by rw [hx]; exact χ.eventuallyEq_one) ht₀
  rw [hx] at h1
  exact h1

end ClosedNS
