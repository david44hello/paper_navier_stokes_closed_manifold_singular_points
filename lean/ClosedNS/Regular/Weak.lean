-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Model

/-!
# The integral equation and its weak form

For a continuous path in `V` the integral equation is equivalent to the weak form of the
equations, tested with smooth solenoidal fields. The weak form does not contain the heat flow.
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

variable [MeasurableSpace M] [BorelSpace M]

variable {𝓜 : EnergyModel M} {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V} {Q Q' : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V}
  {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {Z Z' : 𝓜.V →L[ℝ] 𝓜.V}

theorem regular_dense {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : 𝓜.V → Y}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ u : Sol M, f (𝓜.toV u) = g (𝓜.toV u))
    (x : 𝓜.V) : f x = g x :=
  congrFun (𝓜.dense_toV.equalizer hf hg (funext h)) x

/-- An element of `V` is determined by its products with smooth solenoidal fields. -/
theorem regular_ext {a b : 𝓜.V} (h : ∀ φ : Sol M, ⟪a, 𝓜.toV φ⟫_ℝ = ⟪b, 𝓜.toV φ⟫_ℝ) : a = b :=
  ext_inner_right ℝ (regular_dense (f := fun z => ⟪a, z⟫_ℝ) (g := fun z => ⟪b, z⟫_ℝ)
    (by fun_prop) (by fun_prop) h)

theorem regular_source_unique (h : IsSource 𝓜 Q) (h' : IsSource 𝓜 Q') : Q = Q' := by
  have h1 : ∀ u w : Sol M, Q (𝓜.toV u) (𝓜.toV w) = Q' (𝓜.toV u) (𝓜.toV w) := fun u w =>
    regular_ext fun φ => by rw [h, h']
  have h2 : ∀ (u : Sol M) (y : 𝓜.V), Q (𝓜.toV u) y = Q' (𝓜.toV u) y := fun u y =>
    regular_dense (Q (𝓜.toV u)).continuous (Q' (𝓜.toV u)).continuous (h1 u) y
  ext x y
  exact regular_dense (f := fun x => Q x y) (g := fun x => Q' x y)
      (by fun_prop) (by fun_prop) (fun u => h2 u y) x

theorem regular_zero_unique (h : IsZeroOrder 𝓜 c Z) (h' : IsZeroOrder 𝓜 c Z') : Z = Z' := by
  ext x
  exact regular_dense Z.continuous Z'.continuous (fun u => regular_ext fun φ => by rw [h, h']) x

/-- A strongly continuous family applied to a continuous path. -/
theorem regular_family_cont {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ → X →L[ℝ] X} (hF : ∀ t, 0 < t → ‖F t‖ ≤ t⁻¹)
    (hc : ∀ x, ContinuousOn (fun t => F t x) (Ioi 0)) {g : ℝ → X} {t : ℝ}
    (hg : ContinuousOn g (Ico 0 t)) : ContinuousOn (fun s => F (t - s) (g s)) (Ico 0 t) := by
  intro s₀ hs₀
  have hpos : 0 < t - s₀ := sub_pos.2 hs₀.2
  have hlim : Tendsto (fun s => t - s) (𝓝[Ico 0 t] s₀) (𝓝[Ioi 0] (t - s₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.sub continuous_id).tendsto s₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.2 hs.2
  have h1 : Tendsto (fun s => F (t - s) (g s₀)) (𝓝[Ico 0 t] s₀) (𝓝 (F (t - s₀) (g s₀))) :=
    (hc (g s₀) (t - s₀) hpos).tendsto.comp hlim
  have h2 : Tendsto (fun s => F (t - s) (g s - g s₀)) (𝓝[Ico 0 t] s₀) (𝓝 0) := by
    have h3 : Tendsto (fun s => (t - s)⁻¹ * ‖g s - g s₀‖) (𝓝[Ico 0 t] s₀) (𝓝 0) := by
      have h4 : Tendsto (fun s => (t - s)⁻¹) (𝓝[Ico 0 t] s₀) (𝓝 (t - s₀)⁻¹) :=
        (hlim.mono_right nhdsWithin_le_nhds).inv₀ hpos.ne'
      have h5 : Tendsto (fun s => ‖g s - g s₀‖) (𝓝[Ico 0 t] s₀) (𝓝 0) := by
        have := ((hg s₀ hs₀).tendsto.sub_const (g s₀)).norm
        simpa using this
      simpa using h4.mul h5
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    exact hF _ (sub_pos.2 hs.2)
  have h6 := h2.add h1
  rw [zero_add] at h6
  refine h6.congr fun s => ?_
  rw [map_sub, sub_add_cancel]

variable [CompactSpace M] [T2Space M]

theorem regular_source_bound (hS : IsHeat 𝓜 S D) (hQ : IsSource 𝓜 Q) : ∃ C : ℝ, 0 < C ∧
    ∀ t, 0 < t → ∀ v w, ‖D t (Q v w)‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖v‖ * ‖w‖ := by
  obtain ⟨Q₁, C, h1, hC, h2⟩ := exists_source 𝓜 hS
  rw [regular_source_unique hQ h1]
  exact ⟨C, hC, h2⟩

theorem regular_zero_bound (hS : IsHeat 𝓜 S D) (hc : SmoothEndo c) (hZ : IsZeroOrder 𝓜 c Z) :
    ∃ (Z₀ : 𝓜.V →L[ℝ] 𝓜.H) (C : ℝ), 0 < C ∧ (∀ v w, ⟪Z v, w⟫_ℝ = ⟪Z₀ v, 𝓜.j w⟫_ℝ) ∧
      ∀ t, 0 < t → ∀ v, ‖D t (Z v)‖ ≤ C * t ^ (-(1 / 2) : ℝ) * ‖v‖ := by
  obtain ⟨Z₁, Z₀, C, h1, hC, h2, h3⟩ := exists_zeroOrder 𝓜 hS hc
  rw [regular_zero_unique hZ h1]
  exact ⟨Z₀, C, hC, h2, h3⟩

variable {T : ℝ} {v : ℝ → 𝓜.V}

theorem regular_rhs_cont (hv : ContinuousOn v (Ico 0 T)) :
    ContinuousOn (fun s => Q (v s) (v s) + Z (v s)) (Ico 0 T) :=
  ((Q.continuous.comp_continuousOn hv).clm_apply hv).add (Z.continuous.comp_continuousOn hv)

/-- The integral in the integral equation converges in `V`. -/
theorem regular_integrand (hS : IsHeat 𝓜 S D) (hQ : IsSource 𝓜 Q) (hc : SmoothEndo c)
    (hZ : IsZeroOrder 𝓜 c Z) (hv : ContinuousOn v (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    IntervalIntegrable (fun s => D (t - s) (Q (v s) (v s) + Z (v s))) volume 0 t := by
  obtain ⟨C₁, hC₁, h1⟩ := regular_source_bound hS hQ
  obtain ⟨Z₀, C₂, hC₂, -, h2⟩ := regular_zero_bound hS hc hZ
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv.mono hsub)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, ht.1⟩)
  have hcont := regular_family_cont hS.D_norm hS.D_cont (t := t)
    ((regular_rhs_cont (Q := Q) (Z := Z) hv).mono (Ico_subset_Icc_self.trans hsub))
  have hr : ∀ r : ℝ, -1 < r → IntervalIntegrable (fun s => (t - s) ^ r) volume 0 t := by
    intro r hr
    have := (intervalIntegral.intervalIntegrable_rpow' (a := t) (b := 0) hr).comp_sub_left t
    simpa using this
  have hdom : IntervalIntegrable (fun s => C₁ * K * K * (t - s) ^ (-(3 / 4) : ℝ)
      + C₂ * K * (t - s) ^ (-(1 / 2) : ℝ)) volume 0 t :=
    ((hr _ (by norm_num)).const_mul _).add ((hr _ (by norm_num)).const_mul _)
  refine hdom.mono_fun ?_ ?_
  · rw [uIoc_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
    exact (hcont.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
  · rw [uIoc_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
    have hpos : 0 < t - s := sub_pos.2 hs.2
    have hKs := hK s ⟨hs.1.le, hs.2.le⟩
    have e1 : ‖D (t - s) (Q (v s) (v s))‖ ≤ C₁ * K * K * (t - s) ^ (-(3 / 4) : ℝ) := by
      refine (h1 _ hpos _ _).trans ?_
      calc C₁ * (t - s) ^ (-(3 / 4) : ℝ) * ‖v s‖ * ‖v s‖
          ≤ C₁ * (t - s) ^ (-(3 / 4) : ℝ) * K * K := by gcongr
        _ = _ := by ring
    have e2 : ‖D (t - s) (Z (v s))‖ ≤ C₂ * K * (t - s) ^ (-(1 / 2) : ℝ) := by
      refine (h2 _ hpos _).trans ?_
      calc C₂ * (t - s) ^ (-(1 / 2) : ℝ) * ‖v s‖ ≤ C₂ * (t - s) ^ (-(1 / 2) : ℝ) * K := by gcongr
        _ = _ := by ring
    change ‖D (t - s) (Q (v s) (v s) + Z (v s))‖ ≤ _
    rw [map_add]
    exact ((norm_add_le _ _).trans (add_le_add e1 e2)).trans (le_abs_self _)

theorem regular_ae_ne (t : ℝ) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
  simp [ae_iff, measure_singleton]

theorem regular_tested_int (hS : IsHeat 𝓜 S D) (hQ : IsSource 𝓜 Q) (hc : SmoothEndo c)
    (hZ : IsZeroOrder 𝓜 c Z) (hv : ContinuousOn v (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T)
    (y : 𝓜.V) :
    ⟪S t (v 0) + ∫ s in (0 : ℝ)..t, D (t - s) (Q (v s) (v s) + Z (v s)), y⟫_ℝ
      = ⟪S t (v 0), y⟫_ℝ
        + ∫ s in (0 : ℝ)..t, innerSL ℝ (Q (v s) (v s) + Z (v s)) (D (t - s) y) := by
  rw [inner_add_left]
  congr 1
  have h1 := (innerSL ℝ y).intervalIntegral_comp_comm (regular_integrand hS hQ hc hZ hv ht)
  rw [innerSL_apply_apply, real_inner_comm] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [regular_ae_ne t] with s hs hst
  rw [uIoc_of_le ht.1] at hst
  have hpos : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hst.2 hs)
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm, hS.D_symm _ hpos]

/-- For a continuous path the integral equation is equivalent to the weak form. -/
theorem regular_mild_iff (hS : IsHeat 𝓜 S D) (hQ : IsSource 𝓜 Q) (hc : SmoothEndo c)
    (hZ : IsZeroOrder 𝓜 c Z) (hv : ContinuousOn v (Ico 0 T)) :
    (∀ t ∈ Ico 0 T, v t = S t (v 0)
      + ∫ s in (0 : ℝ)..t, D (t - s) (Q (v s) (v s) + Z (v s))) ↔
    ∀ φ : Sol M, ∀ t ∈ Ico 0 T, ⟪𝓜.j (v t), 𝓜.toH φ⟫_ℝ - ⟪𝓜.j (v 0), 𝓜.toH φ⟫_ℝ
      = ∫ s in (0 : ℝ)..t, (⟪Q (v s) (v s) + Z (v s), 𝓜.toV φ⟫_ℝ - ⟪v s, 𝓜.toV φ⟫_ℝ) := by
  have key : ∀ b ∈ Ico 0 T, _ := fun b hb => hS.weak_iff b v
    (fun s => innerSL ℝ (Q (v s) (v s) + Z (v s))) hb.1
    (hv.mono fun s hs => ⟨hs.1, hs.2.trans_lt hb.2⟩)
    ((innerSL ℝ).continuous.comp_continuousOn ((regular_rhs_cont hv).mono
      fun s hs => ⟨hs.1, hs.2.trans_lt hb.2⟩))
  constructor
  · intro h φ t ht
    refine (key t ht).2 (fun ψ s hs => ?_) φ t ⟨ht.1, le_rfl⟩
    have hs' : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
    rw [← regular_tested_int hS hQ hc hZ hv hs', ← h s hs']
  · intro h t ht
    refine regular_ext fun ψ => ?_
    rw [regular_tested_int hS hQ hc hZ hv ht]
    exact (key t ht).1 (fun φ s hs => h φ s ⟨hs.1, hs.2.trans_lt ht.2⟩) ψ t ⟨ht.1, le_rfl⟩

end ClosedNS
