-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pressure
public import ClosedNS.Regular.Unique
public import ClosedNS.Regular.Weak

/-!
# The weak form and the pointwise equations

For a path of fields that is smooth in time and space the weak form of the equations holds if
and only if the classical equations hold with some pressure.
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

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {𝓜 : EnergyModel M} {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V}
  {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {Z : 𝓜.V →L[ℝ] 𝓜.V}
  {T : ℝ} {u w : ℝ → VF M}

theorem regular_ofField {a : VF M} (ha : a ∈ Sol M) : 𝓜.ofField a = 𝓜.toV ⟨a, ha⟩ := dite_eq_left ha

theorem regular_toH_inj {a b : Sol M} (h : 𝓜.toH a = 𝓜.toH b) : a = b := by
  have h1 : l2In (a - b).1 (a - b).1 = 0 := by
    rw [← 𝓜.inner_toH, map_sub, h, sub_self, inner_zero_left]
  exact sub_eq_zero.1 (Subtype.ext (regular_eq_zero (a - b).2.1 h1))

/-- The right side of the weak form for a smooth solenoidal field. -/
theorem regular_rhs (hQ : IsSource 𝓜 Q) (hZ : IsZeroOrder 𝓜 c Z) (a φ : Sol M) :
    ⟪Q (𝓜.toV a) (𝓜.toV a) + Z (𝓜.toV a), 𝓜.toV φ⟫_ℝ - ⟪𝓜.toV a, 𝓜.toV φ⟫_ℝ
      = - l2In (fun x => nabla a.1 x (a.1 x)) φ.1 - h1In a.1 φ.1
        + l2In (fun x => c x (a.1 x)) φ.1 := by
  have h1 := regular_transport a.2.1 φ.2.1 φ.2.2
  rw [inner_add_left, hQ, hZ, 𝓜.inner_toV, ← h1]
  simp only [l2In]
  ring

theorem regular_h1_cont (hu : JointSmooth (Ico 0 T) u) (hw : JointSmooth (Ico 0 T) w)
    (hd : ∀ t ∈ Ico 0 T, ∀ x, divg (u t) x = 0) :
    ContinuousOn (fun s => h1In (u s) (w s)) (Ico 0 T) := by
  have h1 := (regular_l2In_cont (regular_joint_codiff hu hd) hw).add (regular_l2In_cont hu hw)
  exact h1.congr fun t ht => regular_h1In (hu.slice ht) (hw.slice ht)

/-- A smooth path of solenoidal fields is continuous in `V`. -/
theorem regular_ofField_cont (hu : JointSmooth (Ico 0 T) u)
    (hd : ∀ t ∈ Ico 0 T, ∀ x, divg (u t) x = 0) :
    ContinuousOn (fun t => 𝓜.ofField (u t)) (Ico 0 T) := by
  intro t ht
  have hsol : ∀ s ∈ Ico 0 T, u s ∈ Sol M := fun s hs => ⟨hu.slice hs, hd s hs⟩
  set g : ℝ → ℝ := fun s => h1In (u s) (u s) - 2 * h1In (u s) (u t) + h1In (u t) (u t) with hg
  have hgc : ContinuousOn g (Ico 0 T) :=
    ((regular_h1_cont hu hu hd).sub (continuousOn_const.mul
      (regular_h1_cont hu (regular_const (hu.slice ht)) hd))).add continuousOn_const
  have h1 : Tendsto (fun s => √(g s)) (𝓝[Ico 0 T] t) (𝓝 0) := by
    have h2 := (hgc t ht).tendsto.sqrt
    have h3 : g t = 0 := by simp only [hg]; ring
    rwa [h3, Real.sqrt_zero] at h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (h1.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h4 : g s = ‖𝓜.ofField (u s) - 𝓜.ofField (u t)‖ ^ 2 := by
    rw [regular_ofField (hsol s hs), regular_ofField (hsol t ht), norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, 𝓜.inner_toV, 𝓜.inner_toV,
      𝓜.inner_toV]
  rw [h4, Real.sqrt_sq (norm_nonneg _)]

theorem regular_l2_deriv (hu : JointSmooth (Ico 0 T) u) {φ : VF M} (hφ : IsSmooth φ) {t : ℝ}
    (ht : t ∈ Ico 0 T) : HasDerivWithinAt (fun s => l2In (u s) φ)
      (l2In (fun x => derivWithin (fun s => u s x) (Ico 0 T) t) φ) (Ico 0 T) t := by
  have h := regular_l2In_deriv hu (regular_const hφ) ht
  have h0 : l2In (u t) (fun x => derivWithin (fun _ : ℝ => φ x) (Ico 0 T) t) = 0 := by
    simp [l2In]
  rwa [h0, add_zero] at h

/-- The classical equations give the weak form. -/
theorem regular_classical_weak (hQ : IsSource 𝓜 Q) (hZ : IsZeroOrder 𝓜 c Z)
    (hu : JointSmooth (Ico 0 T) u) (hd : ∀ t ∈ Ico 0 T, ∀ x, divg (u t) x = 0)
    (hm : ∀ φ : Sol M, ∀ t ∈ Ico 0 T, l2In (fun x => derivWithin (fun s => u s x) (Ico 0 T) t) φ.1
      = - l2In (fun x => nabla (u t) x (u t x)) φ.1 - h1In (u t) φ.1
        + l2In (fun x => c x (u t x)) φ.1) {v : ℝ → 𝓜.V} (hvu : ∀ t, v t = 𝓜.ofField (u t))
    (φ : Sol M) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ⟪𝓜.j (v t), 𝓜.toH φ⟫_ℝ - ⟪𝓜.j (v 0), 𝓜.toH φ⟫_ℝ
      = ∫ s in (0 : ℝ)..t, (⟪Q (v s) (v s) + Z (v s), 𝓜.toV φ⟫_ℝ - ⟪v s, 𝓜.toV φ⟫_ℝ) := by
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hsol : ∀ s ∈ Ico 0 T, u s ∈ Sol M := fun s hs => ⟨hu.slice hs, hd s hs⟩
  have hv : ContinuousOn v (Ico 0 T) := by
    have := regular_ofField_cont (𝓜 := 𝓜) hu hd
    exact this.congr fun s _ => hvu s
  have e1 : ∀ s ∈ Ico 0 T, ⟪𝓜.j (v s), 𝓜.toH φ⟫_ℝ = l2In (u s) φ.1 := by
    intro s hs
    rw [hvu, regular_ofField (hsol s hs), 𝓜.j_toV, 𝓜.inner_toH]
  rw [e1 t ht, e1 0 (hsub ⟨le_rfl, ht.1⟩)]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs => ((regular_l2_deriv hu φ.2.1 (hsub hs)).continuousWithinAt).mono hsub)
    (fun s hs => ?_) ?_
  · have hs' : s ∈ Ico 0 T := hsub (Ioo_subset_Icc_self hs)
    have h1 := regular_l2_deriv hu φ.2.1 hs'
    rw [hm φ s hs', ← regular_rhs hQ hZ ⟨u s, hsol s hs'⟩ φ, ← regular_ofField (hsol s hs'),
      ← hvu] at h1
    exact h1.hasDerivAt (Ico_mem_nhds hs.1 (hs.2.trans ht.2))
  · refine ContinuousOn.intervalIntegrable_of_Icc ht.1 ?_
    exact ((regular_rhs_cont hv).inner continuousOn_const).sub (hv.inner continuousOn_const)
      |>.mono hsub

theorem regular_ftc {g : ℝ → ℝ} (hg : ContinuousOn g (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun r => ∫ s in (0 : ℝ)..r, g s) (g t) (Ico 0 T) t := by
  obtain ⟨b, hb, hbT⟩ := exists_between ht.2
  have hsub : Icc 0 b ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt hbT⟩
  have hmem : t ∈ Icc 0 b := ⟨ht.1, hb.le⟩
  have hfact : Fact (t ∈ Icc 0 b) := ⟨hmem⟩
  have hg' := hg.mono hsub
  have h1 : IntervalIntegrable g volume 0 t :=
    (hg'.mono (Icc_subset_Icc_right hb.le)).intervalIntegrable_of_Icc ht.1
  have h2 : StronglyMeasurableAtFilter g (𝓝[Icc 0 b] t) volume :=
    hg'.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have h3 : HasDerivWithinAt (fun r => ∫ s in (0 : ℝ)..r, g s) (g t) (Icc 0 b) t :=
    intervalIntegral.integral_hasDerivWithinAt_right h1 h2 (hg' t hmem)
  refine h3.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with s h4 h5
  exact ⟨h4.1, le_of_lt h5⟩

/-- The weak form gives the classical equations tested with solenoidal fields. -/
theorem regular_weak_tested (hQ : IsSource 𝓜 Q) (hZ : IsZeroOrder 𝓜 c Z)
    (hu : JointSmooth (Ico 0 T) u) (hsol : ∀ t, u t ∈ Sol M) {v : ℝ → 𝓜.V}
    (hv : ContinuousOn v (Ico 0 T)) (hvu : ∀ t ∈ Ico 0 T, v t = 𝓜.toV ⟨u t, hsol t⟩)
    (hw : ∀ φ : Sol M, ∀ t ∈ Ico 0 T, ⟪𝓜.j (v t), 𝓜.toH φ⟫_ℝ - ⟪𝓜.j (v 0), 𝓜.toH φ⟫_ℝ
      = ∫ s in (0 : ℝ)..t, (⟪Q (v s) (v s) + Z (v s), 𝓜.toV φ⟫_ℝ - ⟪v s, 𝓜.toV φ⟫_ℝ))
    (φ : Sol M) {t : ℝ} (ht : t ∈ Ico 0 T) :
    l2In (fun x => derivWithin (fun s => u s x) (Ico 0 T) t) φ.1
      = - l2In (fun x => nabla (u t) x (u t x)) φ.1 - h1In (u t) φ.1
        + l2In (fun x => c x (u t x)) φ.1 := by
  have h1 := regular_l2_deriv hu φ.2.1 ht
  have hgc : ContinuousOn (fun s => ⟪Q (v s) (v s) + Z (v s), 𝓜.toV φ⟫_ℝ - ⟪v s, 𝓜.toV φ⟫_ℝ)
      (Ico 0 T) :=
    ((regular_rhs_cont hv).inner continuousOn_const).sub (hv.inner continuousOn_const)
  have h2 := (regular_ftc hgc ht).const_add ⟪𝓜.j (v 0), 𝓜.toH φ⟫_ℝ
  have e1 : ∀ s ∈ Ico 0 T, l2In (u s) φ.1 = ⟪𝓜.j (v 0), 𝓜.toH φ⟫_ℝ
      + ∫ r in (0 : ℝ)..s, (⟪Q (v r) (v r) + Z (v r), 𝓜.toV φ⟫_ℝ - ⟪v r, 𝓜.toV φ⟫_ℝ) := by
    intro s hs
    rw [← hw φ s hs, hvu s hs, 𝓜.j_toV, 𝓜.inner_toH]
    ring
  have h3 := h2.congr e1 (e1 t ht)
  have h4 := (uniqueDiffOn_Ico 0 T t ht).eq_deriv _ h1 h3
  rw [h4, hvu t ht]
  exact regular_rhs hQ hZ ⟨u t, hsol t⟩ φ

/-- Equations tested with solenoidal fields hold pointwise with a smooth pressure. -/
theorem regular_pressure (hc : SmoothEndo c) (hu : JointSmooth (Ico 0 T) u)
    (hd : ∀ t ∈ Ico 0 T, ∀ x, divg (u t) x = 0)
    (hm : ∀ φ : Sol M, ∀ t ∈ Ico 0 T, l2In (fun x => derivWithin (fun s => u s x) (Ico 0 T) t) φ.1
      = - l2In (fun x => nabla (u t) x (u t x)) φ.1 - h1In (u t) φ.1
        + l2In (fun x => c x (u t x)) φ.1) :
    ∃ p : ℝ → M → ℝ, JointSmoothFun (Ico 0 T) p ∧ ∀ t ∈ Ico 0 T, ∀ x,
      derivWithin (fun s => u s x) (Ico 0 T) t + nabla (u t) x (u t x)
        + (codiff (rot (u t)) x + u t x - c x (u t x)) + grad (p t) x = 0 := by
  have hN := hu.nabla hu
  have hK := regular_joint_codiff hu hd
  have hcu := hu.endo hc
  have hD := hu.deriv
  have h1 : JointSmooth (Ico 0 T) fun t x => derivWithin (fun s => u s x) (Ico 0 T) t
      + nabla (u t) x (u t x) := hD.add hN
  have h2 : JointSmooth (Ico 0 T) fun t x => codiff (rot (u t)) x + u t x := hK.add hu
  have h3 : JointSmooth (Ico 0 T) fun t x => codiff (rot (u t)) x + u t x - c x (u t x) :=
    regular_sub h2 hcu
  have h4 : JointSmooth (Ico 0 T) fun t x => derivWithin (fun s => u s x) (Ico 0 T) t
      + nabla (u t) x (u t x) + (codiff (rot (u t)) x + u t x - c x (u t x)) := h1.add h3
  have h5 : JointSmooth (Ico 0 T) fun t x => - (derivWithin (fun s => u s x) (Ico 0 T) t
      + nabla (u t) x (u t x) + (codiff (rot (u t)) x + u t x - c x (u t x))) := regular_neg h4
  obtain ⟨p, hp, hpF⟩ := exists_pressure h5 fun t ht φ => by
    have hφ := φ.2.1
    rw [regular_l2_neg, regular_l2_add (h1.slice ht) (h3.slice ht) hφ,
      regular_l2_add (hD.slice ht) (hN.slice ht) hφ, regular_l2_sub (h2.slice ht) (hcu.slice ht) hφ,
      regular_l2_add (hK.slice ht) (hu.slice ht) hφ, hm φ t ht, regular_h1In (hu.slice ht) hφ]
    ring
  refine ⟨p, hp, fun t ht x => ?_⟩
  rw [← hpF t ht x]
  exact add_neg_cancel _

end ClosedNS
