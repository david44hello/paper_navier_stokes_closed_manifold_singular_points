-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Joint
public import ClosedNS.Elliptic
public import ClosedNS.Pressure.Near

/-!
# Fields orthogonal to all solenoidal fields are gradients

A smooth field that is orthogonal in `L²` to all smooth solenoidal fields is the gradient of a smooth
function. If the field is smooth in time and space, the function can be chosen smooth in both.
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

variable [CompactSpace M] [T2Space M]

/-- The potentials near two points agree where both are defined. -/
theorem pressure_agree {F : VF M} {S : (M → ℝ) →ₗ[ℝ] VF M} {W W' : Set M} (hW : IsOpen W)
    (hW' : IsOpen W') {q q' : M → ℝ} (hq : ContinuousOn q W) (hq' : ContinuousOn q' W')
    (h : ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → tsupport f ⊆ W →
      - l2In F (S f) = ∫ x, q x * f x ∂(vol M))
    (h' : ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → tsupport f ⊆ W' →
      - l2In F (S f) = ∫ x, q' x * f x ∂(vol M)) : EqOn q q' (W ∩ W') := by
  have := vol_finite (M := M)
  have := vol_open_pos (M := M)
  have hU := hW.inter hW'
  have h1 : ∀ᵐ x ∂(vol M), x ∈ W ∩ W' → q x - q' x = 0 := by
    refine hU.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 3)
      (((hq.mono inter_subset_left).sub (hq'.mono inter_subset_right)).locallyIntegrableOn
        hU.measurableSet) fun f hf _ hfU => ?_
    have h2 := h f hf (hfU.trans inter_subset_left)
    rw [h' f hf (hfU.trans inter_subset_right)] at h2
    have h3 := pressure_cont_mul hW hq hf.continuous (hfU.trans inter_subset_left)
    have h4 := pressure_cont_mul hW' hq' hf.continuous (hfU.trans inter_subset_right)
    have h5 : ∀ x, f x • (q x - q' x) = q x * f x - q' x * f x := fun x => by
      rw [smul_eq_mul]
      ring
    simp_rw [h5]
    rw [integral_sub (volume_integrable h3) (volume_integrable h4), h2, sub_self]
  exact Measure.eqOn_open_of_ae_eq (μ := vol M)
    ((ae_restrict_iff' hU.measurableSet).2 (h1.mono fun x hx hxU => sub_eq_zero.1 (hx hxU)))
    hU (hq.mono inter_subset_left) (hq'.mono inter_subset_right)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
theorem pressure_grad_congr {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) : grad f x = grad g x := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_grad, inner_grad, mvfderiv, mvfderiv, h.mfderiv_eq, h.eq_of_nhds]
  rfl

/-- A smooth path of fields orthogonal to the solenoidal fields has a potential that is smooth in
time and space. -/
theorem pressure_exists {T : ℝ} {F : ℝ → VF M} (hF : JointSmooth (Ico 0 T) F)
    (h : ∀ t ∈ Ico 0 T, ∀ φ : Sol M, l2In (F t) φ.1 = 0) :
    ∃ p : ℝ → M → ℝ, JointSmoothFun (Ico 0 T) p ∧ ∀ t ∈ Ico 0 T, ∀ x, F t x = grad (p t) x := by
  obtain ⟨S, hS, hS'⟩ := pressure_section (M := M)
  choose W hW hxW q hq hq' using fun x₀ : M => pressure_near x₀ hF h hS hS'
  have key : ∀ t ∈ Ico 0 T, ∀ x₀, ∀ x ∈ W x₀, q x t x = q x₀ t x := fun t ht x₀ x hx =>
    pressure_agree (hW x) (hW x₀) (hq' x t ht).1 (hq' x₀ t ht).1 (hq' x t ht).2.2
      (hq' x₀ t ht).2.2 ⟨hxW x, hx⟩
  refine ⟨fun t x => q x t x, ?_, fun t ht x => ?_⟩
  · rintro ⟨t, x₀⟩ ⟨ht, -⟩
    have h1 : Ico 0 T ×ˢ W x₀ ∈ 𝓝[Ico 0 T ×ˢ univ] (t, x₀) := by
      filter_upwards [joint_eventually (J := Ico 0 T) (z := (t, x₀))
        ((hW x₀).mem_nhds (hxW x₀))] with w hw using ⟨hw.1, hw.2⟩
    refine ((hq x₀ (t, x₀) ⟨ht, hxW x₀⟩).mono_of_mem_nhdsWithin h1).congr_of_eventuallyEq ?_ rfl
    filter_upwards [h1] with w hw using key w.1 hw.1 x₀ w.2 hw.2
  · rw [(hq' x t ht).2.1 x (hxW x)]
    refine pressure_grad_congr ?_
    filter_upwards [(hW x).mem_nhds (hxW x)] with y hy using (key t ht x y hy).symm

theorem exists_potential {F : VF M} (hF : IsSmooth F) (h : ∀ φ : Sol M, l2In F φ.1 = 0) :
    ∃ p : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p ∧ ∀ x, F x = grad p x := by
  obtain ⟨p, hp, hp'⟩ := pressure_exists (T := 1) (regular_const hF) fun _ _ => h
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  exact ⟨p 0, regular_fun_slice hp h0, hp' 0 h0⟩

theorem exists_pressure {T : ℝ} {F : ℝ → VF M} (hF : JointSmooth (Ico 0 T) F)
    (h : ∀ t ∈ Ico 0 T, ∀ φ : Sol M, l2In (F t) φ.1 = 0) :
    ∃ p : ℝ → M → ℝ, JointSmoothFun (Ico 0 T) p ∧ ∀ t ∈ Ico 0 T, ∀ x, F t x = grad (p t) x :=
  pressure_exists hF h

end ClosedNS
