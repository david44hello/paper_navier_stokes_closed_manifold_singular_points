-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Rates.Push

/-!
# The sum of the moved fields away from the centers

Every point that is not a center has a neighborhood in which the sum of the moved cutoff fields
and its covariant derivative are bounded, uniformly in time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- A family of fields and their covariant derivatives are bounded on a set by one constant. -/
def rates_Bounded (O : Set M) (u : ℝ → VF M) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ico (0 : ℝ) 1, ∀ x ∈ O, nablaSq (u s) x ≤ ENNReal.ofReal B ∧ ‖u s x‖ ≤ B

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
theorem rates_bounded_mono {O O' : Set M} (h : O ⊆ O') {u : ℝ → VF M} (hu : rates_Bounded O' u) :
    rates_Bounded O u := by
  obtain ⟨B, hB, hb⟩ := hu
  exact ⟨B, hB, fun s hs x hx => hb s hs x (h hx)⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
theorem rates_bounded_add {O : Set M} {u v : ℝ → VF M} (hu : ∀ s ∈ Ico (0 : ℝ) 1, IsSmooth (u s))
    (hv : ∀ s ∈ Ico (0 : ℝ) 1, IsSmooth (v s)) (h : rates_Bounded O u) (h' : rates_Bounded O v) :
    rates_Bounded O fun s => u s + v s := by
  obtain ⟨B, hB, hb⟩ := h
  obtain ⟨B', hB', hb'⟩ := h'
  refine ⟨2 * B + 2 * B', by positivity, fun s hs x hx => ⟨?_, ?_⟩⟩
  · refine (rates_nablaSq_add (hu s hs) (hv s hs) x).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul two_pos.le,
      ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
    gcongr
    exacts [(hb s hs x hx).1, (hb' s hs x hx).1]
  · refine (norm_add_le (u s x) (v s x)).trans ?_
    linarith [(hb s hs x hx).2, (hb' s hs x hx).2]

/-- The field moved from one chart is bounded near every point that is not its center. -/
theorem rates_push_bounded {p : M} {ℓ ρ A R Cc : ℝ} {Φ : E → M} {G : E → E →L[ℝ] E}
    {P : Flat.Profile} {a : ℝ → E → E} (h : IsScaledChart p ℓ ρ A Φ G) (hR : R ≤ ρ)
    (ha : Flat.IsCutoff P Cc R a) {x : M} (hx : x ≠ p) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ rates_Bounded O fun s => push ℓ ρ Φ G (a s) := by
  obtain ⟨C, hC, hn⟩ := chart_nablaSq (M := M)
  obtain ⟨U, W, hU, hW, hxU, hpW, hUW⟩ := t2_separation hx
  have hρ := h.radius_pos
  have hcont : ContinuousAt Φ 0 :=
    h.smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hpre : Φ ⁻¹' W ∈ 𝓝 (0 : E) :=
    hcont.preimage_mem_nhds (hW.mem_nhds (by rw [h.center]; exact hpW))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hl := h.scale_pos
  have hsub : ball (0 : E) R ⊆ ball 0 ρ := ball_subset_ball hR
  set b₁ : ℝ := 5 * ℓ⁻¹ * (|Cc| * δ⁻¹) ^ 2 with hb₁
  set b₂ : ℝ := C * ℓ⁻¹ ^ 3 * ((|Cc| * δ⁻¹ ^ 2) ^ 2 + (A * ℓ) ^ 2 * (|Cc| * δ⁻¹) ^ 2) with hb₂
  have hb₁0 : 0 ≤ b₁ := by positivity
  have hb₂0 : 0 ≤ b₂ := by positivity
  refine ⟨U, hU, hxU, b₁ + 1 + b₂, by positivity, fun s hs z hz => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := rates_push h hR (ha.test s hs.2)
  beta_reduce
  by_cases hzi : z ∈ Φ '' ball 0 R
  swap
  · refine ⟨?_, ?_⟩
    · rw [h4 z hzi]
      exact zero_le
    · rw [h2 z hzi, norm_zero]
      positivity
  obtain ⟨y, hy, rfl⟩ := hzi
  have hyδ : δ ≤ ‖y‖ := by
    by_contra hlt
    exact Set.disjoint_left.1 hUW hz (hball (mem_ball_zero_iff.2 (not_le.1 hlt)))
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hδ.trans_le hyδ)
  obtain ⟨h5, h6⟩ := ha.bound s hs.2 y hy0
  have h7 : ‖y‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hyδ
  have h8 : ‖a s y‖ ≤ |Cc| * δ⁻¹ := h5.trans (by gcongr; exact le_abs_self Cc)
  have h9 : ‖Flat.grad (a s) y‖ ≤ |Cc| * δ⁻¹ ^ 2 := h6.trans (by gcongr; exact le_abs_self Cc)
  constructor
  · have h10 := (hn p ℓ ρ A Φ G h _ h1.1 y (hsub hy)).1
    rw [h3 y (hsub hy), rates_grad_congr isOpen_ball h3 (hsub hy)] at h10
    refine h10.trans (ENNReal.ofReal_le_ofReal ?_)
    have h11 : C * ℓ⁻¹ ^ 3 * (‖Flat.grad (a s) y‖ ^ 2 + (A * ℓ) ^ 2 * ‖a s y‖ ^ 2) ≤ b₂ := by
      rw [hb₂]
      gcongr
    linarith
  · have h10 := (rates_chart_norm h (push ℓ ρ Φ G (a s)) (hsub hy)).2
    rw [h3 y (hsub hy)] at h10
    have h11 : 5 * ℓ⁻¹ * ‖a s y‖ ^ 2 ≤ b₁ := by
      rw [hb₁]
      gcongr
    nlinarith [sq_nonneg (‖push ℓ ρ Φ G (a s) (Φ y)‖ - 1)]

variable {N : ℕ} {p : Fin N → M} {Φ : Fin N → E → M} {G : Fin N → E → E →L[ℝ] E}

/-- The sum of the moved fields is bounded near every point that is not a center. -/
theorem rates_total_bounded {ℓ ρ A R Cc : ℝ} {P : Flat.Profile} {a : ℝ → E → E}
    (h : ∀ j, IsScaledChart (p j) ℓ ρ A (Φ j) (G j)) (hR : R ≤ ρ) (ha : Flat.IsCutoff P Cc R a)
    {x : M} (hx : x ∉ range p) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ rates_Bounded O fun s => rates_total ℓ ρ Φ G (a s) := by
  have h1 := fun j => rates_push_bounded (h j) hR ha fun hj => hx ⟨j, hj.symm⟩
  choose O hO hxO hb using h1
  refine ⟨⋂ j, O j, isOpen_iInter_of_finite hO, mem_iInter.2 hxO, ?_⟩
  have hs : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, push ℓ ρ (Φ j) (G j) (a s) ∈ Sol M := fun j s hs =>
    (rates_push (h j) hR (ha.test s hs.2)).1
  have key : ∀ t : Finset (Fin N),
      rates_Bounded (⋂ j, O j) fun s => ∑ j ∈ t, push ℓ ρ (Φ j) (G j) (a s) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨0, le_rfl, fun s _ y _ => ⟨?_, by simp⟩⟩
      beta_reduce
      rw [Finset.sum_empty, nablaSq, volume_nabla_zero]
      simp
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact rates_bounded_add (fun s hs' => (hs i s hs').1)
        (fun s hs' => (Submodule.sum_mem (Sol M) fun j _ => hs j s hs').1)
        (rates_bounded_mono (iInter_subset O i) (hb i)) ih
  exact key Finset.univ

end ClosedNS
