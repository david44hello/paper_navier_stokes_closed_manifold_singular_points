-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelSource
public import ClosedNS.Pressure
public import ClosedNS.Regular.Equation
public import ClosedNS.Regular.Local
public import ClosedNS.Regular.Root

/-!
# Solutions of the integral equation are smooth

The parts of Proposition 6.1 on local theory that the proof uses, for smooth solenoidal initial
velocities. A continuous solution of the integral equation in `V` is a classical solution with a
smooth pressure, classical solutions satisfy the integral equation, and two classical solutions with
the same initial velocity have the same velocity. Local existence is not stated here.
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

variable {𝓜 : EnergyModel M} {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V} {Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V}
  {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {Z : 𝓜.V →L[ℝ] 𝓜.V}

/-- The classical equations with viscosity one, where the viscous operator is `d* d + 1 - c`. -/
structure IsClassical (c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (T : ℝ)
    (u : ℝ → VF M) (p : ℝ → M → ℝ) : Prop where
  smooth_u : JointSmooth (Ico 0 T) u
  smooth_p : JointSmoothFun (Ico 0 T) p
  div_free : ∀ t ∈ Ico 0 T, ∀ x, divg (u t) x = 0
  momentum : ∀ t ∈ Ico 0 T, ∀ x, derivWithin (fun s => u s x) (Ico 0 T) t + nabla (u t) x (u t x)
    + (codiff (rot (u t)) x + u t x - c x (u t x)) + grad (p t) x = 0

/-- The integral equation in `V`. -/
def IsMild (S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V) (Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V) (Z : 𝓜.V →L[ℝ] 𝓜.V) (T : ℝ)
    (v : ℝ → 𝓜.V) : Prop :=
  ContinuousOn v (Ico 0 T) ∧ ∀ t ∈ Ico 0 T, v t = S t (v 0)
    + ∫ s in (0 : ℝ)..t, D (t - s) (Q (v s) (v s) + Z (v s))

theorem mild_classical (hS : IsHeat 𝓜 S D) (hQ : IsSource 𝓜 Q) (hc : SmoothEndo c)
    (hZ : IsZeroOrder 𝓜 c Z) {T : ℝ} {v : ℝ → 𝓜.V} (hv : IsMild S D Q Z T v) {u₀ : VF M}
    (h₀ : u₀ ∈ Sol M) (hv₀ : v 0 = 𝓜.ofField u₀) :
    ∃ (u : ℝ → VF M) (p : ℝ → M → ℝ), IsClassical c T u p ∧ (0 < T → u 0 = u₀) ∧
      ∀ t ∈ Ico 0 T, 𝓜.ofField (u t) = v t := by
  obtain ⟨hvc, hvm⟩ := hv
  have hv₀' : v 0 = 𝓜.toV ⟨u₀, h₀⟩ := by rw [hv₀, regular_ofField h₀]
  have hw := (regular_mild_iff hS hQ hc hZ hvc).1 hvm
  obtain ⟨S₁, D₁, J, F, N, D', U, hS₁, hF, hU, hlev⟩ := regular_levels hQ hc hZ hvc hv₀' hw
  have hex : ∀ t, ∃ a : Sol M, t ∈ Ico 0 T → 𝓜.toH a = 𝓜.j (v t) := by
    intro t
    by_cases ht : t ∈ Ico 0 T
    · obtain ⟨a, ha⟩ := level_smooth hS₁ hF hU (x := 𝓜.j (v t)) fun m => by
        obtain ⟨y, -, hy⟩ := hlev m
        exact ⟨y t, hy t ht⟩
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose a ha using hex
  have hva : ∀ t ∈ Ico 0 T, v t = 𝓜.toV (a t) := fun t ht =>
    𝓜.j_injective (by rw [𝓜.j_toV, ha t ht])
  have hu : JointSmooth (Ico 0 T) fun t => (a t).1 := by
    refine regular_joint hS₁ hF hU fun m => ?_
    obtain ⟨y, hy, hy'⟩ := hlev m
    exact ⟨y, hy, fun t ht => by rw [ha t ht, hy' t ht]⟩
  have hd : ∀ t ∈ Ico 0 T, ∀ x, divg (a t).1 x = 0 := fun t _ => (a t).2.2
  obtain ⟨p, hp, hpm⟩ := regular_pressure hc hu hd fun φ t ht =>
    regular_weak_tested hQ hZ hu (fun t => (a t).2) hvc hva hw φ ht
  refine ⟨fun t => (a t).1, p, ⟨hu, hp, hd, hpm⟩, fun hT => ?_, fun t ht => ?_⟩
  · have h1 : 𝓜.toH (a 0) = 𝓜.toH ⟨u₀, h₀⟩ := by
      rw [ha 0 ⟨le_rfl, hT⟩, hv₀', 𝓜.j_toV]
    exact congrArg Subtype.val (regular_toH_inj h1)
  · rw [regular_ofField (a t).2, hva t ht]

theorem classical_mild (hS : IsHeat 𝓜 S D) (hQ : IsSource 𝓜 Q) (hc : SmoothEndo c)
    (hZ : IsZeroOrder 𝓜 c Z) {T : ℝ} {u : ℝ → VF M} {p : ℝ → M → ℝ} (h : IsClassical c T u p) :
    IsMild S D Q Z T fun t => 𝓜.ofField (u t) := by
  have hvc := regular_ofField_cont (𝓜 := 𝓜) h.smooth_u h.div_free
  refine ⟨hvc, (regular_mild_iff hS hQ hc hZ hvc).2 fun φ t ht => ?_⟩
  refine regular_classical_weak hQ hZ h.smooth_u h.div_free (fun φ t ht => ?_) (fun _ => rfl) φ ht
  exact regular_tested hc (h.smooth_u.slice ht) (h.smooth_u.deriv.slice ht)
    (regular_fun_slice h.smooth_p ht) φ.2.1 φ.2.2 (h.momentum t ht)

theorem classical_unique {T : ℝ} {u u' : ℝ → VF M} {p p' : ℝ → M → ℝ} (hc : SmoothEndo c)
    (h : IsClassical c T u p) (h' : IsClassical c T u' p') (h0 : u 0 = u' 0) :
    ∀ t ∈ Ico 0 T, u t = u' t :=
  regular_unique hc h.smooth_u h'.smooth_u h.smooth_p h'.smooth_p h.div_free h'.div_free
    h.momentum h'.momentum h0

end ClosedNS
