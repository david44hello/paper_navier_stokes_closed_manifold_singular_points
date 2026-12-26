-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Regular.Field
public import ClosedNS.Regular.Bound

/-!
# The energy estimate for the difference of two solutions

Two smooth solutions of the classical equations with the same initial velocity agree.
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

/-- A nonnegative function that vanishes at time zero and grows at most at a linear rate in its
own size is zero. -/
theorem regular_gronwall {T b C : ℝ} {f f' : ℝ → ℝ} (hb : b < T)
    (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ico 0 T) t) (h0 : f 0 = 0)
    (hpos : ∀ t, 0 ≤ f t) (hle : ∀ t ∈ Icc 0 b, f' t ≤ C * f t) : ∀ t ∈ Icc 0 b, f t = 0 := by
  have hsub : Icc 0 b ⊆ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hb⟩
  have hd : ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun s => Real.exp (-C * s) * f s)
      (Real.exp (-C * t) * (-C) * f t + Real.exp (-C * t) * f' t) (Icc 0 b) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s => Real.exp (-C * s)) (Real.exp (-C * t) * (-C))
        (Icc 0 b) t := by
      have := ((hasDerivAt_id t).const_mul (-C)).exp
      simpa using this.hasDerivWithinAt
    exact h1.fun_mul ((hf t (hsub ht)).mono hsub)
  have hanti : AntitoneOn (fun s => Real.exp (-C * s) * f s) (Icc 0 b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have h2 := hle t (interior_subset ht)
    have h3 := Real.exp_pos (-C * t)
    nlinarith
  intro t ht
  have h1 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [h0, mul_zero] at h1
  have h2 := Real.exp_pos (-C * t)
  exact le_antisymm (nonpos_of_mul_nonpos_right h1 h2) (hpos t)

theorem regular_l2_comm (a b : VF M) : l2In a b = l2In b a := by
  simp only [l2In, real_inner_comm]

theorem regular_h1_comm (a b : VF M) : h1In a b = h1In b a := by
  simp only [h1In, regular_l2_comm a b, twoInner, real_inner_comm]

theorem regular_l2_add {a b φ : VF M} (ha : IsSmooth a) (hb : IsSmooth b) (hφ : IsSmooth φ) :
    l2In (fun x => a x + b x) φ = l2In a φ + l2In b φ := by
  simp only [l2In, inner_add_left]
  exact integral_add (regular_inner_int ha hφ) (regular_inner_int hb hφ)

theorem regular_l2_sub {a b φ : VF M} (ha : IsSmooth a) (hb : IsSmooth b) (hφ : IsSmooth φ) :
    l2In (fun x => a x - b x) φ = l2In a φ - l2In b φ := by
  simp only [l2In, inner_sub_left]
  exact integral_sub (regular_inner_int ha hφ) (regular_inner_int hb hφ)

theorem regular_l2_neg (a φ : VF M) : l2In (fun x => - a x) φ = - l2In a φ := by
  simp only [l2In, inner_neg_left, integral_neg]

theorem regular_smooth_sub {a b : VF M} (ha : IsSmooth a) (hb : IsSmooth b) :
    IsSmooth (a - b) := ContMDiff.sub_section ha hb

theorem regular_h1_sub {a b φ : VF M} (ha : IsSmooth a) (hb : IsSmooth b) (hφ : IsSmooth φ) :
    h1In (a - b) φ = h1In a φ - h1In b φ := by
  have h := regular_smooth_sub ha hb
  have hK := codiff_smooth (rot_smooth hφ)
  rw [regular_h1_comm _ φ, regular_h1_comm a φ, regular_h1_comm b φ, regular_h1In hφ h,
    regular_h1In hφ ha, regular_h1In hφ hb, regular_l2_comm _ (a - b), regular_l2_comm φ (a - b)]
  have h1 := regular_l2_sub ha hb hK
  have h2 := regular_l2_sub ha hb hφ
  have h3 : (a - b) = fun x => a x - b x := rfl
  rw [h3, h1, h2, regular_l2_comm _ a, regular_l2_comm _ b, regular_l2_comm φ a,
    regular_l2_comm φ b]
  ring

theorem regular_nabla_sub {a b : VF M} (ha : IsSmooth a) (hb : IsSmooth b) (x : M) :
    nabla (a - b) x = nabla a x - nabla b x := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun y => (⟨y, (a - b) y⟩ : TangentBundle (𝓡 3) M)) x :=
    (regular_smooth_sub ha hb).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun y => (⟨y, b y⟩ : TangentBundle (𝓡 3) M)) x := hb.mdifferentiableAt (by simp)
  have h := (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.add
    h1 h2 (mem_univ x)
  rw [sub_add_cancel] at h
  exact (sub_eq_of_eq_add h).symm

variable {T : ℝ} {u u' : ℝ → VF M} {p p' : ℝ → M → ℝ}
  {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- The classical equations at one time, tested with a solenoidal field. -/
theorem regular_tested (hc : SmoothEndo c) {w d φ : VF M} {q : M → ℝ} (hw : IsSmooth w)
    (hd : IsSmooth d) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) (hφ : IsSmooth φ)
    (hφd : ∀ x, divg φ x = 0)
    (h : ∀ x, d x + nabla w x (w x) + (codiff (rot w) x + w x - c x (w x)) + grad q x = 0) :
    l2In d φ = - l2In (fun x => nabla w x (w x)) φ - h1In w φ + l2In (fun x => c x (w x)) φ := by
  have hN : IsSmooth fun x => nabla w x (w x) := nabla_smooth hw w hw
  have hK := codiff_smooth (rot_smooth hw)
  have hcw : IsSmooth fun x => c x (w x) := hc w hw
  have hg := grad_smooth hq
  have h1 : IsSmooth fun x => d x + nabla w x (w x) := ContMDiff.add_section hd hN
  have h2 : IsSmooth fun x => codiff (rot w) x + w x := ContMDiff.add_section hK hw
  have h3 : IsSmooth fun x => codiff (rot w) x + w x - c x (w x) := ContMDiff.sub_section h2 hcw
  have h4 : IsSmooth fun x => d x + nabla w x (w x) + (codiff (rot w) x + w x - c x (w x)) :=
    ContMDiff.add_section h1 h3
  have h5 : l2In (fun x => d x + nabla w x (w x) + (codiff (rot w) x + w x - c x (w x))
      + grad q x) φ = 0 := by
    simp only [l2In, h, inner_zero_left, integral_zero]
  rw [regular_l2_add h4 hg hφ, regular_l2_add h1 h3 hφ, regular_l2_add hd hN hφ,
    regular_l2_sub h2 hcw hφ, regular_l2_add hK hw hφ] at h5
  have h6 : l2In (grad q) φ = 0 := regular_grad_orth hq hφ hφd
  rw [regular_h1In hw hφ]
  linarith

theorem regular_unique (hc : SmoothEndo c) (hu : JointSmooth (Ico 0 T) u)
    (hu' : JointSmooth (Ico 0 T) u') (hp : JointSmoothFun (Ico 0 T) p)
    (hp' : JointSmoothFun (Ico 0 T) p') (hd : ∀ t ∈ Ico 0 T, ∀ x, divg (u t) x = 0)
    (hd' : ∀ t ∈ Ico 0 T, ∀ x, divg (u' t) x = 0)
    (hm : ∀ t ∈ Ico 0 T, ∀ x, derivWithin (fun s => u s x) (Ico 0 T) t + nabla (u t) x (u t x)
      + (codiff (rot (u t)) x + u t x - c x (u t x)) + grad (p t) x = 0)
    (hm' : ∀ t ∈ Ico 0 T, ∀ x, derivWithin (fun s => u' s x) (Ico 0 T) t
      + nabla (u' t) x (u' t x) + (codiff (rot (u' t)) x + u' t x - c x (u' t x))
      + grad (p' t) x = 0) (h0 : u 0 = u' 0) : ∀ t ∈ Ico 0 T, u t = u' t := by
  intro t₁ ht₁
  have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have hw : JointSmooth (Ico 0 T) fun t => u t - u' t := regular_sub hu hu'
  obtain ⟨C₁, hC₁, hB₁⟩ := regular_endo_bound (B := fun t x => nabla (u' t) x)
    (fun X hX => hu'.nabla (regular_const hX)) ht₁.2
  obtain ⟨C₂, hC₂, hB₂⟩ := regular_endo_bound (B := fun _ x => c x)
    (fun X hX => (regular_const hX).endo hc) ht₁.2
  have key := regular_gronwall (T := T) (b := t₁) (C := 2 * (C₁ + C₂))
    (f := fun t => l2In (u t - u' t) (u t - u' t)) ht₁.2
    (fun t ht => regular_l2In_deriv hw hw ht) (by simp [h0, l2In])
    (fun t => regular_l2_nonneg _) (fun t ht => ?_) t₁ ⟨ht₁.1, le_rfl⟩
  · exact sub_eq_zero.1 (regular_eq_zero (hw.slice ht₁) key)
  have ht' := hsub ht
  have su := hu.slice ht'
  have su' := hu'.slice ht'
  set w : VF M := u t - u' t with hwdef
  have sw : IsSmooth w := regular_smooth_sub su su'
  have hdw : ∀ x, divg w x = 0 := by
    have h1 : u t ∈ Sol M := ⟨su, hd t ht'⟩
    have h2 : u' t ∈ Sol M := ⟨su', hd' t ht'⟩
    exact ((Sol M).sub_mem h1 h2).2
  have sd := hu.deriv.slice ht'
  have sd' := hu'.deriv.slice ht'
  have hder : (fun x => derivWithin (fun s => (u s - u' s) x) (Ico 0 T) t) = fun x =>
      derivWithin (fun s => u s x) (Ico 0 T) t - derivWithin (fun s => u' s x) (Ico 0 T) t := by
    funext x
    have h1 := (regular_hasDeriv hu ht' x).fun_sub (regular_hasDeriv hu' ht' x)
    exact h1.derivWithin (uniqueDiffOn_Ico 0 T t ht')
  rw [hder, regular_l2_comm w, regular_l2_sub sd sd' sw,
    regular_tested hc su sd (regular_fun_slice hp ht') sw hdw (hm t ht'),
    regular_tested hc su' sd' (regular_fun_slice hp' ht') sw hdw (hm' t ht')]
  have e1 : l2In (fun x => nabla (u t) x (u t x)) w - l2In (fun x => nabla (u' t) x (u' t x)) w
      = l2In (fun x => nabla (u' t) x (w x)) w := by
    have hN : IsSmooth fun x => nabla (u t) x (u t x) := nabla_smooth su _ su
    have hN' : IsSmooth fun x => nabla (u' t) x (u' t x) := nabla_smooth su' _ su'
    have hA : IsSmooth fun x => nabla w x (u t x) := nabla_smooth sw _ su
    have hB : IsSmooth fun x => nabla (u' t) x (w x) := nabla_smooth su' _ sw
    have h2 : l2In (fun x => nabla w x (u t x)) w = 0 := regular_transport_self su (hd t ht') sw
    rw [← regular_l2_sub hN hN' sw, ← zero_add (l2In (fun x => nabla (u' t) x (w x)) w), ← h2,
      ← regular_l2_add hA hB sw]
    congr 1
    funext x
    rw [hwdef, regular_nabla_sub su su']
    change _ = nabla (u t) x (u t x) - nabla (u' t) x (u t x) + nabla (u' t) x (u t x - u' t x)
    rw [map_sub]
    abel
  have e2 := regular_h1_sub su su' sw
  have e3 : l2In (fun x => c x (u t x)) w - l2In (fun x => c x (u' t x)) w
      = l2In (fun x => c x (w x)) w := by
    rw [← regular_l2_sub (hc _ su) (hc _ su') sw]
    congr 1
    funext x
    exact (map_sub (c x) _ _).symm
  have e4 : 0 ≤ h1In w w := (regular_l2_nonneg w).trans (regular_l2_le_h1 w)
  have hbd : ∀ (B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (C : ℝ),
      (∀ x v, ‖B x v‖ ≤ C * ‖v‖) → IsSmooth (fun x => B x (w x)) →
      |l2In (fun x => B x (w x)) w| ≤ C * l2In w w := by
    intro B C hB sB
    rw [← Real.norm_eq_abs, l2In, l2In, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((regular_inner_int sw sw).const_mul C)
      (Eventually.of_forall fun x => ?_)
    rw [real_inner_self_eq_norm_sq]
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖B x (w x)‖ * ‖w x‖ ≤ C * ‖w x‖ * ‖w x‖ := by gcongr; exact hB x _
      _ = C * ‖w x‖ ^ 2 := by ring
  have b1 := abs_le.1 (hbd (fun x => nabla (u' t) x) C₁ (hB₁ t ht) (nabla_smooth su' _ sw))
  have b2 := abs_le.1 (hbd c C₂ (hB₂ t ht) (hc _ sw))
  rw [← hwdef] at e2
  linarith [b1.1, b2.2]

end ClosedNS
