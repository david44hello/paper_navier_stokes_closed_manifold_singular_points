-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Smooth

/-!
# Time-dependent fields that are smooth at a point of space-time

Rules for time-dependent vector fields and functions that are smooth in time and space at one
point `(t, x)`, within the times of a set `J`. A field is smooth at a point if its inner products
with a smooth local frame are smooth there.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A time-dependent function is smooth in time and space at a point, for times in `J`. -/
def joint_FunAt (J : Set ℝ) (p : ℝ → M → ℝ) (z : ℝ × M) : Prop :=
  ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => p z.1 z.2) (J ×ˢ univ) z

variable {J : Set ℝ} {p q : ℝ → M → ℝ} {z : ℝ × M}

omit [ChartedSpace E M] in
/-- A property of the points near `z.2` holds near `z` in space-time. -/
theorem joint_eventually {P : M → Prop} (h : ∀ᶠ y in 𝓝 z.2, P y) :
    ∀ᶠ w in 𝓝[J ×ˢ univ] z, w.1 ∈ J ∧ P w.2 := by
  have h1 : ∀ᶠ w in 𝓝[J ×ˢ univ] z, P w.2 :=
    nhdsWithin_le_nhds (continuous_snd.continuousAt.eventually h)
  filter_upwards [h1, self_mem_nhdsWithin] with w hw hw' using ⟨hw'.1, hw⟩

theorem joint_funAt_congr (hp : joint_FunAt J p z) (hz : z.1 ∈ J)
    (h : ∀ᶠ y in 𝓝 z.2, ∀ t ∈ J, q t y = p t y) : joint_FunAt J q z :=
  ContMDiffWithinAt.congr_of_eventuallyEq hp
    ((joint_eventually h).mono fun w hw => hw.2 w.1 hw.1) (h.self_of_nhds z.1 hz)

/-- A function without time that is smooth at a point is smooth in time and space. -/
theorem joint_funAt_const {f : M → ℝ} (hf : smooth_FunAt f z.2) :
    joint_FunAt J (fun _ => f) z :=
  ContMDiffAt.comp_contMDiffWithinAt z hf contMDiffWithinAt_snd

theorem joint_funAt_add (hp : joint_FunAt J p z) (hq : joint_FunAt J q z) :
    joint_FunAt J (fun t x => p t x + q t x) z := ContMDiffWithinAt.add hp hq

theorem joint_funAt_sub (hp : joint_FunAt J p z) (hq : joint_FunAt J q z) :
    joint_FunAt J (fun t x => p t x - q t x) z := ContMDiffWithinAt.sub hp hq

theorem joint_funAt_mul (hp : joint_FunAt J p z) (hq : joint_FunAt J q z) :
    joint_FunAt J (fun t x => p t x * q t x) z := ContMDiffWithinAt.mul hp hq

theorem joint_funAt_sum {ι : Type*} {s : Finset ι} {p : ι → ℝ → M → ℝ}
    (hp : ∀ i ∈ s, joint_FunAt J (p i) z) : joint_FunAt J (fun t x => ∑ i ∈ s, p i t x) z :=
  contMDiffWithinAt_finsetSum hp

/-- At a fixed time a function that is smooth in time and space is smooth. -/
theorem joint_funAt_slice {t : ℝ} {x : M} (ht : t ∈ J) (hp : joint_FunAt J p (t, x)) :
    smooth_FunAt (p t) x := by
  have h1 : ContMDiffAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun y : M => (t, y)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have h2 := ContMDiffWithinAt.comp (s := univ) x hp h1.contMDiffWithinAt
    (fun y _ => ⟨ht, mem_univ _⟩)
  exact contMDiffWithinAt_univ.1 h2

/-- At a fixed point a function that is smooth in time and space is smooth in time. -/
theorem joint_funAt_time {t : ℝ} {x : M} (hp : joint_FunAt J p (t, x)) :
    ContDiffWithinAt ℝ ∞ (fun s => p s x) J t := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun s : ℝ => (s, x)) t :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have h2 := ContMDiffWithinAt.comp (s := J) (f := fun s : ℝ => (s, x)) t hp h1.contMDiffWithinAt
    (fun y hy => ⟨hy, mem_univ _⟩)
  exact h2.contDiffWithinAt

variable [IsManifold (𝓡 3) ∞ M]

/-- A time-dependent vector field is smooth in time and space at a point, for times in `J`. -/
def joint_At (J : Set ℝ) (u : ℝ → VF M) (z : ℝ × M) : Prop :=
  ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
    (fun z : ℝ × M => (⟨z.2, u z.1 z.2⟩ : TangentBundle (𝓡 3) M)) (J ×ˢ univ) z

variable {u v : ℝ → VF M}

theorem joint_at_congr (hu : joint_At J u z) (hz : z.1 ∈ J)
    (h : ∀ᶠ y in 𝓝 z.2, ∀ t ∈ J, v t y = u t y) : joint_At J v z :=
  ContMDiffWithinAt.congr_of_eventuallyEq hu
    ((joint_eventually h).mono fun w hw => by simp only [hw.2 w.1 hw.1])
    (by simp only [h.self_of_nhds z.1 hz])

/-- A field without time that is smooth at a point is smooth in time and space. -/
theorem joint_at_const {X : VF M} (hX : smooth_At X z.2) : joint_At J (fun _ => X) z :=
  ContMDiffAt.comp_contMDiffWithinAt z hX contMDiffWithinAt_snd

/-- At a fixed time a field that is smooth in time and space is smooth. -/
theorem joint_at_slice {t : ℝ} {x : M} (ht : t ∈ J) (hu : joint_At J u (t, x)) :
    smooth_At (u t) x := by
  have h1 : ContMDiffAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun y : M => (t, y)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have h2 := ContMDiffWithinAt.comp (s := univ) x hu h1.contMDiffWithinAt
    (fun y _ => ⟨ht, mem_univ _⟩)
  exact contMDiffWithinAt_univ.1 h2

/-- Smoothness of a field is smoothness of its coordinates in the trivialization at the point. -/
theorem joint_at_iff : joint_At J u z ↔
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E) ∞
      (fun w : ℝ × M => (trivializationAt E (TangentSpace (𝓡 3) : M → Type _) z.2
        ⟨w.2, u w.1 w.2⟩).2) (J ×ˢ univ) z := by
  rw [joint_At, contMDiffWithinAt_totalSpace_iff]
  exact ⟨fun h => h.2, fun h => ⟨contMDiffWithinAt_snd, h⟩⟩

/-- The coordinates in the trivialization are linear in the field, near the point. -/
theorem joint_coord_linear (x₀ : M) : ∀ᶠ y in 𝓝 x₀, IsLinearMap ℝ
    fun a : TangentSpace (𝓡 3) y =>
      (trivializationAt E (TangentSpace (𝓡 3) : M → Type _) x₀ ⟨y, a⟩).2 := by
  have hmem := (trivializationAt E (TangentSpace (𝓡 3) : M → Type _) x₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x₀)
  filter_upwards [hmem] with y hy
  exact (trivializationAt E (TangentSpace (𝓡 3) : M → Type _) x₀).linear ℝ hy

theorem joint_at_add (hu : joint_At J u z) (hv : joint_At J v z) :
    joint_At J (fun t x => u t x + v t x) z := by
  rw [joint_at_iff] at hu hv ⊢
  refine ContMDiffWithinAt.congr_of_eventuallyEq (hu.add hv)
    ((joint_eventually (joint_coord_linear z.2)).mono fun w hw => hw.2.map_add _ _) ?_
  exact (joint_coord_linear z.2).self_of_nhds.map_add _ _

theorem joint_at_smul (hp : joint_FunAt J p z) (hu : joint_At J u z) :
    joint_At J (fun t x => p t x • u t x) z := by
  rw [joint_at_iff] at hu ⊢
  refine ContMDiffWithinAt.congr_of_eventuallyEq (ContMDiffWithinAt.smul hp hu)
    ((joint_eventually (joint_coord_linear z.2)).mono fun w hw => hw.2.map_smul _ _) ?_
  exact (joint_coord_linear z.2).self_of_nhds.map_smul _ _

theorem joint_at_neg (hu : joint_At J u z) : joint_At J (fun t x => - u t x) z := by
  have h1 : joint_FunAt J (fun _ _ => (-1 : ℝ)) z := contMDiffWithinAt_const
  have h := joint_at_smul h1 hu
  simpa only [neg_smul, one_smul] using h

theorem joint_at_sub (hu : joint_At J u z) (hv : joint_At J v z) :
    joint_At J (fun t x => u t x - v t x) z := by
  simpa only [sub_eq_add_neg] using joint_at_add hu (joint_at_neg hv)

theorem joint_at_sum {ι : Type*} {s : Finset ι} {u : ι → ℝ → VF M}
    (hu : ∀ i ∈ s, joint_At J (u i) z) : joint_At J (fun t x => ∑ i ∈ s, u i t x) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : smooth_At (fun y : M => (0 : ℝ) • ext (0 : TangentSpace (𝓡 3) z.2) y) z.2 :=
      smooth_at_smul contMDiffAt_const (smooth_ext_at _)
    simpa only [Finset.sum_empty, zero_smul] using joint_at_const (J := J) h
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact joint_at_add (hu a (Finset.mem_insert_self a s))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

theorem joint_at_inner (hu : joint_At J u z) (hv : joint_At J v z) :
    joint_FunAt J (fun t x => ⟪u t x, v t x⟫_ℝ) z :=
  ContMDiffWithinAt.inner_bundle (E := fun x : M => TangentSpace (𝓡 3) x)
    (b := fun w : ℝ × M => w.2) hu hv

/-- A field is smooth in time and space at a point if its inner products with smooth fields
without time are smooth there. -/
theorem joint_of_inner (hz : z.1 ∈ J)
    (h : ∀ Z : VF M, smooth_At Z z.2 → joint_FunAt J (fun t y => ⟪u t y, Z y⟫_ℝ) z) :
    joint_At J u z := by
  obtain ⟨e, he⟩ := smooth_exists_frame z.2
  have hs := he.self_of_nhds.1
  refine joint_at_congr (joint_at_sum (s := Finset.univ)
    (u := fun i t y => ⟪u t y, e i y⟫_ℝ • e i y)
    fun i _ => joint_at_smul (h _ (hs i)) (joint_at_const (hs i))) hz ?_
  filter_upwards [he] with y hy t _
  obtain ⟨b, hb⟩ := hy.2
  refine (b.sum_repr' (u t y)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [hb, real_inner_comm]

end ClosedNS
