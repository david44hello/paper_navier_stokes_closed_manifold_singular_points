-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defs

/-!
# Smooth local orthonormal frames

Near every point there are three smooth vector fields that are an orthonormal basis of the
tangent space at every point of a neighbourhood. They come from the frame of a trivialization by
the process of Gram and Schmidt. A vector field is smooth at a point if its inner products with
such a frame are smooth there.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Module Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

/-- A vector field is smooth at a point, as a section of the tangent bundle. -/
def smooth_At (u : VF M) (x : M) : Prop :=
  ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) x

/-- A function is smooth at a point. -/
def smooth_FunAt (f : M → ℝ) (x : M) : Prop := ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x

theorem smooth_at_iff {u : VF M} : IsSmooth u ↔ ∀ x, smooth_At u x := Iff.rfl

theorem smooth_at_congr {u v : VF M} {x : M} (hu : smooth_At u x) (h : ∀ᶠ y in 𝓝 x, v y = u y) :
    smooth_At v x :=
  ContMDiffAt.congr_of_eventuallyEq hu (h.mono fun y hy => by simp [hy])

theorem smooth_at_add {u v : VF M} {x : M} (hu : smooth_At u x) (hv : smooth_At v x) :
    smooth_At (fun y => u y + v y) x :=
  ContMDiffAt.add_section hu hv

theorem smooth_at_sub {u v : VF M} {x : M} (hu : smooth_At u x) (hv : smooth_At v x) :
    smooth_At (fun y => u y - v y) x :=
  ContMDiffAt.sub_section hu hv

theorem smooth_at_neg {u : VF M} {x : M} (hu : smooth_At u x) :
    smooth_At (fun y => - u y) x :=
  ContMDiffAt.neg_section hu

theorem smooth_at_smul {f : M → ℝ} {u : VF M} {x : M} (hf : smooth_FunAt f x)
    (hu : smooth_At u x) : smooth_At (fun y => f y • u y) x :=
  ContMDiffAt.smul_section hf hu

theorem smooth_at_sum {ι : Type*} {s : Finset ι} {u : ι → VF M} {x : M}
    (hu : ∀ i ∈ s, smooth_At (u i) x) : smooth_At (fun y => ∑ i ∈ s, u i y) x :=
  ContMDiffAt.sum_section hu

theorem smooth_at_mdiff {u : VF M} {x : M} (hu : smooth_At u x) :
    MDifferentiableAt (𝓡 3) (𝓡 3).tangent (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) x :=
  ContMDiffAt.mdifferentiableAt hu (by simp)

omit [IsManifold (𝓡 3) ∞ M] in
theorem smooth_funAt_mdiff {f : M → ℝ} {x : M} (hf : smooth_FunAt f x) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
  ContMDiffAt.mdifferentiableAt hf (by simp)

/-- A field that is smooth at a point is differentiable at all points near it. -/
theorem smooth_at_mdiff_near {u : VF M} {x : M} (hu : smooth_At u x) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) y := by
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3).tangent 1
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) x := ContMDiffAt.of_le hu (by simp)
  exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h1).mono
    fun y hy => hy.mdifferentiableAt one_ne_zero

/-- A function that is smooth at a point is differentiable at all points near it. -/
theorem smooth_funAt_mdiff_near {f : M → ℝ} {x : M} (hf : smooth_FunAt f x) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := by
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f x := ContMDiffAt.of_le hf (by simp)
  exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h1).mono
    fun y hy => hy.mdifferentiableAt one_ne_zero

theorem smooth_ext_at {x : M} (v : TangentSpace (𝓡 3) x) : smooth_At (ext v) x :=
  FiberBundle.contMDiffAt_extend (𝓡 3) E v

@[simp] theorem smooth_ext_self {x : M} (v : TangentSpace (𝓡 3) x) : ext v x = v :=
  FiberBundle.extend_apply_self E v

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

theorem smooth_at_inner {u v : VF M} {x : M} (hu : smooth_At u x) (hv : smooth_At v x) :
    smooth_FunAt (fun y => ⟪u y, v y⟫_ℝ) x :=
  ContMDiffAt.inner_bundle (E := fun x : M => TangentSpace (𝓡 3) x) hu hv

/-- The process of Gram and Schmidt keeps smoothness. -/
theorem smooth_gramSchmidt {s : Fin 3 → VF M} {x : M} (hs : ∀ i, smooth_At (s i) x)
    (hli : ∀ᶠ y in 𝓝 x, LinearIndependent ℝ (fun i => s i y)) (i : Fin 3) :
    smooth_At (fun y => InnerProductSpace.gramSchmidt ℝ (fun j => s j y) i) x := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have key : ∀ y, InnerProductSpace.gramSchmidt ℝ (fun j => s j y) i
        = s i y - ∑ j ∈ Finset.Iio i,
          (⟪InnerProductSpace.gramSchmidt ℝ (fun j => s j y) j, s i y⟫_ℝ
            * (⟪InnerProductSpace.gramSchmidt ℝ (fun j => s j y) j,
              InnerProductSpace.gramSchmidt ℝ (fun j => s j y) j⟫_ℝ)⁻¹)
            • InnerProductSpace.gramSchmidt ℝ (fun j => s j y) j := by
      intro y
      rw [InnerProductSpace.gramSchmidt_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.starProjection_singleton, real_inner_self_eq_norm_sq, div_eq_mul_inv]
      rfl
    simp_rw [key]
    refine smooth_at_sub (hs i) (smooth_at_sum fun j hj => ?_)
    have hj' := ih j (Finset.mem_Iio.1 hj)
    refine smooth_at_smul ?_ hj'
    refine ContMDiffAt.mul (smooth_at_inner hj' (hs i)) ?_
    refine ContMDiffAt.inv₀ (smooth_at_inner hj' hj') ?_
    exact inner_self_ne_zero.2 (InnerProductSpace.gramSchmidt_ne_zero j hli.self_of_nhds)

/-- Near every point there is a smooth orthonormal frame. -/
theorem smooth_exists_frame (x₀ : M) : ∃ e : Fin 3 → VF M,
    ∀ᶠ y in 𝓝 x₀, (∀ i, smooth_At (e i) y) ∧
      ∃ b : OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) y), ∀ i, b i = e i y := by
  set t := trivializationAt E (fun x : M => TangentSpace (𝓡 3) x) x₀ with ht
  set b₀ : Basis (Fin 3) ℝ E := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb₀
  set s : Fin 3 → VF M := t.localFrame b₀ with hs
  have hframe := t.isLocalFrameOn_localFrame_baseSet (𝓡 3) ∞ b₀
  have hmem : t.baseSet ∈ 𝓝 x₀ :=
    t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
  refine ⟨fun i y => (‖InnerProductSpace.gramSchmidt ℝ (fun j => s j y) i‖)⁻¹ •
    InnerProductSpace.gramSchmidt ℝ (fun j => s j y) i, ?_⟩
  filter_upwards [hmem] with y hy
  have hli : LinearIndependent ℝ (fun i => s i y) := hframe.linearIndependent hy
  have hli' : ∀ᶠ z in 𝓝 y, LinearIndependent ℝ (fun i => s i z) := by
    filter_upwards [t.open_baseSet.mem_nhds hy] with z hz using hframe.linearIndependent hz
  have hsm : ∀ i, smooth_At (s i) y := fun i => hframe.contMDiffAt t.open_baseSet hy i
  refine ⟨fun i => ?_, ?_⟩
  · have hg := smooth_gramSchmidt hsm hli' i
    refine smooth_at_smul ?_ hg
    have hne := InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) i hli
    have h1 : smooth_FunAt (fun z => √(⟪InnerProductSpace.gramSchmidt ℝ (fun j => s j z) i,
        InnerProductSpace.gramSchmidt ℝ (fun j => s j z) i⟫_ℝ)) y := by
      have h2 : ContDiffAt ℝ ∞ Real.sqrt (⟪InnerProductSpace.gramSchmidt ℝ (fun j => s j y) i,
          InnerProductSpace.gramSchmidt ℝ (fun j => s j y) i⟫_ℝ) :=
        Real.contDiffAt_sqrt (inner_self_ne_zero.2 hne)
      exact h2.contMDiffAt.comp y (smooth_at_inner hg hg)
    have h3 : (fun z => (‖InnerProductSpace.gramSchmidt ℝ (fun j => s j z) i‖)⁻¹)
        = fun z => (√(⟪InnerProductSpace.gramSchmidt ℝ (fun j => s j z) i,
          InnerProductSpace.gramSchmidt ℝ (fun j => s j z) i⟫_ℝ))⁻¹ := by
      funext z
      rw [← norm_eq_sqrt_real_inner]
    rw [h3]
    refine ContMDiffAt.inv₀ h1 ?_
    rw [← norm_eq_sqrt_real_inner]
    exact norm_ne_zero_iff.2 hne
  · have hon := InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℝ) hli
    have hcard : Fintype.card (Fin 3) = finrank ℝ (TangentSpace (𝓡 3) y) := by
      change _ = finrank ℝ E
      simp
    have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank hcard
    refine ⟨OrthonormalBasis.mk hon hsp.ge, fun i => ?_⟩
    rw [OrthonormalBasis.coe_mk]
    rfl

end ClosedNS
