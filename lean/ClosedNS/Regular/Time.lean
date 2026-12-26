-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Energy
public import ClosedNS.Joint

/-!
# Integrals over the manifold that depend on time

The time derivative of the integral of a function that is smooth in time and space, and of the
inner product of two smooth paths of vector fields.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

set_option linter.unusedSectionVars false

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

variable {T : ℝ} {u v : ℝ → VF M} {p q : ℝ → M → ℝ}

theorem regular_fun_cont (hp : JointSmoothFun (Ico 0 T) p) :
    ContinuousOn (Function.uncurry p) (Ico 0 T ×ˢ univ) := hp.continuousOn

theorem regular_fun_slice (hp : JointSmoothFun (Ico 0 T) p) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (p t) := by
  have h1 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun x : M => ((t, x) : ℝ × M)) :=
    contMDiff_const.prodMk contMDiff_id
  exact ContMDiffOn.comp_contMDiff (g := fun z : ℝ × M => p z.1 z.2) hp h1 fun x => ⟨ht, mem_univ _⟩

/-- A path of vector fields that is constant in time. -/
theorem regular_const {X : VF M} (hX : IsSmooth X) : JointSmooth (Ico 0 T) fun _ => X := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
    (fun z : ℝ × M => (⟨z.2, X z.2⟩ : TangentBundle (𝓡 3) M)) := hX.comp contMDiff_snd
  exact h.contMDiffOn

theorem regular_neg (hu : JointSmooth (Ico 0 T) u) : JointSmooth (Ico 0 T) fun t => - u t := by
  have h : JointSmoothFun (M := M) (Ico 0 T) fun _ _ => (-1 : ℝ) := contMDiffOn_const
  have := h.smul hu
  simpa [Pi.neg_def] using this

theorem regular_sub (hu : JointSmooth (Ico 0 T) u) (hv : JointSmooth (Ico 0 T) v) :
    JointSmooth (Ico 0 T) fun t => u t - v t := by
  simpa [sub_eq_add_neg] using hu.add (regular_neg hv)

/-- At a fixed point a smooth path of fields is differentiable in time. -/
theorem regular_hasDeriv (hu : JointSmooth (Ico 0 T) u) {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) :
    HasDerivWithinAt (fun s => u s x) (derivWithin (fun s => u s x) (Ico 0 T) t) (Ico 0 T) t := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun s : ℝ => ((s, x) : ℝ × M)) :=
    contMDiff_id.prodMk contMDiff_const
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞
      (fun s : ℝ => (⟨x, u s x⟩ : TangentBundle (𝓡 3) M)) (Ico 0 T) :=
    ContMDiffOn.comp (g := fun z : ℝ × M => (⟨z.2, u z.1 z.2⟩ : TangentBundle (𝓡 3) M)) hu
      h1.contMDiffOn fun s hs => ⟨hs, mem_univ _⟩
  have h3 := h2 t ht
  rw [Bundle.contMDiffWithinAt_totalSpace_iff] at h3
  have h4 := h3.2
  have hx : x ∈ (trivializationAt E (fun y : M => TangentSpace (𝓡 3) y) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  set L := (trivializationAt E (fun y : M => TangentSpace (𝓡 3) y) x).continuousLinearEquivAt ℝ x hx
    with hL
  have h5 : DifferentiableWithinAt ℝ (fun s => L (u s x)) (Ico 0 T) t := by
    have := (contMDiffWithinAt_iff_contDiffWithinAt.1 h4).differentiableWithinAt (by simp)
    exact this
  have h6 : DifferentiableWithinAt ℝ (fun s => L.symm (L (u s x))) (Ico 0 T) t :=
    L.symm.differentiableAt.comp_differentiableWithinAt t h5
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h6
  exact h6.hasDerivWithinAt

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

theorem regular_integrable {f : M → ℝ} (hf : Continuous f) : Integrable f (vol M) := by
  have := vol_finite (M := M)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem regular_inner_cont {X Y : VF M} (hX : IsSmooth X) (hY : IsSmooth Y) :
    Continuous fun x => ⟪X x, Y x⟫_ℝ := by
  have h := JointSmooth.inner (T := 1) (regular_const hX) (regular_const hY)
  exact (regular_fun_slice h (t := 0) ⟨le_rfl, one_pos⟩).continuous

theorem regular_inner_int {X Y : VF M} (hX : IsSmooth X) (hY : IsSmooth Y) :
    Integrable (fun x => ⟪X x, Y x⟫_ℝ) (vol M) := regular_integrable (regular_inner_cont hX hY)

/-- The time derivative of an integral over the closed manifold. -/
theorem regular_integral_deriv (hp : JointSmoothFun (Ico 0 T) p) (hq : JointSmoothFun (Ico 0 T) q)
    (h : ∀ t ∈ Ico 0 T, ∀ x, HasDerivWithinAt (fun s => p s x) (q t x) (Ico 0 T) t) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => ∫ x, p s x ∂(vol M)) (∫ x, q t x ∂(vol M)) (Ico 0 T) t := by
  have := vol_finite (M := M)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set K : ℝ := (vol M).real univ + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨w, hw, hw'⟩ := IsCompact.mem_uniformity_of_prod (isCompact_univ (X := M))
    (regular_fun_cont hq) ht (Metric.dist_mem_uniformity (ε := ε / K) (by positivity))
  obtain ⟨δ, hδ, hδw⟩ := Metric.mem_nhdsWithin_iff.1 hw
  have hball : ball t δ ∩ Ico 0 T ∈ 𝓝[Ico 0 T] t :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ)) self_mem_nhdsWithin
  filter_upwards [hball] with s hs
  have hconv : Convex ℝ (ball t δ ∩ Ico 0 T) := (convex_ball t δ).inter (convex_Ico 0 T)
  have hpt : ∀ x, ‖p s x - p t x - (s - t) * q t x‖ ≤ ε / K * ‖s - t‖ := by
    intro x
    have hd : ∀ r ∈ ball t δ ∩ Ico 0 T, HasDerivWithinAt (fun r => p r x - r * q t x)
        (q r x - q t x) (ball t δ ∩ Ico 0 T) r := by
      intro r hr
      have h1 := (h r hr.2 x).mono (inter_subset_right (s := ball t δ))
      have h2 := (hasDerivWithinAt_id r (ball t δ ∩ Ico 0 T)).mul_const (q t x)
      simpa using h1.fun_sub h2
    have hb : ∀ r ∈ ball t δ ∩ Ico 0 T, ‖q r x - q t x‖ ≤ ε / K := by
      intro r hr
      have := hw' r (hδw hr) x (mem_univ _)
      rw [← dist_eq_norm]
      exact le_of_lt this
    have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      ⟨mem_ball_self hδ, ht⟩ hs
    refine le_trans (le_of_eq ?_) this
    congr 1
    ring
  have hi1 := regular_integrable (regular_fun_slice hp hs.2).continuous
  have hi2 := regular_integrable (regular_fun_slice hp ht).continuous
  have hi3 := regular_integrable (regular_fun_slice hq ht).continuous
  have he : ∫ x, p s x ∂(vol M) - ∫ x, p t x ∂(vol M) - (s - t) • ∫ x, q t x ∂(vol M)
      = ∫ x, (p s x - p t x - (s - t) * q t x) ∂(vol M) := by
    have h1 : Integrable (fun x => p s x - p t x) (vol M) := hi1.sub hi2
    have h2 : Integrable (fun x => (s - t) * q t x) (vol M) := hi3.const_mul _
    rw [integral_sub h1 h2, integral_sub hi1 hi2, integral_const_mul, smul_eq_mul]
  rw [he]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)).trans ?_
  have h1 : ε / K * ‖s - t‖ * (vol M).real univ ≤ ε / K * ‖s - t‖ * K := by
    gcongr
    linarith
  refine h1.trans (le_of_eq ?_)
  field_simp

/-- The time derivative of a pairing of two smooth paths of fields. -/
theorem regular_l2In_deriv (hu : JointSmooth (Ico 0 T) u) (hv : JointSmooth (Ico 0 T) v) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => l2In (u s) (v s))
      (l2In (fun x => derivWithin (fun s => u s x) (Ico 0 T) t) (v t)
        + l2In (u t) (fun x => derivWithin (fun s => v s x) (Ico 0 T) t)) (Ico 0 T) t := by
  have h1 := hu.deriv.inner hv
  have h2 := hu.inner hv.deriv
  have hq : JointSmoothFun (Ico 0 T) fun t x =>
      ⟪derivWithin (fun s => u s x) (Ico 0 T) t, v t x⟫_ℝ
        + ⟪u t x, derivWithin (fun s => v s x) (Ico 0 T) t⟫_ℝ := ContMDiffOn.add h1 h2
  have := regular_integral_deriv (hu.inner hv) hq (fun t ht x => by
    have := (regular_hasDeriv hu ht x).inner ℝ (regular_hasDeriv hv ht x)
    rw [add_comm]
    exact this) ht
  unfold l2In
  rw [← integral_add (regular_integrable (regular_fun_slice h1 ht).continuous)
    (regular_integrable (regular_fun_slice h2 ht).continuous)]
  exact this

theorem regular_l2In_cont (hu : JointSmooth (Ico 0 T) u) (hv : JointSmooth (Ico 0 T) v) :
    ContinuousOn (fun s => l2In (u s) (v s)) (Ico 0 T) :=
  fun _ ht => (regular_l2In_deriv hu hv ht).continuousWithinAt

/-- A smooth field with square integral zero is zero. -/
theorem regular_eq_zero {X : VF M} (hX : IsSmooth X) (h : l2In X X = 0) : X = 0 := by
  have := vol_open_pos (M := M)
  have hc := regular_inner_cont hX hX
  have h0 : (0 : M → ℝ) ≤ fun x => ⟪X x, X x⟫_ℝ := fun x => real_inner_self_nonneg
  have h1 := (integral_eq_zero_iff_of_nonneg h0 (regular_inner_int hX hX)).1 h
  have h2 := (Continuous.ae_eq_iff_eq (vol M) hc continuous_const).1 h1
  funext x
  exact inner_self_eq_zero.1 (congrFun h2 x)

end ClosedNS
