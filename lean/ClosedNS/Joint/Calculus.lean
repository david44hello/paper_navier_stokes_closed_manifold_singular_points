-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Joint.Deriv
public import ClosedNS.Joint.Mixed

/-!
# Vector calculus for fields that are smooth in time and space

The covariant derivative is computed from inner products with fields without time: for such a
field `Z` the product rule gives `⟪∇_v u, Z⟫ = d⟪u, Z⟫(v) - ⟪u, ∇_v Z⟫`, and the right-hand side
contains only derivatives of functions of time and space. The same formula gives the derivative
in time of the covariant derivative.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

variable {J : Set ℝ} {T : ℝ} {u v : ℝ → VF M} {p : ℝ → M → ℝ} {z : ℝ × M}

/-! ## Operations in space -/

/-- A field of endomorphisms that sends the fields of a frame to smooth fields keeps smoothness
in time and space. -/
theorem joint_at_endo_near
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hz : z.1 ∈ J)
    (hB : ∀ X : VF M, smooth_At X z.2 → smooth_At (fun y => B y (X y)) z.2)
    (hu : joint_At J u z) : joint_At J (fun t x => B x (u t x)) z := by
  obtain ⟨e, he⟩ := smooth_exists_frame z.2
  have hs := he.self_of_nhds.1
  refine joint_at_congr (joint_at_sum (s := Finset.univ)
    (u := fun i t y => ⟪e i y, u t y⟫_ℝ • B y (e i y)) fun i _ =>
      joint_at_smul (joint_at_inner (joint_at_const (hs i)) hu)
        (joint_at_const (hB _ (hs i)))) hz ?_
  filter_upwards [he] with y hy t _
  obtain ⟨b, hb⟩ := hy.2
  conv_lhs => rw [← b.sum_repr' (u t y)]
  simp [hb]

/-- The covariant derivative of a field that is smooth in time and space. -/
theorem joint_at_nabla (hz : z.1 ∈ J) (hu : ∀ w : ℝ × M, w.1 ∈ J → joint_At J u w)
    (hv : joint_At J v z) : joint_At J (fun t x => nabla (u t) x (v t x)) z := by
  refine joint_of_inner hz fun Z hZ => ?_
  obtain ⟨e, he⟩ := smooth_exists_frame z.2
  have hs := he.self_of_nhds.1
  -- it is enough to pair with a field that is smooth near the point
  have key : ∀ i, joint_FunAt J (fun t y => ⟪nabla (u t) y (v t y), e i y⟫_ℝ) z := by
    intro i
    have h1 : joint_FunAt J (fun t y => ⟪u t y, e i y⟫_ℝ) z :=
      joint_at_inner (hu z hz) (joint_at_const (hs i))
    have h2 := joint_funAt_space_deriv hz h1 hv
    have h3 : joint_FunAt J (fun t y => ⟪u t y, nabla (e i) y (v t y)⟫_ℝ) z :=
      joint_at_inner (hu z hz)
        (joint_at_endo_near hz (fun X hX => smooth_nabla_at (hs i) hX) hv)
    refine joint_funAt_congr (joint_funAt_sub h2 h3) hz ?_
    filter_upwards [he] with y hy t ht
    rw [smooth_nabla_inner (joint_at_slice ht (hu (t, y) ht)) (hy.1 i)]
    ring
  refine joint_funAt_congr (joint_funAt_sum (s := Finset.univ)
    (p := fun i t y => ⟪nabla (u t) y (v t y), e i y⟫_ℝ * ⟪e i y, Z y⟫_ℝ) fun i _ =>
      joint_funAt_mul (key i) (joint_funAt_const (smooth_at_inner (hs i) hZ))) hz ?_
  filter_upwards [he] with y hy t _
  obtain ⟨b, hb⟩ := hy.2
  rw [← b.sum_inner_mul_inner]
  simp [hb]

/-- The two-form of a field, paired with a vector. -/
theorem joint_rot_inner (u : VF M) (x : M) (v w : TangentSpace (𝓡 3) x) :
    ⟪rot u x v, w⟫_ℝ = ⟪nabla u x v, w⟫_ℝ - ⟪nabla u x w, v⟫_ℝ := by
  rw [rot, _root_.sub_apply, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm v]

theorem joint_at_rot (hz : z.1 ∈ J) (hu : ∀ w : ℝ × M, w.1 ∈ J → joint_At J u w)
    (hv : joint_At J v z) : joint_At J (fun t x => rot (u t) x (v t x)) z := by
  refine joint_of_inner hz fun Z hZ => ?_
  have h1 := joint_at_inner (joint_at_nabla hz hu hv) (joint_at_const hZ)
  have h2 := joint_at_inner (joint_at_nabla hz hu (joint_at_const hZ)) hv
  refine joint_funAt_congr (joint_funAt_sub h1 h2) hz (Eventually.of_forall fun y t _ => ?_)
  exact joint_rot_inner _ _ _ _

theorem joint_funAt_divg (hz : z.1 ∈ J) (hu : ∀ w : ℝ × M, w.1 ∈ J → joint_At J u w) :
    joint_FunAt J (fun t => divg (u t)) z := by
  obtain ⟨e, he⟩ := smooth_exists_frame z.2
  have hs := he.self_of_nhds.1
  refine joint_funAt_congr (joint_funAt_sum (s := Finset.univ)
    (p := fun i t y => ⟪nabla (u t) y (e i y), e i y⟫_ℝ) fun i _ =>
      joint_at_inner (joint_at_nabla hz hu (joint_at_const (hs i))) (joint_at_const (hs i))) hz ?_
  filter_upwards [he] with y hy t _
  obtain ⟨b, hb⟩ := hy.2
  have h2 := smooth_sum_basis (frame y) b (fun v w => ⟪nabla (u t) y v, w⟫_ℝ)
    (fun w => ⟨(innerₛₗ ℝ w).comp (nabla (u t) y).toLinearMap, fun v => by
      simp [real_inner_comm]⟩)
    (fun v => ⟨innerₛₗ ℝ (nabla (u t) y v), fun _ => rfl⟩)
  simp only [hb] at h2
  exact h2

theorem joint_at_grad (hz : z.1 ∈ J) (hp : joint_FunAt J p z) :
    joint_At J (fun t => grad (p t)) z := by
  refine joint_of_inner hz fun Z hZ => ?_
  refine joint_funAt_congr (joint_funAt_space_deriv hz hp (joint_at_const hZ)) hz
    (Eventually.of_forall fun y t _ => ?_)
  exact inner_grad (Z y)

/-- The codifferential computed with the values of smooth fields that are orthonormal at the
point. -/
theorem joint_codiff_basis [T2Space M]
    {B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hB : SmoothEndo B)
    {e : Fin 3 → VF M} {y : M} (he : ∀ i, smooth_At (e i) y)
    (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) y)) (hb : ∀ i, b i = e i y) :
    codiff B y = - ∑ i, (nabla (fun z => B z (e i z)) y (e i y)
      - B y (nabla (e i) y (e i y))) := by
  have ht := fun v => smooth_codiff_tensorial hB (x := y) v
  have h2 := smooth_sum_basis (frame y) b
    (fun v w => nabla (fun z => B z (ext w z)) y v - B y (nabla (ext w) y v))
    (fun w => ⟨(nabla (fun z => B z (ext w z)) y - (B y).comp (nabla (ext w) y)).toLinearMap,
      fun _ => rfl⟩)
    (fun v => smooth_tensorial_ext (ht v))
  rw [codiff, h2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 := smooth_tensorial_pointwise (ht (b i)) (smooth_ext_at (b i)) (he i)
    (by rw [smooth_ext_self, hb])
  simp only [hb] at h3 ⊢
  exact h3

/-- The codifferential of the two-form of a field that is smooth in time and space. -/
theorem joint_at_codiff_rot [T2Space M] (hz : z.1 ∈ J)
    (hu : ∀ w : ℝ × M, w.1 ∈ J → joint_At J u w) :
    joint_At J (fun t => codiff (rot (u t))) z := by
  obtain ⟨e, he, hb⟩ := smooth_exists_global_frame z.2
  have h1 : ∀ i, ∀ w : ℝ × M, w.1 ∈ J → joint_At J (fun t y => rot (u t) y (e i y)) w :=
    fun i w hw => joint_at_rot hw hu (joint_at_const (he i w.2))
  have h2 : joint_At J (fun t y => - ∑ i, (nabla (fun z => rot (u t) z (e i z)) y (e i y)
      - rot (u t) y (nabla (e i) y (e i y)))) z :=
    joint_at_neg (joint_at_sum (s := Finset.univ)
      (u := fun i t y => nabla (fun z => rot (u t) z (e i z)) y (e i y)
        - rot (u t) y (nabla (e i) y (e i y))) fun i _ =>
      joint_at_sub (joint_at_nabla hz (h1 i) (joint_at_const (he i z.2)))
        (joint_at_rot hz hu (joint_at_const (smooth_nabla_at (he i z.2) (he i z.2)))))
  refine joint_at_congr h2 hz ?_
  filter_upwards [hb] with y hy t ht
  obtain ⟨b, hb⟩ := hy
  exact joint_codiff_basis (rot_smooth fun x => joint_at_slice ht (hu (t, x) ht))
    (fun i => he i y) b hb

/-- The Hodge Laplacian of a field that is smooth in time and space. -/
theorem joint_at_hodgeLap [T2Space M] (hz : z.1 ∈ J)
    (hu : ∀ w : ℝ × M, w.1 ∈ J → joint_At J u w) :
    joint_At J (fun t => hodgeLap (u t)) z := by
  have h1 := joint_at_codiff_rot hz hu
  have h2 := joint_at_grad hz (joint_funAt_divg hz hu)
  exact joint_at_sub h1 h2

/-! ## Derivatives in time -/

/-- At a fixed point a field that is smooth in time and space is differentiable in time. -/
theorem joint_at_time_diff {t : ℝ} {x : M} (hu : joint_At J u (t, x)) :
    DifferentiableWithinAt ℝ (fun s => u s x) J t := by
  obtain ⟨e, he⟩ := smooth_exists_frame x
  obtain ⟨hs, b, hb⟩ := he.self_of_nhds
  have h1 : ∀ i, DifferentiableWithinAt ℝ (fun s => ⟪b i, u s x⟫_ℝ) J t := by
    intro i
    have h2 := joint_funAt_time (joint_at_inner (joint_at_const (J := J) (z := (t, x)) (hs i)) hu)
    rw [hb]
    exact h2.differentiableWithinAt (by simp)
  have h3 : (fun s => u s x) = fun s => ∑ i, ⟪b i, u s x⟫_ℝ • b i := by
    funext s
    exact (b.sum_repr' (u s x)).symm
  rw [h3]
  exact DifferentiableWithinAt.fun_sum fun i _ => (h1 i).smul_const (b i)

/-- The derivative in time of the inner product with a fixed vector. -/
theorem joint_time_inner {t : ℝ} {x : M} (hu : joint_At J u (t, x)) (a : TangentSpace (𝓡 3) x) :
    HasDerivWithinAt (fun s => ⟪u s x, a⟫_ℝ) ⟪derivWithin (fun s => u s x) J t, a⟫_ℝ J t := by
  have h := (joint_at_time_diff hu).hasDerivWithinAt
  have h1 := (innerSL ℝ a).hasFDerivAt.comp_hasDerivWithinAt t h
  simp only [innerSL_apply_apply] at h1
  rw [real_inner_comm]
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_) ?_ <;>
    exact real_inner_comm _ _

/-- The derivative in time of a field that is smooth in time and space. -/
theorem joint_at_time_deriv (hz : z.1 ∈ Ico 0 T)
    (hu : ∀ w : ℝ × M, w.1 ∈ Ico 0 T → joint_At (Ico 0 T) u w) :
    joint_At (Ico 0 T) (fun t x => derivWithin (fun s => u s x) (Ico 0 T) t) z := by
  refine joint_of_inner hz fun Z hZ => ?_
  refine joint_funAt_congr (joint_funAt_time_deriv hz
    (joint_at_inner (hu z hz) (joint_at_const hZ))) hz (Eventually.of_forall fun y t ht => ?_)
  exact ((joint_time_inner (hu (t, y) ht) (Z y)).derivWithin (uniqueDiffOn_Ico 0 T t ht)).symm

/-- Every tangent vector is the value of a field that is smooth at all points near it. -/
theorem joint_exists_near {x : M} (a : TangentSpace (𝓡 3) x) :
    ∃ Z : VF M, Z x = a ∧ ∀ᶠ y in 𝓝 x, smooth_At Z y := by
  obtain ⟨e, he⟩ := smooth_exists_frame x
  obtain ⟨-, b, hb⟩ := he.self_of_nhds
  refine ⟨fun y => ∑ i, ⟪b i, a⟫_ℝ • e i y, ?_, ?_⟩
  · simp only [← hb]
    exact b.sum_repr' a
  · filter_upwards [he] with y hy
    exact smooth_at_sum fun i _ => smooth_at_smul contMDiffAt_const (hy.1 i)

/-- The derivative in time commutes with the covariant derivative. -/
theorem joint_time_nabla_inner {t : ℝ} (ht : t ∈ Ico 0 T)
    (hu : ∀ w : ℝ × M, w.1 ∈ Ico 0 T → joint_At (Ico 0 T) u w) (x : M)
    (a c : TangentSpace (𝓡 3) x) :
    HasDerivWithinAt (fun s => ⟪nabla (u s) x a, c⟫_ℝ)
      ⟪nabla (fun y => derivWithin (fun s => u s y) (Ico 0 T) t) x a, c⟫_ℝ (Ico 0 T) t := by
  obtain ⟨Z, hZc, hZ⟩ := joint_exists_near c
  have hZx := hZ.self_of_nhds
  have hd : smooth_At (fun y => derivWithin (fun s => u s y) (Ico 0 T) t) x :=
    joint_at_slice ht (joint_at_time_deriv (z := (t, x)) ht hu)
  have h1 : ∀ s ∈ Ico 0 T, ⟪nabla (u s) x a, c⟫_ℝ
      = mvfderiv (𝓡 3) (fun y => ⟪u s y, Z y⟫_ℝ) x a - ⟪u s x, nabla Z x a⟫_ℝ := by
    intro s hs
    rw [smooth_nabla_inner (joint_at_slice hs (hu (s, x) hs)) hZx, hZc]
    ring
  have h2 : (fun y => derivWithin (fun s => ⟪u s y, Z y⟫_ℝ) (Ico 0 T) t)
      = fun y => ⟪derivWithin (fun s => u s y) (Ico 0 T) t, Z y⟫_ℝ := by
    funext y
    exact (joint_time_inner (hu (t, y) ht) (Z y)).derivWithin (uniqueDiffOn_Ico 0 T t ht)
  have h3 := joint_mixed (p := fun s y => ⟪u s y, Z y⟫_ℝ) (x := x)
    (hZ.mono fun y hy s hs => joint_at_inner (hu (s, y) hs) (joint_at_const hy)) ht
    (by rw [h2]; exact smooth_funAt_mdiff (smooth_at_inner hd hZx)) a
  rw [h2, smooth_nabla_inner hd hZx, hZc] at h3
  have h4 := h3.sub (joint_time_inner (hu (t, x) ht) (nabla Z x a))
  rw [add_sub_cancel_right] at h4
  exact h4.congr h1 (h1 t ht)

/-- The derivative in time commutes with the two-form of a field. -/
theorem joint_time_rot {t : ℝ} (ht : t ∈ Ico 0 T)
    (hu : ∀ w : ℝ × M, w.1 ∈ Ico 0 T → joint_At (Ico 0 T) u w) (x : M)
    (a : TangentSpace (𝓡 3) x) :
    HasDerivWithinAt (fun s => rot (u s) x a)
      (rot (fun y => derivWithin (fun s => u s y) (Ico 0 T) t) x a) (Ico 0 T) t := by
  have h1 : ∀ c : TangentSpace (𝓡 3) x, HasDerivWithinAt (fun s => ⟪c, rot (u s) x a⟫_ℝ)
      ⟪c, rot (fun y => derivWithin (fun s => u s y) (Ico 0 T) t) x a⟫_ℝ (Ico 0 T) t := by
    intro c
    simp only [real_inner_comm _ c, joint_rot_inner]
    exact (joint_time_nabla_inner ht hu x a c).sub (joint_time_nabla_inner ht hu x c a)
  have h2 := HasDerivWithinAt.fun_sum (u := Finset.univ)
    fun i _ => (h1 (frame x i)).smul_const (frame x i)
  simp only [(frame x).sum_repr'] at h2
  exact h2

end ClosedNS
