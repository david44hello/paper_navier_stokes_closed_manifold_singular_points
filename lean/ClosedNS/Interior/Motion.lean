-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Interior.Pair
public import ClosedNS.Interior.Gronwall

/-!
# The energy inequalities for the two-form and for its codifferential

All fields that are used as tests are solenoidal, so that the pressure does not appear.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {V : Set M} {η χ : M → ℝ}

/-- The terms of the equation of lower order. -/
def interior_F (c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (u : VF M) :
    VF M := fun x => rot u x (u x) + u x - c x (u x)

theorem interior_F_smooth (hc : SmoothEndo c) {u : VF M} (hu : IsSmooth u) :
    IsSmooth (interior_F c u) :=
  ContMDiff.sub_section (ContMDiff.add_section (rot_smooth hu u hu) hu) (hc u hu)

theorem interior_rot_add {a b : VF M} (ha : IsSmooth a) (hb : IsSmooth b) (x : M) :
    rot (fun y => a y + b y) x = rot a x + rot b x := by
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [regular_rot_apply, smooth_nabla_add (ha x) (hb x)]
  simp only [_root_.add_apply, inner_add_left, inner_add_right, regular_rot_apply]
  ring

theorem interior_rot_sub {a b : VF M} (ha : IsSmooth a) (hb : IsSmooth b) (x : M) :
    rot (fun y => a y - b y) x = rot a x - rot b x := by
  have h1 := interior_rot_add (a := fun y => a y - b y) (ContMDiff.sub_section ha hb) hb x
  simp only [sub_add_cancel] at h1
  exact (sub_eq_of_eq_add h1).symm

/-! ### The lower order terms -/

theorem interior_F_L (hc : SmoothEndo c) (hχ : interior_Cut V χ) : ∃ C : ℝ, 0 < C ∧
    ∀ u : VF M, IsSmooth u → interior_L χ (interior_F c u)
      ≤ 3 * interior_L χ (fun x => rot u x (u x)) + C * interior_L χ u := by
  obtain ⟨K, hK, hb⟩ := regular_endo_bound (T := 1) (B := fun _ x => c x)
    (fun X hX => (regular_const hX).endo hc) (b := 0) one_pos
  refine ⟨3 * (1 + K ^ 2), by positivity, fun u hu => ?_⟩
  have i1 := volume_integrable (interior_L_cont hχ.smooth (rot_smooth hu u hu))
  have i2 := volume_integrable (interior_L_cont hχ.smooth hu)
  rw [interior_L, interior_L, interior_L, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul 3) (i2.const_mul _)]
  refine integral_mono (volume_integrable (interior_L_cont hχ.smooth (interior_F_smooth hc hu)))
    ((i1.const_mul 3).add (i2.const_mul _)) fun x => ?_
  have h1 := interior_norm_three_sq (rot u x (u x)) (u x) (c x (u x))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hb 0 ⟨le_rfl, le_rfl⟩ x (u x)) 2
  rw [mul_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl h2) (by norm_num))) (sq_nonneg (χ x))
  simp only [interior_F] at h3 ⊢
  linarith

theorem interior_F_R (hc : SmoothEndo c) (hχ : interior_Cut V χ) {u : VF M} (hu : IsSmooth u) :
    interior_R χ (interior_F c u) ≤ 3 * (interior_R χ (fun x => rot u x (u x)) + interior_R χ u
      + interior_R χ (fun x => c x (u x))) := by
  have s1 := rot_smooth hu u hu
  have s3 := hc u hu
  have s12 : IsSmooth fun x => rot u x (u x) + u x := ContMDiff.add_section s1 hu
  have i1 := volume_integrable (interior_R_cont hχ.smooth s1)
  have i2 := volume_integrable (interior_R_cont hχ.smooth hu)
  have i3 := volume_integrable (interior_R_cont hχ.smooth s3)
  have i12 : Integrable (fun x => χ x ^ 2 * twoInner (rot (fun x => rot u x (u x)) x)
      (rot (fun x => rot u x (u x)) x) + χ x ^ 2 * twoInner (rot u x) (rot u x)) (vol M) :=
    i1.add i2
  rw [interior_R, interior_R, interior_R, interior_R, ← integral_add i1 i2,
    ← integral_add i12 i3, ← integral_const_mul]
  refine integral_mono (volume_integrable (interior_R_cont hχ.smooth (interior_F_smooth hc hu)))
    ((i12.add i3).const_mul 3) fun x => ?_
  have h1 : rot (interior_F c u) x = rot (fun x => rot u x (u x)) x + rot u x
      - rot (fun x => c x (u x)) x := by
    rw [← interior_rot_add s1 hu, ← interior_rot_sub s12 s3]
    rfl
  have h2 := mul_le_mul_of_nonneg_left (interior_two_three (rot (fun x => rot u x (u x)) x)
    (rot u x) (rot (fun x => c x (u x)) x)) (sq_nonneg (χ x))
  rw [← h1] at h2
  simp only
  linarith

/-! ### The equation tested with solenoidal fields -/

variable {T : ℝ} {u : ℝ → VF M} {p : ℝ → M → ℝ}

/-- The time derivative of the velocity. -/
def interior_w (T : ℝ) (u : ℝ → VF M) (t : ℝ) : VF M :=
  fun x => derivWithin (fun s => u s x) (Ico 0 T) t

theorem interior_tested (hc : SmoothEndo c) (h : IsClassical c T u p) {t : ℝ} (ht : t ∈ Ico 0 T)
    {P : VF M} (hP : IsSmooth P) (hd : ∀ x, divg P x = 0) :
    l2In (interior_w T u t) P
      = - l2In (fun x => interior_F c (u t) x + codiff (rot (u t)) x) P := by
  have hu := h.smooth_u.slice ht
  have h1 := regular_tested hc hu (h.smooth_u.deriv.slice ht) (regular_fun_slice h.smooth_p ht)
    hP hd (h.momentum t ht)
  have h2 : l2In (fun x => nabla (u t) x (u t x)) P = l2In (fun x => rot (u t) x (u t x)) P :=
    regular_transport hu hP hd
  have s1 := rot_smooth hu (u t) hu
  have s3 := hc (u t) hu
  have s12 : IsSmooth fun x => rot (u t) x (u t x) + u t x := ContMDiff.add_section s1 hu
  have e1 : l2In (interior_F c (u t)) P = l2In (fun x => rot (u t) x (u t x)) P + l2In (u t) P
      - l2In (fun x => c x (u t x)) P := by
    rw [← regular_l2_add s1 hu hP, ← regular_l2_sub s12 s3 hP]
    rfl
  rw [regular_l2_add (interior_F_smooth hc hu) (codiff_smooth (rot_smooth hu)) hP, e1]
  rw [h2, regular_h1In hu hP] at h1
  refine h1.trans ?_
  ring

/-- The square integral of the velocity is bounded. -/
theorem interior_energy (hc : SmoothEndo c) (h : IsClassical c T u p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ico 0 T, l2In (u t) (u t) ≤ K := by
  obtain ⟨C, hC, hb⟩ := regular_endo_bound (T := 1) (B := fun _ x => c x)
    (fun X hX => (regular_const hX).endo hc) (b := 0) one_pos
  suffices key : ∀ t ∈ Ico 0 T, l2In (interior_w T u t) (u t) + l2In (u t) (interior_w T u t) + 0
      ≤ 2 * C * l2In (u t) (u t) + 0 by
    obtain ⟨K, hK, h1, -⟩ := interior_gronwall (T := T) (e := fun t => l2In (u t) (u t))
      (d := fun _ => 0) (a := fun _ => 2 * C) (b := fun _ => 0)
      (fun t ht => regular_l2In_deriv h.smooth_u h.smooth_u ht) (fun t _ => regular_l2_nonneg _)
      continuousOn_const (fun _ _ => le_rfl) (interior_prim_const (by positivity))
      (fun _ _ => by positivity) (interior_prim_const le_rfl) (fun _ _ => le_rfl) key
    exact ⟨K, hK, h1⟩
  intro t ht
  have hu := h.smooth_u.slice ht
  have h2 := regular_tested hc hu (h.smooth_u.deriv.slice ht) (regular_fun_slice h.smooth_p ht)
    hu (h.div_free t ht) (h.momentum t ht)
  have h3 : l2In (fun x => nabla (u t) x (u t x)) (u t) = 0 :=
    regular_transport_self hu (h.div_free t ht) hu
  have h4 := (regular_l2_nonneg (u t)).trans (regular_l2_le_h1 (u t))
  have h5 : l2In (fun x => c x (u t x)) (u t) ≤ C * l2In (u t) (u t) := by
    rw [l2In, l2In, ← integral_const_mul]
    refine integral_mono (regular_inner_int (hc _ hu) hu)
      ((regular_inner_int hu hu).const_mul C) fun x => ?_
    simp only [real_inner_self_eq_norm_sq]
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖c x (u t x)‖ * ‖u t x‖ ≤ C * ‖u t x‖ * ‖u t x‖ := by
          gcongr
          exact hb 0 ⟨le_rfl, le_rfl⟩ x _
      _ = _ := by ring
  have h6 : l2In (interior_w T u t) (u t) ≤ C * l2In (u t) (u t) := by
    refine (le_of_eq h2).trans ?_
    linarith
  rw [regular_l2_comm (u t)]
  linarith

/-! ### The first level -/

theorem interior_joint_two {a b : ℝ → VF M} (ha : JointSmooth (Ico 0 T) a)
    (hd : ∀ t ∈ Ico 0 T, ∀ x, divg (a t) x = 0) (hb : JointSmooth (Ico 0 T) b) :
    JointSmoothFun (Ico 0 T) fun t x => twoInner (rot (a t) x) (rot (b t) x) := by
  have h1 := (regular_joint_codiff ha hd).inner hb
  have h2 := (ha.rot hb).divg
  have h3 : JointSmoothFun (Ico 0 T) fun t x => ⟪codiff (rot (a t)) x, b t x⟫_ℝ
      - divg (fun y => rot (a t) y (b t y)) x := ContMDiffOn.sub h1 h2
  refine h3.congr fun z hz => ?_
  simp only
  rw [volume_divg_endo (rot_smooth (ha.slice hz.1)) (regular_rot_skew _) (hb.slice hz.1), twoInner]
  ring

theorem interior_joint_weight (hχ : interior_Cut V χ) :
    JointSmoothFun (Ico 0 T) fun (_ : ℝ) x => χ x ^ 2 :=
  ((hχ.smooth.pow 2).comp contMDiff_snd).contMDiffOn

theorem interior_two_deriv (hu : JointSmooth (Ico 0 T) u) {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) :
    HasDerivWithinAt (fun s => twoInner (rot (u s) x) (rot (u s) x))
      (2 * twoInner (rot (u t) x) (rot (interior_w T u t) x)) (Ico 0 T) t := by
  have h0 : ∀ i ∈ Finset.univ, HasDerivWithinAt
      (fun s => ⟪rot (u s) x (frame x i), rot (u s) x (frame x i)⟫_ℝ)
      (⟪rot (u t) x (frame x i), rot (interior_w T u t) x (frame x i)⟫_ℝ
        + ⟪rot (interior_w T u t) x (frame x i), rot (u t) x (frame x i)⟫_ℝ) (Ico 0 T) t :=
    fun i _ => (hu.deriv_rot ht x (frame x i)).inner ℝ (hu.deriv_rot ht x (frame x i))
  have h2 := HasDerivWithinAt.fun_sum h0
  have h1 := h2.const_mul (1 / 2 : ℝ)
  refine h1.congr_deriv ?_
  have h3 : ∀ i, ⟪rot (u t) x (frame x i), rot (interior_w T u t) x (frame x i)⟫_ℝ
      + ⟪rot (interior_w T u t) x (frame x i), rot (u t) x (frame x i)⟫_ℝ
      = 2 * ⟪rot (u t) x (frame x i), rot (interior_w T u t) x (frame x i)⟫_ℝ := fun i => by
    rw [real_inner_comm (rot (u t) x (frame x i)) (rot (interior_w T u t) x (frame x i))]
    exact (two_mul _).symm
  rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum, twoInner]
  ring

theorem interior_smul_skew (f : M → ℝ) (v : VF M) (x : M) (a b : TangentSpace (𝓡 3) x) :
    ⟪(f x • rot v x) a, b⟫_ℝ = - ⟪a, (f x • rot v x) b⟫_ℝ := by
  rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
    regular_rot_skew]
  ring

/-- The energy inequality for the two-form of the velocity. -/
theorem interior_motion_one (hc : SmoothEndo c) (h : IsClassical c T u p)
    (hp : interior_Pair V η χ) : ∃ (K : ℝ) (e' : ℝ → ℝ), 0 < K ∧ ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s => interior_R χ (u s)) (e' t) (Ico 0 T) t ∧
        e' t + interior_L χ (codiff (rot (u t)))
          ≤ 4 * interior_L χ (interior_F c (u t)) + K * interior_R η (u t) := by
  obtain ⟨K, hK, hg⟩ := hp.grad_le
  have hχ := hp.inner
  have hw := h.smooth_u.deriv
  have j1 : JointSmoothFun (Ico 0 T) fun t x =>
      χ x ^ 2 * twoInner (rot (u t) x) (rot (u t) x) :=
    ContMDiffOn.mul (interior_joint_weight (T := T) hχ)
      (interior_joint_two h.smooth_u h.div_free h.smooth_u)
  have j0 : JointSmoothFun (Ico 0 T) fun t x =>
      2 * twoInner (rot (u t) x) (rot (interior_w T u t) x) :=
    ContMDiffOn.mul (contMDiffOn_const (c := (2 : ℝ)))
      (interior_joint_two h.smooth_u h.div_free hw)
  have j2 : JointSmoothFun (Ico 0 T) fun t x =>
      χ x ^ 2 * (2 * twoInner (rot (u t) x) (rot (interior_w T u t) x)) :=
    ContMDiffOn.mul (interior_joint_weight (T := T) hχ) j0
  refine ⟨32 * K, fun t => ∫ x, χ x ^ 2 * (2 * twoInner (rot (u t) x)
    (rot (interior_w T u t) x)) ∂(vol M), by positivity, fun t ht => ⟨?_, ?_⟩⟩
  · exact regular_integral_deriv j1 j2 (fun t ht x =>
      (interior_two_deriv h.smooth_u ht x).const_mul (χ x ^ 2)) ht
  have hu := h.smooth_u.slice ht
  have hwt : IsSmooth (interior_w T u t) := hw.slice ht
  have hj : IsSmooth (codiff (rot (u t))) := codiff_smooth (rot_smooth hu)
  have hF := interior_F_smooth hc hu
  have hB := interior_smul_endo (hχ.smooth.pow 2) (rot_smooth hu)
  set P : VF M := codiff fun x => χ x ^ 2 • rot (u t) x with hP
  have hPs : IsSmooth P := codiff_smooth hB
  have hPd : ∀ x, divg P x = 0 := divg_codiff hB (interior_smul_skew (fun x => χ x ^ 2) (u t))
  have e1 : ∫ x, χ x ^ 2 * (2 * twoInner (rot (u t) x) (rot (interior_w T u t) x)) ∂(vol M)
      = 2 * l2In (interior_w T u t) P := by
    have h1 := integral_codiff hB (interior_smul_skew (fun x => χ x ^ 2) (u t)) hwt
    rw [regular_l2_comm, l2In, hP, h1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [interior_two_smul]
    ring
  have hFj : IsSmooth fun x => interior_F c (u t) x + codiff (rot (u t)) x :=
    ContMDiff.add_section hF hj
  have i1 := volume_integrable (interior_L_cont hχ.smooth hj)
  have i2 := volume_integrable (interior_L_cont hχ.smooth hF)
  have i3 := volume_integrable (interior_R_cont hp.outer.smooth hu)
  have i0 : Integrable (fun x => 2 * -⟪interior_F c (u t) x + codiff (rot (u t)) x, P x⟫_ℝ)
      (vol M) := (regular_inner_int hFj hPs).neg.const_mul 2
  beta_reduce
  rw [e1, interior_tested hc h ht hPs hPd, l2In, ← integral_neg, ← integral_const_mul, interior_L,
    interior_L, interior_R, ← integral_const_mul, ← integral_const_mul, ← integral_add i0 i1,
    ← integral_add (i2.const_mul 4) (i3.const_mul _)]
  refine integral_mono (i0.add i1) ((i2.const_mul 4).add (i3.const_mul _)) fun x => ?_
  have h1 : P x = χ x • (χ x • codiff (rot (u t)) x - (2 : ℝ) • rot (u t) x (grad χ x)) := by
    rw [hP, interior_codiff_smul (hχ.smooth.pow 2) (rot_smooth hu) x, interior_grad_sq hχ.smooth,
      map_smul]
    module
  have h2 := interior_absorb (χ x • codiff (rot (u t)) x) (χ x • interior_F c (u t) x)
    ((2 : ℝ) • rot (u t) x (grad χ x))
  have h3 : ⟪interior_F c (u t) x + codiff (rot (u t)) x, P x⟫_ℝ
      = ⟪χ x • codiff (rot (u t)) x - (2 : ℝ) • rot (u t) x (grad χ x),
        χ x • codiff (rot (u t)) x + χ x • interior_F c (u t) x⟫_ℝ := by
    rw [h1, real_inner_smul_right, real_inner_comm, ← real_inner_smul_right, smul_add,
      add_comm (χ x • interior_F c (u t) x)]
  have h4 := interior_apply_sq (rot (u t) x) (grad χ x)
  have h5 := mul_le_mul_of_nonneg_left (hg x) (regular_two_nonneg (rot (u t) x))
  rw [← h3] at h2
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
  simp only
  nlinarith

/-! ### The second level -/

theorem interior_l2_zero (X : VF M) : l2In X (fun _ => 0) = 0 := by simp [l2In]

/-- The time derivative of the codifferential of the two-form, tested with a field. -/
theorem interior_codiff_deriv (h : IsClassical c T u p) (hχ : interior_Cut V χ) {t : ℝ}
    (ht : t ∈ Ico 0 T) {φ : VF M} (hφ : IsSmooth φ) :
    l2In (interior_w T (fun s x => χ x • codiff (rot (u s)) x) t) φ
      = l2In (interior_w T u t) (codiff (rot fun x => χ x • φ x)) := by
  have hj := regular_joint_codiff h.smooth_u h.div_free
  have hχj : JointSmoothFun (Ico 0 T) fun (_ : ℝ) x => χ x :=
    (hχ.smooth.comp contMDiff_snd).contMDiffOn
  have hV : JointSmooth (Ico 0 T) fun s x => χ x • codiff (rot (u s)) x := hχj.smul hj
  have hψ := interior_smul_smooth hχ.smooth hφ
  have hP : IsSmooth (codiff (rot fun x => χ x • φ x)) := codiff_smooth (rot_smooth hψ)
  have hz : ∀ X : VF M, (fun x => derivWithin (fun _ : ℝ => X x) (Ico 0 T) t)
      = fun _ => (0 : E) := fun X => by
    funext x
    exact (hasDerivWithinAt_const t (Ico 0 T) (X x)).derivWithin (uniqueDiffOn_Ico 0 T t ht)
  have d1 := regular_l2In_deriv hV (regular_const hφ) ht
  have d2 := regular_l2In_deriv h.smooth_u (regular_const hP) ht
  rw [hz] at d1 d2
  have z1 : ∀ X : VF M, l2In X (fun _ => (0 : E)) = 0 := interior_l2_zero
  rw [z1, add_zero] at d1 d2
  have e1 : ∀ s ∈ Ico 0 T, l2In (fun x => χ x • codiff (rot (u s)) x) φ
      = l2In (u s) (codiff (rot fun x => χ x • φ x)) := by
    intro s hs
    have hu := h.smooth_u.slice hs
    have a1 := integral_codiff (rot_smooth hu) (regular_rot_skew (u s)) hψ
    have a2 := integral_codiff (rot_smooth hψ) (regular_rot_skew _) hu
    rw [regular_l2_comm (u s), l2In, l2In, a2]
    simp only [interior_two_comm (rot (fun x => χ x • φ x) _)]
    rw [← a1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [real_inner_smul_left, real_inner_smul_right]
  have d3 := d2.congr e1 (e1 t ht)
  exact (uniqueDiffOn_Ico 0 T t ht).eq_deriv _ d1 d3

/-- The energy inequality for the codifferential of the two-form of the velocity. -/
theorem interior_motion_two (hc : SmoothEndo c) (h : IsClassical c T u p)
    (hp : interior_Pair V η χ) : ∃ (K : ℝ) (e' : ℝ → ℝ), 0 < K ∧ ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s => interior_L χ (codiff (rot (u s)))) (e' t) (Ico 0 T) t ∧
        e' t ≤ 4 * interior_R χ (interior_F c (u t))
          + K * interior_L η (codiff (rot (u t))) := by
  obtain ⟨K, hK, hg⟩ := hp.grad_le
  have hχ := hp.inner
  have hjj := regular_joint_codiff h.smooth_u h.div_free
  have hχj : JointSmoothFun (Ico 0 T) fun (_ : ℝ) x => χ x :=
    (hχ.smooth.comp contMDiff_snd).contMDiffOn
  have hV : JointSmooth (Ico 0 T) fun s x => χ x • codiff (rot (u s)) x := hχj.smul hjj
  refine ⟨32 * K, fun t => 2 * l2In (interior_w T (fun s x => χ x • codiff (rot (u s)) x) t)
    (fun x => χ x • codiff (rot (u t)) x), by positivity, fun t ht => ⟨?_, ?_⟩⟩
  · have d1 := regular_l2In_deriv hV hV ht
    simp only [interior_L_eq] at d1
    refine d1.congr_deriv ?_
    rw [regular_l2_comm (fun x => χ x • codiff (rot (u t)) x)]
    exact (two_mul _).symm
  have hu := h.smooth_u.slice ht
  have hj : IsSmooth (codiff (rot (u t))) := codiff_smooth (rot_smooth hu)
  have hF := interior_F_smooth hc hu
  have hφ : IsSmooth fun x => χ x • codiff (rot (u t)) x := hV.slice ht
  have hψ := interior_smul_smooth hχ.smooth hφ
  have hP : IsSmooth (codiff (rot fun x => χ x • χ x • codiff (rot (u t)) x)) :=
    codiff_smooth (rot_smooth hψ)
  have hFj : IsSmooth fun x => interior_F c (u t) x + codiff (rot (u t)) x :=
    ContMDiff.add_section hF hj
  have a1 := integral_codiff (rot_smooth hψ) (regular_rot_skew _) hFj
  have i1 := volume_integrable (levelChart_twoInner_continuous hψ hFj)
  have i2 := volume_integrable (interior_R_cont hχ.smooth hF)
  have i3 := volume_integrable (interior_L_cont hp.outer.smooth hj)
  simp only
  rw [interior_codiff_deriv h hχ ht hφ, interior_tested hc h ht hP
    (divg_codiff (rot_smooth hψ) (regular_rot_skew _)), regular_l2_comm, l2In, a1, ← integral_neg,
    ← integral_const_mul, interior_R, interior_L, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i2.const_mul 4) (i3.const_mul _)]
  refine integral_mono (i1.neg.const_mul 2) ((i2.const_mul 4).add (i3.const_mul _)) fun x => ?_
  have h1 : rot (fun x => χ x • χ x • codiff (rot (u t)) x) x
      = χ x • (χ x • rot (codiff (rot (u t))) x
        - (-2 : ℝ) • interior_wedge χ (codiff (rot (u t))) x) := by
    have b1 := interior_rot_smul hχ.smooth hφ x
    rw [interior_rot_smul hχ.smooth hj x] at b1
    rw [b1]
    have b2 : interior_wedge χ (fun x => χ x • codiff (rot (u t)) x) x
        = χ x • interior_wedge χ (codiff (rot (u t))) x := by
      ext v
      simp only [interior_wedge_apply, _root_.smul_apply, real_inner_smul_left]
      module
    rw [b2]
    module
  have h2 := interior_two_absorb (χ x • rot (codiff (rot (u t))) x)
    (χ x • rot (interior_F c (u t)) x) ((-2 : ℝ) • interior_wedge χ (codiff (rot (u t))) x)
  have h3 : twoInner (rot (fun x => χ x • χ x • codiff (rot (u t)) x) x)
        (rot (fun x => interior_F c (u t) x + codiff (rot (u t)) x) x)
      = twoInner (χ x • rot (codiff (rot (u t))) x
          - (-2 : ℝ) • interior_wedge χ (codiff (rot (u t))) x)
        (χ x • rot (codiff (rot (u t))) x + χ x • rot (interior_F c (u t)) x) := by
    rw [h1, interior_rot_add hF hj, interior_two_smul, interior_two_comm, ← interior_two_smul,
      interior_two_comm, smul_add, add_comm (χ x • rot (interior_F c (u t)) x)]
  rw [← h3] at h2
  simp only [interior_two_smul_self] at h2
  have h4 := interior_wedge_sq χ (codiff (rot (u t))) x
  have h5 := mul_le_mul_of_nonneg_right (hg x) (sq_nonneg ‖codiff (rot (u t)) x‖)
  have h6 : 0 ≤ χ x ^ 2 * twoInner (rot (codiff (rot (u t))) x) (rot (codiff (rot (u t))) x) :=
    mul_nonneg (sq_nonneg _) (regular_two_nonneg _)
  simp only
  nlinarith

end ClosedNS
