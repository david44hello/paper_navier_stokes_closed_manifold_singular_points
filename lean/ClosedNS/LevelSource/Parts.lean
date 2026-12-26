-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelSource.Local

/-!
# Integration by parts for the curl, and test fields

The curl is symmetric, also for fields that are smooth only near the support of the test field.
A smooth field on an open set that is orthogonal to all test fields is zero.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Manifold

noncomputable section

namespace ClosedNS

open Flat (E ee)

variable {F F₁ F₂ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- A function that is smooth on an open set and zero near every point outside is smooth. -/
theorem levelSource_contDiff_of {W K : Set E} (hW : IsOpen W) (hK : IsClosed K) (hKW : K ⊆ W)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f W) (h0 : ∀ y, y ∉ K → f y = 0) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ W
  · exact hf.contDiffAt (hW.mem_nhds hy)
  · have h1 : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy (hKW h)] with z hz using h0 z hz
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-- A field that is smooth on an open set agrees near a compact subset with a smooth field. -/
theorem levelSource_extend {W K : Set E} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f W) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ y ∈ K, g =ᶠ[𝓝 y] f := by
  obtain ⟨T, hT, hKT, hTW⟩ := exists_compact_between hK hW hKW
  obtain ⟨η, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, E)
    hK.isClosed hKT
  have hη : ContDiff ℝ ∞ (fun y => η y) := η.contMDiff.contDiff
  refine ⟨fun y => η y • f y, levelSource_contDiff_of hW hT.isClosed hTW
    (hη.contDiffOn.smul hf) fun y hy => by rw [h2 y hy, zero_smul], fun y hy => ?_⟩
  filter_upwards [(eventually_nhdsSet_iff_forall.1 h1) y hy] with z hz
  rw [hz, one_smul]

theorem levelSource_curl_congr {u v : E → E} {x : E} (h : u =ᶠ[𝓝 x] v) :
    Flat.curl u x = Flat.curl v x := by
  rw [Flat.heatPot_curl_eq, Flat.heatPot_curl_eq, h.fderiv_eq]

theorem levelSource_curl_zero {u : E → E} {x : E} (h : x ∉ tsupport u) : Flat.curl u x = 0 := by
  rw [levelSource_curl_congr (notMem_tsupport_iff_eventuallyEq.1 h), Flat.heatPot_curl_eq]
  simp

theorem levelSource_curl_smoothOn {W : Set E} (hW : IsOpen W) {u : E → E}
    (hu : ContDiffOn ℝ ∞ u W) : ContDiffOn ℝ ∞ (Flat.curl u) W :=
  Flat.heatPot_curlL.contDiff.comp_contDiffOn (hu.fderiv_of_isOpen hW (by simp))

/-- The integral of one term of the product rule. -/
theorem levelSource_parts_one {X Y : E → E} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hc : HasCompactSupport Y) (i j k : Fin 3) :
    Integrable (fun x => fderiv ℝ X x (ee i) j * Y x k + X x j * fderiv ℝ Y x (ee i) k)
      (volume : Measure E) ∧
    ∫ x, (fderiv ℝ X x (ee i) j * Y x k + X x j * fderiv ℝ Y x (ee i) k) = 0 := by
  have hj : ∀ {Z : E → E} (hZ : ContDiff ℝ ∞ Z) (j : Fin 3), ContDiff ℝ ∞ (fun x => Z x j) :=
    fun hZ j => (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.comp hZ
  have hd : ∀ {Z : E → E} (hZ : ContDiff ℝ ∞ Z) (j : Fin 3) (x : E),
      fderiv ℝ (fun x => Z x j) x (ee i) = fderiv ℝ Z x (ee i) j := by
    intro Z hZ j x
    have h := ((EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt.comp x
      (hZ.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun x => Z x j) x = _ at h
    rw [h]; rfl
  have hdc : ∀ {Z : E → E} (hZ : ContDiff ℝ ∞ Z) (j : Fin 3),
      Continuous fun x => fderiv ℝ Z x (ee i) j := fun hZ j =>
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.comp
      ((hZ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hck : HasCompactSupport fun x => Y x k :=
    hc.comp_left (g := fun v : E => v k) (by simp)
  have hck' : HasCompactSupport fun x => fderiv ℝ Y x (ee i) k :=
    (hc.fderiv ℝ).comp_left (g := fun D : E →L[ℝ] E => D (ee i) k) (by simp)
  have i1 : Integrable (fun x => fderiv ℝ X x (ee i) j * Y x k) (volume : Measure E) :=
    ((hdc hX j).mul (hj hY k).continuous).integrable_of_hasCompactSupport hck.mul_left
  have i2 : Integrable (fun x => X x j * fderiv ℝ Y x (ee i) k) (volume : Measure E) :=
    ((hj hX j).continuous.mul (hdc hY k)).integrable_of_hasCompactSupport hck'.mul_left
  have i3 : Integrable (fun x => X x j * Y x k) (volume : Measure E) :=
    ((hj hX j).continuous.mul (hj hY k).continuous).integrable_of_hasCompactSupport hck.mul_left
  refine ⟨i1.add i2, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := fun x => X x j) (g := fun x => Y x k) (v := ee i) (by simpa only [hd hX j] using i1)
    (by simpa only [hd hY k] using i2) i3
    (fun x _ => (hj hX j).differentiable (by simp) x)
    (fun x _ => (hj hY k).differentiable (by simp) x)
  simp only [hd hX j, hd hY k] at h
  rw [integral_add i1 i2, h, add_neg_cancel]

/-- The curl is symmetric. -/
theorem levelSource_curl_parts {X Y : E → E} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hc : HasCompactSupport Y) :
    ∫ x, inner ℝ (Flat.curl X x) (Y x) = ∫ x, inner ℝ (X x) (Flat.curl Y x) := by
  have hXc : Continuous (Flat.curl X) := Flat.heatPot_curlL.continuous.comp
    (hX.continuous_fderiv (by simp))
  have hYc : Continuous (Flat.curl Y) := Flat.heatPot_curlL.continuous.comp
    (hY.continuous_fderiv (by simp))
  have hcc : HasCompactSupport (Flat.curl Y) :=
    (hc.fderiv ℝ).comp_left (g := fun D => Flat.heatPot_curlL D) (by simp)
  have j1 : Integrable (fun x => inner ℝ (Flat.curl X x) (Y x)) (volume : Measure E) :=
    (hXc.inner hY.continuous).integrable_of_hasCompactSupport
      (hc.mono fun x hx h => hx (by simp only [h, inner_zero_right]))
  have j2 : Integrable (fun x => inner ℝ (X x) (Flat.curl Y x)) (volume : Measure E) :=
    (hX.continuous.inner hYc).integrable_of_hasCompactSupport
      (hcc.mono fun x hx h => hx (by simp only [h, inner_zero_right]))
  have P := levelSource_parts_one hX hY hc
  rw [← sub_eq_zero, ← integral_sub j1 j2]
  have h1 : ∀ x, inner ℝ (Flat.curl X x) (Y x) - inner ℝ (X x) (Flat.curl Y x)
      = ((((((fderiv ℝ X x (ee 1) 2 * Y x 0 + X x 2 * fderiv ℝ Y x (ee 1) 0)
        - (fderiv ℝ X x (ee 2) 1 * Y x 0 + X x 1 * fderiv ℝ Y x (ee 2) 0))
        + (fderiv ℝ X x (ee 2) 0 * Y x 1 + X x 0 * fderiv ℝ Y x (ee 2) 1))
        - (fderiv ℝ X x (ee 0) 2 * Y x 1 + X x 2 * fderiv ℝ Y x (ee 0) 1))
        + (fderiv ℝ X x (ee 0) 1 * Y x 2 + X x 1 * fderiv ℝ Y x (ee 0) 2))
        - (fderiv ℝ X x (ee 1) 0 * Y x 2 + X x 0 * fderiv ℝ Y x (ee 1) 2)) := by
    intro x
    simp [Flat.curl, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  simp_rw [h1]
  rw [integral_sub, integral_add, integral_sub, integral_add, integral_sub]
  · simp only [(P _ _ _).2]; norm_num
  all_goals first
    | exact (P _ _ _).1
    | exact ((P _ _ _).1.sub (P _ _ _).1)
    | exact ((P _ _ _).1.sub (P _ _ _).1).add (P _ _ _).1
    | exact (((P _ _ _).1.sub (P _ _ _).1).add (P _ _ _).1).sub (P _ _ _).1
    | exact ((((P _ _ _).1.sub (P _ _ _).1).add (P _ _ _).1).sub (P _ _ _).1).add (P _ _ _).1

/-- The curl is symmetric, for a field that is smooth near the support of the test field. -/
theorem levelSource_curl_parts_on {W : Set E} (hW : IsOpen W) {X Y : E → E}
    (hX : ContDiffOn ℝ ∞ X W) (hY : ContDiff ℝ ∞ Y) (hc : HasCompactSupport Y)
    (hs : tsupport Y ⊆ W) :
    ∫ x, inner ℝ (Flat.curl X x) (Y x) = ∫ x, inner ℝ (X x) (Flat.curl Y x) := by
  obtain ⟨X', hX', h⟩ := levelSource_extend hW hc.isCompact hs hX
  have h1 : (fun x => inner ℝ (Flat.curl X x) (Y x)) = fun x => inner ℝ (Flat.curl X' x) (Y x) := by
    funext x
    by_cases hx : x ∈ tsupport Y
    · rw [levelSource_curl_congr (h x hx)]
    · rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right, inner_zero_right]
  have h2 : (fun x => inner ℝ (X x) (Flat.curl Y x)) = fun x => inner ℝ (X' x) (Flat.curl Y x) := by
    funext x
    by_cases hx : x ∈ tsupport Y
    · rw [(h x hx).self_of_nhds]
    · rw [levelSource_curl_zero hx, inner_zero_right, inner_zero_right]
  rw [h1, h2, levelSource_curl_parts hX' hY hc]

/-- A smooth field on an open set that is orthogonal to all test fields in the set is zero. -/
theorem levelSource_eq_zero {W : Set E} (hW : IsOpen W) {g : E → E} (hg : ContDiffOn ℝ ∞ g W)
    (h : ∀ V : E → E, ContDiff ℝ ∞ V → HasCompactSupport V → tsupport V ⊆ W →
      ∫ x, inner ℝ (g x) (V x) = 0) : ∀ y ∈ W, g y = 0 := by
  intro y hy
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hy)
  let η : ContDiffBump y := ⟨r / 2, r, by positivity, by linarith⟩
  have hts : tsupport (fun x => η x • g x) ⊆ closedBall y r :=
    (tsupport_smul_subset_left _ _).trans η.tsupport_eq.subset
  have hV : ContDiff ℝ ∞ fun x => η x • g x :=
    levelSource_contDiff_of hW isClosed_closedBall hrW (η.contDiff.contDiffOn.smul hg)
      fun z hz => image_eq_zero_of_notMem_tsupport (f := fun x => η x • g x) fun hz' => hz (hts hz')
  have hVc : HasCompactSupport fun x => η x • g x :=
    (isCompact_closedBall y r).of_isClosed_subset (isClosed_tsupport _) hts
  have h1 := h _ hV hVc (hts.trans hrW)
  have h2 : ∀ x, inner ℝ (g x) (η x • g x) = η x * ‖g x‖ ^ 2 := fun x => by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [h2] at h1
  have h3 : (fun x => η x * ‖g x‖ ^ 2) = fun x => inner ℝ (η x • g x) (g x) := by
    funext x; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hcont : Continuous fun x => η x * ‖g x‖ ^ 2 := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ W
    · have := (hg.contDiffAt (hW.mem_nhds hx)).continuousAt
      exact η.continuous.continuousAt.mul (this.norm.pow 2)
    · have hx' : x ∉ tsupport η := fun h' => hx (hrW (η.tsupport_eq.subset h'))
      refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with z hz
      simp [hz]
  have hsupp : HasCompactSupport fun x => η x * ‖g x‖ ^ 2 := η.hasCompactSupport.mul_right
  have h4 := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg η.nonneg (sq_nonneg _))
    (hcont.integrable_of_hasCompactSupport hsupp)).1 h1
  have h5 := congrFun ((hcont.ae_eq_iff_eq volume continuous_zero).1 h4) y
  have h6 : η y = 1 := η.one_of_mem_closedBall (mem_closedBall_self (by positivity))
  simpa [h6] using h5

end ClosedNS
