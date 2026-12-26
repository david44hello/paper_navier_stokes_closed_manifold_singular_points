-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Model.Calc
public import ClosedNS.Flat.Flow.Convolution
public import ClosedNS.Flat.Evolution

/-!
# The weak form of an evolution equation and its integral form

`V` is a Hilbert space with a bounded injective map `j` of norm at most one and of dense range
into a Hilbert space `H`. The form of `V` defines a positive operator `L` on `H`, with inverse
`j j*`, and `j* j` is the inverse of `L` on `V`. The weak form of `∂ₜ u + L u = q` is
equivalent to the variation of constants formula.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

open Flat

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The inverse of `L` on `V`. -/
def model_P (j : V →L[ℝ] H) : V →L[ℝ] V := formFlow_adj j ∘L j

theorem model_P_apply (j : V →L[ℝ] H) (v : V) : model_P j v = formFlow_adj j (j v) := rfl

theorem model_P_inner (j : V →L[ℝ] H) (v w : V) : ⟪model_P j v, w⟫_ℝ = ⟪j v, j w⟫_ℝ := by
  rw [model_P_apply, formFlow_adj_left]

variable {j : V →L[ℝ] H} (hn : ∀ v, ‖j v‖ ≤ ‖v‖) (hj : Function.Injective j)
  (hd : DenseRange j)

include hn in
theorem model_P_isRes : formFlow_IsRes (model_P j) where
  symm x y := by rw [model_P_inner, real_inner_comm (model_P j y), model_P_inner, real_inner_comm]
  nonneg x := by rw [model_P_inner, real_inner_self_eq_norm_sq]; positivity
  le_one x := by
    rw [model_P_inner, real_inner_self_eq_norm_sq]
    have := hn x
    gcongr

include hj in
theorem model_P_ker (v : V) (hv : model_P j v = 0) : v = 0 := by
  have h1 : ‖j v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← model_P_inner, hv, inner_zero_left]
  exact hj (by simpa using h1)

omit [CompleteSpace V] in
include hn in
theorem model_adj_norm [CompleteSpace V] (h : H) : ‖formFlow_adj j h‖ ≤ ‖h‖ := by
  have h1 : ‖formFlow_adj j h‖ ^ 2 ≤ ‖h‖ * ‖formFlow_adj j h‖ := by
    rw [← real_inner_self_eq_norm_sq, formFlow_adj_left]
    exact (real_inner_le_norm _ _).trans (by gcongr; exact hn _)
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg h]

include hn in
theorem model_K_isRes : formFlow_IsRes (formFlow_R j) where
  symm x y := (formFlow_adj_right j y (formFlow_adj j x)).symm.trans
    (formFlow_adj_left j x (formFlow_adj j y))
  nonneg x := by
    rw [formFlow_R_apply, ← formFlow_adj_right, real_inner_self_eq_norm_sq]; positivity
  le_one x := by
    rw [formFlow_R_apply, ← formFlow_adj_right, real_inner_self_eq_norm_sq]
    have := model_adj_norm hn x
    gcongr

include hd in
theorem model_adj_injective (h : H) (hh : formFlow_adj j h = 0) : h = 0 := by
  refine hd.eq_zero_of_inner_left (𝕜 := ℝ) fun v => ?_
  rw [← formFlow_adj_left, hh, inner_zero_left]

include hd in
theorem model_K_ker (h : H) (hh : formFlow_R j h = 0) : h = 0 :=
  model_adj_injective hd h (formFlow_adj_eq_zero h hh)

theorem model_j_P : j ∘L model_P j = formFlow_R j ∘L j := rfl

theorem model_adj_K : formFlow_adj j ∘L formFlow_R j = model_P j ∘L formFlow_adj j := rfl

include hn in
theorem model_jD_norm {t : ℝ} (ht : 0 < t) :
    ‖j ∘L model_D (model_P j) t‖ ≤ t ^ (-(1 / 2) : ℝ) := by
  have hP := model_P_isRes hn
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, model_rpow_sq ht, ContinuousLinearMap.comp_apply, ← real_inner_self_eq_norm_sq,
    ← model_P_inner, model_R_D hP ht]
  refine (real_inner_le_norm _ _).trans ?_
  have h1 := (model_S (model_P j) t).le_of_opNorm_le (model_S_norm hP ht.le) v
  have h2 := (model_D (model_P j) t).le_of_opNorm_le (model_D_norm hP ht) v
  calc _ ≤ (1 * ‖v‖) * (t⁻¹ * ‖v‖) := by gcongr
    _ = t⁻¹ * ‖v‖ ^ 2 := by ring

theorem model_jD_cont (v : V) :
    ContinuousOn (fun t => (j ∘L model_D (model_P j) t) v) (Ioi 0) :=
  j.continuous.comp_continuousOn (model_D_cont v)

/-- A convolution in time with the kernel `j L e^{-tL}` is continuous on a closed interval. -/
theorem model_conv_cont {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {K : ℝ → V →L[ℝ] Y} (hK : ∀ t, 0 < t → ‖K t‖ ≤ t ^ (-(1 / 2) : ℝ))
    (hKc : ∀ v, ContinuousOn (fun t => K t v) (Ioi 0)) {b : ℝ} {q : ℝ → V}
    (hq : ContinuousOn q (Icc 0 b)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, K (t - s) (q s)) (Icc 0 b) := by
  rcases lt_or_ge b 0 with hb | hb
  · rw [Icc_eq_empty hb.not_ge]; exact continuousOn_empty _
  set c := b + 1 with hc
  have hc0 : 0 < c := by linarith
  set q' : ℝ → V := fun s => q (max 0 (min s b)) with hq'
  have hmaps : ∀ s, max 0 (min s b) ∈ Icc 0 b := fun s =>
    ⟨le_max_left _ _, max_le hb (min_le_right _ _)⟩
  have hq'c : Continuous q' := hq.comp_continuous (by fun_prop) hmaps
  have h1 := (convolution_continuousOn (a := 1 / 2) (C := c ^ (-(1 / 2) : ℝ)) (by norm_num)
    (by norm_num) (K := fun r => K (c * r)) (fun r hr => by
      rw [← Real.mul_rpow hc0.le hr.1.le]
      exact hK _ (mul_pos hc0 hr.1)) (fun v => (hKc v).comp (by fun_prop) fun r hr =>
        mul_pos hc0 hr.1) (F := fun s => q' (c * s)) (by fun_prop)).2
  have h2 : ContinuousOn (fun t => c • ∫ s in (0 : ℝ)..(c⁻¹ * t), K (c * (c⁻¹ * t - s))
      (q' (c * s))) (Icc 0 b) := by
    refine continuousOn_const.smul (h1.comp (f := fun t => c⁻¹ * t) (by fun_prop) fun t ht => ?_)
    refine ⟨mul_nonneg (inv_nonneg.2 hc0.le) ht.1, ?_⟩
    rw [inv_mul_lt_iff₀ hc0]
    linarith [ht.2]
  refine h2.congr fun t ht => ?_
  have h3 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := c⁻¹ * t)
    (fun s => K (t - s) (q' s)) c
  rw [mul_zero, mul_inv_cancel_left₀ hc0.ne'] at h3
  have h4 : ∫ s in (0 : ℝ)..t, K (t - s) (q s) = ∫ s in (0 : ℝ)..t, K (t - s) (q' s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have : max 0 (min s b) = s := by
      rw [min_eq_left (hs.2.trans ht.2), max_eq_right hs.1]
    simp only [hq', this]
  simp only [h4, ← h3, mul_sub, mul_inv_cancel_left₀ hc0.ne']

theorem model_conv_int {K : ℝ → V →L[ℝ] H} (hK : ∀ t, 0 < t → ‖K t‖ ≤ t ^ (-(1 / 2) : ℝ))
    (hKc : ∀ v, ContinuousOn (fun t => K t v) (Ioi 0)) {t : ℝ} (ht : 0 ≤ t) {q : ℝ → V}
    (hq : ContinuousOn q (Icc 0 t)) :
    IntervalIntegrable (fun s => K (t - s) (q s)) volume 0 t :=
  flow_intervalIntegrable_singular (c := 1) (p := 1 / 2) zero_le_one (by norm_num) (by norm_num)
    (fun s hs => by rw [one_mul]; exact hK s hs) hKc ht hq

/-- A continuous path whose integrals from zero are zero is zero. -/
theorem model_zero_of_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {b : ℝ} (hb : 0 < b) {y : ℝ → X} (hy : ContinuousOn y (Icc 0 b))
    (h : ∀ t ∈ Icc 0 b, ∫ s in (0 : ℝ)..t, y s = 0) : ∀ t ∈ Icc 0 b, y t = 0 := by
  have h1 : EqOn y (fun _ => 0) (Ioo 0 b) := by
    intro t ht
    have hsb : Icc 0 b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h3 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, y s) (y t) t := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hy.continuousAt hsb)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.1.le]
        exact hy.mono (Icc_subset_Icc_right ht.2.le)
      · exact (hy.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have h4 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, y s) 0 t := by
      refine (hasDerivAt_const t (0 : X)).congr_of_eventuallyEq ?_
      filter_upwards [hsb] with u hu using h u hu
    exact h3.unique h4
  exact h1.of_subset_closure hy continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hb.ne])

section Weak

variable {b : ℝ} {u q : ℝ → V}

include hn hj hd

/-- The integrated equation in `V` is the variation of constants formula in `H`. -/
theorem model_mild_iff (hu : ContinuousOn u (Icc 0 b)) (hq : ContinuousOn q (Icc 0 b)) :
    (∀ t ∈ Icc 0 b, model_P j (u t) - model_P j (u 0) = ∫ s in (0 : ℝ)..t, (q s - u s)) ↔
      ∀ t ∈ Icc 0 b, j (u t) = j (model_S (model_P j) t (u 0))
        + ∫ s in (0 : ℝ)..t, j (model_D (model_P j) (t - s) (q s)) := by
  have hP := model_P_isRes hn
  have hK := model_K_isRes hn
  have hPk := model_P_ker hj
  have hKk := model_K_ker hd
  have hju : ContinuousOn (fun t => j (u t)) (Icc 0 b) := j.continuous.comp_continuousOn hu
  have hjq : ContinuousOn (fun t => j (q t)) (Icc 0 b) := j.continuous.comp_continuousOn hq
  have h1 := flow_mild_iff (S := model_S (formFlow_R j)) (B := formFlow_R j) (b := b)
    (w := fun t => j (u t)) (f := fun t => j (q t))
    (k := fun t s => (j ∘L model_D (model_P j) (t - s)) (q s))
    (model_S_zero hKk) (fun t ht => model_S_norm hK ht) (model_S_cont hK) hKk
    (fun t ht x => (model_S_comm hK hK hKk hKk (formFlow_R j) rfl ht x).symm)
    (fun t ht x => model_S_R hK hKk ht x) hju hjq
    (fun t ht => model_conv_int (fun t ht => model_jD_norm hn ht) model_jD_cont ht.1
      (hq.mono (Icc_subset_Icc_right ht.2)))
    (fun t ht s hs => by
      have hts : 0 < t - s := sub_pos.2 hs.2
      rw [ContinuousLinearMap.comp_apply, model_D_comm hP hK j model_j_P, model_R_D hK hts])
  have h2 : (∀ t ∈ Icc 0 b, model_P j (u t) - model_P j (u 0) = ∫ s in (0 : ℝ)..t, (q s - u s)) ↔
      ∀ t ∈ Icc 0 b, formFlow_R j (j (u t)) - formFlow_R j (j (u 0))
        = ∫ s in (0 : ℝ)..t, (j (q s) - j (u s)) := by
    refine forall₂_congr fun t ht => ?_
    have h3 : ∫ s in (0 : ℝ)..t, (j (q s) - j (u s)) = j (∫ s in (0 : ℝ)..t, (q s - u s)) := by
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm]
      · simp only [map_sub]
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.1]
        exact (hq.sub hu).mono (Icc_subset_Icc_right ht.2)
    rw [h3, ← hj.eq_iff, map_sub]
    rfl
  rw [h2, h1]
  refine forall₂_congr fun t ht => ?_
  rw [model_S_comm hP hK hPk hKk j model_j_P ht.1]
  rfl

/-- The time integral of the convolution with `j L e^{-tL}`. -/
theorem model_conv_integral {t : ℝ} (ht : 0 ≤ t) (hq : ContinuousOn q (Icc 0 t)) :
    ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..τ, j (model_D (model_P j) (τ - s) (q s))
      = j (∫ s in (0 : ℝ)..t, (q s - model_S (model_P j) (t - s) (q s))) := by
  have hP := model_P_isRes hn
  have hK := model_K_isRes hn
  have hPk := model_P_ker hj
  have hKk := model_K_ker hd
  have sub : ∀ {τ}, τ ∈ Icc 0 t → Icc 0 τ ⊆ Icc 0 t := fun hτ => Icc_subset_Icc_right hτ.2
  have hSn := fun t ht => model_S_norm hP (t := t) ht
  have hSc := model_S_cont hP
  have hKD := fun t ht => model_jD_norm hn (t := t) ht
  refine (injective_iff_map_eq_zero (formFlow_R j)).2 hKk ?_
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm]
  swap
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact model_conv_cont hKD model_jD_cont hq
  have h1 : ∀ τ ∈ uIcc 0 t, formFlow_R j (∫ s in (0 : ℝ)..τ, j (model_D (model_P j) (τ - s) (q s)))
      = j (∫ s in (0 : ℝ)..τ, model_S (model_P j) (τ - s) (q s)) := by
    intro τ hτ
    rw [uIcc_of_le ht] at hτ
    have hqτ := hq.mono (sub hτ)
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm, ← ContinuousLinearMap.intervalIntegral_comp_comm]
    · refine intervalIntegral.integral_congr_ae ?_
      have : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ τ := by simp [ae_iff]
      filter_upwards [this] with s h1 h2
      rw [uIoc_of_le hτ.1] at h2
      rw [← model_R_D hP (sub_pos.2 (lt_of_le_of_ne h2.2 h1))]
      rfl
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]
      exact flow_continuousOn_conv hSn hSc hqτ
    · exact model_conv_int hKD model_jD_cont hτ.1 hqτ
  have hSconv : ContinuousOn (fun s => model_S (model_P j) (t - s) (q s)) (Icc 0 t) :=
    flow_continuousOn_conv hSn hSc hq
  have hG : ContinuousOn (fun τ => ∫ s in (0 : ℝ)..τ, model_S (model_P j) (τ - s) (q s))
      (Icc 0 t) :=
    model_conv_cont (fun t ht => model_S_norm' hP ht)
      (fun v => (hSc v).mono Ioi_subset_Ici_self) hq
  rw [intervalIntegral.integral_congr h1, ContinuousLinearMap.intervalIntegral_comp_comm]
  swap
  · refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le ht]
  rw [flow_triangle hSn hSc ht hq]
  have h6 : ∀ s ∈ uIcc 0 t, ∫ τ in s..t, model_S (model_P j) (τ - s) (q s)
      = model_P j (q s - model_S (model_P j) (t - s) (q s)) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have h7 := model_S_R hP hPk (sub_nonneg.2 hs.2) (q s)
    rw [intervalIntegral.integral_comp_sub_right (fun r => model_S (model_P j) r (q s)) s,
      sub_self, map_sub, model_S_comm hP hP hPk hPk (model_P j) rfl (sub_nonneg.2 hs.2), h7]
    abel
  rw [intervalIntegral.integral_congr h6, ContinuousLinearMap.intervalIntegral_comp_comm]
  · rfl
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hq.sub hSconv

/-- The weak form with a dense set of tests in the domain of `L` is equivalent to the variation of
constants formula with the same tests. -/
theorem model_weak_iff {ι : Type*} {e : ι → V} {l : ι → H} (he : DenseRange e)
    (hl : ∀ i, formFlow_adj j (l i) = e i) (hb : 0 ≤ b)
    (hu : ContinuousOn u (Icc 0 b)) (hq : ContinuousOn q (Icc 0 b)) :
    (∀ i, ∀ t ∈ Icc 0 b, ⟪j (u t), j (e i)⟫_ℝ - ⟪j (u 0), j (e i)⟫_ℝ
        = ∫ s in (0 : ℝ)..t, (⟪q s, e i⟫_ℝ - ⟪u s, e i⟫_ℝ)) ↔
      ∀ i, ∀ t ∈ Icc 0 b, ⟪u t, e i⟫_ℝ = ⟪model_S (model_P j) t (u 0), e i⟫_ℝ
        + ∫ s in (0 : ℝ)..t, ⟪q s, model_D (model_P j) (t - s) (e i)⟫_ℝ := by
  have hP := model_P_isRes hn
  have hPk := model_P_ker hj
  have sub : ∀ {τ}, τ ∈ Icc 0 b → Icc 0 τ ⊆ Icc 0 b := fun hτ => Icc_subset_Icc_right hτ.2
  have ii : ∀ {f : ℝ → V} {t}, ContinuousOn f (Icc 0 b) → t ∈ Icc 0 b →
      IntervalIntegrable f volume 0 t := fun hf ht =>
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact hf.mono (sub ht))
  have hKD := fun t ht => model_jD_norm hn (t := t) ht
  -- the weak form, as an equation in `V`
  have h1 : (∀ i, ∀ t ∈ Icc 0 b, ⟪j (u t), j (e i)⟫_ℝ - ⟪j (u 0), j (e i)⟫_ℝ
        = ∫ s in (0 : ℝ)..t, (⟪q s, e i⟫_ℝ - ⟪u s, e i⟫_ℝ)) ↔
      ∀ t ∈ Icc 0 b, model_P j (u t) - model_P j (u 0) = ∫ s in (0 : ℝ)..t, (q s - u s) := by
    have h2 : ∀ i, ∀ t ∈ Icc 0 b, ∫ s in (0 : ℝ)..t, (⟪q s, e i⟫_ℝ - ⟪u s, e i⟫_ℝ)
        = ⟪∫ s in (0 : ℝ)..t, (q s - u s), e i⟫_ℝ := by
      intro i t ht
      have := ((innerSL ℝ (e i))).intervalIntegral_comp_comm (ii (hq.sub hu) ht)
      simp only [innerSL_apply_apply] at this
      rw [real_inner_comm]
      refine Eq.trans ?_ this
      refine intervalIntegral.integral_congr fun s _ => ?_
      change _ = ⟪e i, q s - u s⟫_ℝ
      rw [← inner_sub_left, real_inner_comm]
    constructor
    · intro h t ht
      refine he.eq_of_inner_left (𝕜 := ℝ) fun i => ?_
      rw [← h2 i t ht, ← h i t ht, inner_sub_left, model_P_inner, model_P_inner]
    · intro h i t ht
      rw [h2 i t ht, ← h t ht, inner_sub_left, model_P_inner, model_P_inner]
  -- the convolution, tested
  have h3 : ∀ i, ∀ t ∈ Icc 0 b, ∫ s in (0 : ℝ)..t, ⟪q s, model_D (model_P j) (t - s) (e i)⟫_ℝ
      = ⟪∫ s in (0 : ℝ)..t, j (model_D (model_P j) (t - s) (q s)), l i⟫_ℝ := by
    intro i t ht
    have := ((innerSL ℝ (l i))).intervalIntegral_comp_comm
      (model_conv_int hKD model_jD_cont ht.1 (hq.mono (sub ht)))
    simp only [innerSL_apply_apply] at this
    rw [real_inner_comm]
    refine Eq.trans ?_ this
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [← model_D_symm hP, ← hl i, formFlow_adj_right, real_inner_comm]
  have h4 : ∀ i v, ⟪v, e i⟫_ℝ = ⟪j v, l i⟫_ℝ := fun i v => by rw [← hl i, formFlow_adj_right]
  rw [h1, model_mild_iff hn hj hd hu hq]
  constructor
  · intro h i t ht
    rw [h3 i t ht, h4, h t ht, inner_add_left, h4]
  · intro h
    set w : ℝ → H := fun t => ∫ s in (0 : ℝ)..t, j (model_D (model_P j) (t - s) (q s)) with hw
    have hwc : ContinuousOn w (Icc 0 b) := model_conv_cont hKD model_jD_cont hq
    have hSc : ContinuousOn (fun t => model_S (model_P j) t (u 0)) (Icc 0 b) :=
      (model_S_cont hP _).mono Icc_subset_Ici_self
    set y : ℝ → H := fun t => j (u t - model_S (model_P j) t (u 0)) - w t with hy
    have hyc : ContinuousOn y (Icc 0 b) := (j.continuous.comp_continuousOn (hu.sub hSc)).sub hwc
    have hyl : ∀ i, ∀ t ∈ Icc 0 b, ⟪y t, l i⟫_ℝ = 0 := by
      intro i t ht
      have h5 := h i t ht
      rw [h3 i t ht] at h5
      rw [hy, inner_sub_left, ← h4, inner_sub_left, h5]
      ring
    have hyi : ∀ t ∈ Icc 0 b, ∫ s in (0 : ℝ)..t, y s = 0 := by
      intro t ht
      have h6 : ∃ v, ∫ s in (0 : ℝ)..t, y s = j v := by
        refine ⟨(∫ s in (0 : ℝ)..t, (u s - model_S (model_P j) s (u 0)))
          - ∫ s in (0 : ℝ)..t, (q s - model_S (model_P j) (t - s) (q s)), ?_⟩
        have h9 : j (∫ s in (0 : ℝ)..t, (u s - model_S (model_P j) s (u 0)))
            = ∫ s in (0 : ℝ)..t, j (u s - model_S (model_P j) s (u 0)) :=
          (ContinuousLinearMap.intervalIntegral_comp_comm j (ii (hu.sub hSc) ht)).symm
        rw [map_sub, ← model_conv_integral hn hj hd ht.1 (hq.mono (sub ht)), h9,
          ← intervalIntegral.integral_sub]
        · refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le ht.1]
          exact (j.continuous.comp_continuousOn (hu.sub hSc)).mono (sub ht)
        · refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le ht.1]
          exact hwc.mono (sub ht)
      obtain ⟨v, hv⟩ := h6
      have h7 : v = 0 := by
        refine he.eq_zero_of_inner_left (𝕜 := ℝ) fun i => ?_
        rw [h4, ← hv, real_inner_comm]
        have h8 : IntervalIntegrable y volume 0 t := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le ht.1]
          exact hyc.mono (sub ht)
        have := ((innerSL ℝ (l i))).intervalIntegral_comp_comm h8
        simp only [innerSL_apply_apply] at this
        rw [← this]
        refine intervalIntegral.integral_zero_ae (.of_forall fun s hs => ?_)
        rw [uIoc_of_le ht.1] at hs
        rw [real_inner_comm]
        exact hyl i s ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [hv, h7, map_zero]
    intro t ht
    have hyt : y t = 0 := by
      rcases hb.eq_or_lt with h0 | h0
      · have : t = 0 := le_antisymm (ht.2.trans h0.ge) ht.1
        subst this
        simp [hy, hw, model_S_zero hPk]
      · exact model_zero_of_integral h0 hyc hyi t ht
    rw [hy] at hyt
    simp only [map_sub] at hyt
    rw [← sub_eq_zero, ← hyt]
    simp only [hw]
    abel

end Weak

end ClosedNS
