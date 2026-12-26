-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Energy
public import ClosedNS.Sobolev
public import ClosedNS.Levels
public import ClosedNS.Flat.FormFlow
public import ClosedNS.Model.Ext
public import ClosedNS.Model.Source

/-!
# The energy space exists, with its heat flow and the source maps

The completions, the heat flow of the form `d* d + 1`, and the bounds of the responses to the
quadratic source and to a term of order zero.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M]

variable [CompactSpace M] [T2Space M]

theorem exists_energyModel : Nonempty (EnergyModel M) := by
  obtain ⟨H, _, _, _, toH, hH, dH⟩ := model_completion (A := Sol M) (fun u v => l2In u.1 v.1)
    (fun u v => model_l2_symm u.1 v.1) (fun u v w => model_l2_add u.2.1 v.2.1 w.2.1)
    (fun r u v => model_l2_smul r u.1 v.1) (fun u => model_l2_nonneg u.1)
  obtain ⟨V, _, _, _, toV, hV, dV⟩ := model_completion (A := Sol M) (fun u v => h1In u.1 v.1)
    (fun u v => model_h1_symm u.1 v.1) (fun u v w => model_h1_add u.2.1 v.2.1 w.2.1)
    (fun r u v => model_h1_smul r u.2.1 v.1)
    (fun u => (model_l2_nonneg u.1).trans (model_l2_le_h1 u.1))
  have hle : ∀ u, ‖toH u‖ ≤ 1 * ‖toV u‖ := fun u => by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hH, hV]
    exact model_l2_le_h1 u.1
  set j : V →L[ℝ] H := toH.extendOfNorm toV with hj
  have hjV : ∀ u, j (toV u) = toH u := fun u => LinearMap.extendOfNorm_eq dV ⟨1, hle⟩ u
  have hstrong : ∀ u : Sol M, ∃ h : H, ∀ v : V, ⟪toV u, v⟫_ℝ = ⟪h, j v⟫_ℝ := fun u => by
    obtain ⟨g, hg⟩ := model_strong u
    refine ⟨toH g, fun v => dV.induction_on (p := fun v => ⟪toV u, v⟫_ℝ = ⟪toH g, j v⟫_ℝ) v
      (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_⟩
    rw [hjV, hH, hV, hg]
  exact ⟨{
    H := H
    V := V
    toH := toH
    toV := toV
    j := j
    inner_toH := hH
    inner_toV := hV
    dense_toH := dH
    dense_toV := dV
    j_toV := hjV
    j_injective := (injective_iff_map_eq_zero j).2 fun v hv => by
      refine dV.eq_zero_of_inner_left (𝕜 := ℝ) fun u => ?_
      obtain ⟨h, hh⟩ := hstrong u
      rw [real_inner_comm, hh, hv, inner_zero_right]
    strong := hstrong }⟩

section Norms

variable (𝓜 : EnergyModel M)

theorem model_norm_toH (u : Sol M) : √(l2In u.1 u.1) = ‖𝓜.toH u‖ := by
  rw [← 𝓜.inner_toH, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem model_norm_toV (u : Sol M) : √(h1In u.1 u.1) = ‖𝓜.toV u‖ := by
  rw [← 𝓜.inner_toV, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem model_toH_le (u : Sol M) : ‖𝓜.toH u‖ ≤ ‖𝓜.toV u‖ := by
  rw [← model_norm_toH, ← model_norm_toV]
  exact Real.sqrt_le_sqrt (model_l2_le_h1 u.1)

theorem model_j_norm (v : 𝓜.V) : ‖𝓜.j v‖ ≤ ‖v‖ := by
  refine 𝓜.dense_toV.induction_on (p := fun v => ‖𝓜.j v‖ ≤ ‖v‖) v
    (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
  rw [𝓜.j_toV]
  exact model_toH_le 𝓜 u

theorem model_j_dense : DenseRange 𝓜.j := by
  refine 𝓜.dense_toH.mono ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨_, 𝓜.j_toV u⟩

end Norms

/-- The flows of the operator `L` on `V` satisfy all the rules. -/
theorem model_isHeat (𝓜 : EnergyModel M) :
    IsHeat 𝓜 (model_S (model_P 𝓜.j)) (model_D (model_P 𝓜.j)) := by
  have hn := model_j_norm 𝓜
  have hj := 𝓜.j_injective
  have hP := model_P_isRes hn
  have hPk := model_P_ker hj
  exact {
    S_zero := model_S_zero hPk
    S_add := fun s t hs ht => model_S_add hP hs ht
    S_norm := fun t ht => model_S_norm hP ht
    S_cont := model_S_cont hP
    S_symm := fun t _ => model_S_symm hP t
    D_norm := fun t ht => model_D_norm hP ht
    jD_norm := fun t ht => model_jD_norm hn ht
    D_symm := fun t _ => model_D_symm hP t
    D_add := fun s t hs ht => model_D_add hP hPk hs ht
    D_cont := model_D_cont
    weak_iff := fun b u r hb hu hr => by
      choose l hl using 𝓜.strong
      have hl' : ∀ i, Flat.formFlow_adj 𝓜.j (l i) = 𝓜.toV i := fun i => by
        refine ext_inner_right ℝ fun v => ?_
        rw [Flat.formFlow_adj_left, hl]
      set q : ℝ → 𝓜.V := fun s => (InnerProductSpace.toDual ℝ 𝓜.V).symm (r s) with hq
      have hqr : ∀ s x, ⟪q s, x⟫_ℝ = r s x := fun s x => InnerProductSpace.toDual_symm_apply
      have hqc : ContinuousOn q (Icc 0 b) :=
        (InnerProductSpace.toDual ℝ 𝓜.V).symm.continuous.comp_continuousOn hr
      have h := model_weak_iff hn hj (model_j_dense 𝓜) 𝓜.dense_toV hl' hb hu hqc
      simp only [hqr, 𝓜.j_toV] at h
      exact h }

/-- The heat flow on `V`, and the same flow on `H` written with the square root `J` of the inverse
of `d* d + 1`. The map `U` identifies `V` with `H`, so that the inclusion of `V` in `H` is `J`. -/
theorem exists_heat (𝓜 : EnergyModel M) : ∃ (S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V) (J : 𝓜.H →L[ℝ] 𝓜.H)
    (T N D' : ℝ → 𝓜.H →L[ℝ] 𝓜.H) (U : 𝓜.V ≃ₗᵢ[ℝ] 𝓜.H), IsHeat 𝓜 S D ∧ IsRootFlow J T N D' ∧
      (∀ v, 𝓜.j v = J (U v)) ∧ (∀ t, 0 ≤ t → ∀ v, U (S t v) = T t (U v)) ∧
      ∀ t, 0 < t → ∀ v, U (D t v) = D' t (U v) := by
  have hn := model_j_norm 𝓜
  have hd := model_j_dense 𝓜
  obtain ⟨U, h1, h2, h3⟩ := model_polar hn 𝓜.j_injective hd
  exact ⟨_, _, _, _, _, _, U, model_isHeat 𝓜,
    model_rootFlow (model_K_isRes hn) (model_K_ker hd), h1, h2, fun t _ => h3 t⟩

/-- The trilinear form of the source, extended to `V`. -/
theorem model_exists_Q (𝓜 : EnergyModel M) : ∃ (Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V) (C : ℝ),
    IsSource 𝓜 Q ∧ 0 < C ∧
      ∀ v w x, ⟪Q v w, x⟫_ℝ ≤ C * ‖v‖ * ‖w‖ * √(‖𝓜.j x‖ * ‖x‖) := by
  obtain ⟨C, hC, hb⟩ := model_tri_bound (M := M)
  simp only [model_norm_toH 𝓜, model_norm_toV 𝓜] at hb
  have h1 : ∀ u w : Sol M, ∃ q : 𝓜.V, ‖q‖ ≤ C * ‖𝓜.toV u‖ * ‖𝓜.toV w‖ ∧
      ∀ φ : Sol M, ⟪q, 𝓜.toV φ⟫_ℝ = model_tri u.1 w.1 φ.1 := by
    intro u w
    refine model_riesz 𝓜.dense_toV
      { toFun := fun φ : Sol M => model_tri u.1 w.1 φ.1
        map_add' := fun φ ψ => model_tri_add₃ u.2.1 φ.2.1 w.2.1 ψ.2.1
        map_smul' := fun a φ => model_tri_smul₃ a u.1 w.1 φ.1 } (by positivity) fun φ => ?_
    refine (hb u w φ).trans ?_
    gcongr
    rw [Real.sqrt_le_left (norm_nonneg _), sq]
    gcongr
    exact model_toH_le 𝓜 φ
  choose q hqn hq using h1
  have hext : ∀ x y : 𝓜.V, (∀ φ, ⟪x, 𝓜.toV φ⟫_ℝ = ⟪y, 𝓜.toV φ⟫_ℝ) → x = y := fun x y h =>
    𝓜.dense_toV.eq_of_inner_left (𝕜 := ℝ) h
  obtain ⟨Q, hQ⟩ := model_bilin 𝓜.dense_toV (LinearMap.mk₂ ℝ q
    (fun u v w => hext _ _ fun φ => by
      rw [inner_add_left, hq, hq, hq]
      exact model_tri_add₁ u.2.1 v.2.1 w.2.1 φ.2.1)
    (fun a u w => hext _ _ fun φ => by
      rw [real_inner_smul_left, hq, hq]
      exact model_tri_smul₁ a u.1 w.1 φ.1)
    (fun u v w => hext _ _ fun φ => by
      rw [inner_add_left, hq, hq, hq]
      exact model_tri_add₂ u.2.1 v.2.1 w.2.1 φ.2.1)
    (fun a u w => hext _ _ fun φ => by
      rw [real_inner_smul_left, hq, hq]
      exact model_tri_smul₂ a u.1 w.2.1 φ.1)) hC.le hqn
  have hQq : ∀ u w, Q (𝓜.toV u) (𝓜.toV w) = q u w := hQ
  refine ⟨Q, C, fun u w φ => ?_, hC, ?_⟩
  · rw [hQq, hq]
    rfl
  · refine 𝓜.dense_toV.induction_on₃ (p := fun v w x =>
      ⟪Q v w, x⟫_ℝ ≤ C * ‖v‖ * ‖w‖ * √(‖𝓜.j x‖ * ‖x‖)) ?_ fun u w φ => ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · rw [hQq, hq, 𝓜.j_toV]
      exact (le_abs_self _).trans (hb u w φ)

theorem exists_source (𝓜 : EnergyModel M) {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V} (h : IsHeat 𝓜 S D) :
    ∃ (Q : 𝓜.V →L[ℝ] 𝓜.V →L[ℝ] 𝓜.V) (C : ℝ), IsSource 𝓜 Q ∧ 0 < C ∧
      ∀ t, 0 < t → ∀ v w, ‖D t (Q v w)‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖v‖ * ‖w‖ := by
  obtain ⟨Q, C, hQ, hC, hb⟩ := model_exists_Q 𝓜
  refine ⟨Q, C, hQ, hC, fun t ht v w => ?_⟩
  set y := D t (Q v w) with hy
  have h1 : ‖𝓜.j (D t y)‖ * ‖D t y‖ ≤ (t ^ (-(3 / 4) : ℝ) * ‖y‖) ^ 2 := by
    have h2 := (𝓜.j ∘L D t).le_of_opNorm_le (h.jD_norm t ht) y
    have h3 := (D t).le_of_opNorm_le (h.D_norm t ht) y
    have h4 : (t ^ (-(3 / 4) : ℝ)) ^ 2 = t ^ (-(1 / 2) : ℝ) * t⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg_one, ← Real.rpow_add ht]
      norm_num
    rw [mul_pow, h4]
    calc _ ≤ (t ^ (-(1 / 2) : ℝ) * ‖y‖) * (t⁻¹ * ‖y‖) := by gcongr; exact h2
      _ = _ := by ring
  have h5 : ‖y‖ * ‖y‖ ≤ (C * t ^ (-(3 / 4) : ℝ) * ‖v‖ * ‖w‖) * ‖y‖ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    calc ⟪y, y⟫_ℝ = ⟪Q v w, D t y⟫_ℝ := h.D_symm t ht _ _
      _ ≤ C * ‖v‖ * ‖w‖ * √(‖𝓜.j (D t y)‖ * ‖D t y‖) := hb _ _ _
      _ ≤ C * ‖v‖ * ‖w‖ * (t ^ (-(3 / 4) : ℝ) * ‖y‖) := by
          gcongr
          exact Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
      _ = _ := by ring
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h5 h0

theorem exists_zeroOrder (𝓜 : EnergyModel M) {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V} (h : IsHeat 𝓜 S D)
    {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hc : SmoothEndo c) :
    ∃ (Z : 𝓜.V →L[ℝ] 𝓜.V) (Z₀ : 𝓜.V →L[ℝ] 𝓜.H) (C : ℝ), IsZeroOrder 𝓜 c Z ∧ 0 < C ∧
      (∀ v w, ⟪Z v, w⟫_ℝ = ⟪Z₀ v, 𝓜.j w⟫_ℝ) ∧
      ∀ t, 0 < t → ∀ v, ‖D t (Z v)‖ ≤ C * t ^ (-(1 / 2) : ℝ) * ‖v‖ := by
  obtain ⟨C, hC, hb⟩ := model_zero_bound hc
  simp only [model_norm_toH 𝓜] at hb
  have hcs : ∀ u : Sol M, IsSmooth fun x => c x (u.1 x) := fun u => hc _ u.2.1
  have h1 : ∀ u : Sol M, ∃ z : 𝓜.H, ‖z‖ ≤ C * ‖𝓜.toH u‖ ∧
      ∀ φ : Sol M, ⟪z, 𝓜.toH φ⟫_ℝ = ∫ x, ⟪c x (u.1 x), φ.1 x⟫_ℝ ∂(vol M) := by
    intro u
    refine model_riesz 𝓜.dense_toH
      { toFun := fun φ : Sol M => ∫ x, ⟪c x (u.1 x), φ.1 x⟫_ℝ ∂(vol M)
        map_add' := fun φ ψ => ?_
        map_smul' := fun a φ => ?_ } (by positivity) fun φ => hb u φ
    · rw [← integral_add (model_int (model_inner_cont (hcs u) φ.2.1))
        (model_int (model_inner_cont (hcs u) ψ.2.1))]
      exact integral_congr_ae (.of_forall fun x => inner_add_right _ _ _)
    · rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => real_inner_smul_right _ _ _)
  choose z hzn hz using h1
  have hext : ∀ x y : 𝓜.H, (∀ φ, ⟪x, 𝓜.toH φ⟫_ℝ = ⟪y, 𝓜.toH φ⟫_ℝ) → x = y := fun x y h =>
    𝓜.dense_toH.eq_of_inner_left (𝕜 := ℝ) h
  let z' : Sol M →ₗ[ℝ] 𝓜.H :=
    { toFun := z
      map_add' := fun u v => hext _ _ fun φ => by
        rw [inner_add_left, hz, hz, hz, ← integral_add
          (model_int (model_inner_cont (hcs u) φ.2.1)) (model_int (model_inner_cont (hcs v) φ.2.1))]
        refine integral_congr_ae (.of_forall fun x => ?_)
        change ⟪c x (u.1 x + v.1 x), φ.1 x⟫_ℝ = _
        rw [map_add, inner_add_left]
      map_smul' := fun a u => hext _ _ fun φ => by
        rw [RingHom.id_apply, real_inner_smul_left, hz, hz, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        change ⟪c x (a • u.1 x), φ.1 x⟫_ℝ = _
        rw [map_smul, real_inner_smul_left] }
  have hz' : ∀ u, ‖z' u‖ ≤ C * ‖𝓜.toV u‖ := fun u =>
    (hzn u).trans (by gcongr; exact model_toH_le 𝓜 u)
  set Z₀ : 𝓜.V →L[ℝ] 𝓜.H := z'.extendOfNorm 𝓜.toV with hZ₀
  have hZ₀V : ∀ u, Z₀ (𝓜.toV u) = z u := fun u =>
    LinearMap.extendOfNorm_eq 𝓜.dense_toV ⟨C, hz'⟩ u
  have hZ₀n : ∀ v, ‖Z₀ v‖ ≤ C * ‖v‖ :=
    LinearMap.norm_extendOfNorm_apply_le 𝓜.dense_toV C hz'
  have hZ : ∀ v w, ⟪(Flat.formFlow_adj 𝓜.j ∘L Z₀) v, w⟫_ℝ = ⟪Z₀ v, 𝓜.j w⟫_ℝ := fun v w =>
    Flat.formFlow_adj_left 𝓜.j (Z₀ v) w
  refine ⟨Flat.formFlow_adj 𝓜.j ∘L Z₀, Z₀, C, fun u φ => ?_, hC, hZ, fun t ht v => ?_⟩
  · rw [hZ, hZ₀V, 𝓜.j_toV, hz]
  · set y := D t ((Flat.formFlow_adj 𝓜.j ∘L Z₀) v) with hy
    have h5 : ‖y‖ * ‖y‖ ≤ (C * t ^ (-(1 / 2) : ℝ) * ‖v‖) * ‖y‖ := by
      have h2 := (𝓜.j ∘L D t).le_of_opNorm_le (h.jD_norm t ht) y
      rw [← real_inner_self_eq_norm_mul_norm]
      calc ⟪y, y⟫_ℝ = ⟪Z₀ v, 𝓜.j (D t y)⟫_ℝ := by rw [← hZ]; exact h.D_symm t ht _ _
        _ ≤ ‖Z₀ v‖ * ‖𝓜.j (D t y)‖ := real_inner_le_norm _ _
        _ ≤ (C * ‖v‖) * (t ^ (-(1 / 2) : ℝ) * ‖y‖) := by gcongr; exacts [hZ₀n v, h2]
        _ = _ := by ring
    rcases (norm_nonneg y).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right h5 h0

end ClosedNS
