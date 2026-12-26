-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect.Abstract

/-!
# Two abstract estimates for the heat flow on `V`

A path that satisfies the scaled heat equation up to a residual with two bounds, one in the dual
norm of `V` and one in the norm of `H`, is close to the flow of its initial value. The flow of an
element of `V` is the response to a source, so the initial value can be compared with a source.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- Two functions with the same integrals from zero agree where they are continuous. -/
theorem pulse_eq_of_integral {f g : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hg : ContinuousOn g (Ioi 0)) (hfi : ∀ t, 0 < t → IntervalIntegrable f volume 0 t)
    (hgi : ∀ t, 0 < t → IntervalIntegrable g volume 0 t)
    (h : ∀ t, 0 < t → ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s) {t : ℝ} (ht : 0 < t) :
    f t = g t := by
  have h1 := intervalIntegral.integral_hasDerivAt_right (hfi t ht)
    (hf.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hf.continuousAt (Ioi_mem_nhds ht))
  have h2 := intervalIntegral.integral_hasDerivAt_right (hgi t ht)
    (hg.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hg.continuousAt (Ioi_mem_nhds ht))
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds ht] with s hs using h s hs

/-- The integral of the kernel `(t - σ)^(-1/2)`. -/
theorem pulse_kernel_half {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun σ => (t - σ) ^ (-(1 / 2) : ℝ)) volume 0 t ∧
      ∫ σ in (0 : ℝ)..t, (t - σ) ^ (-(1 / 2) : ℝ) = 2 * t ^ (1 / 2 : ℝ) := by
  constructor
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := (-(1 / 2) : ℝ))
      (by norm_num)).comp_sub_left t
    simpa using h.symm
  · rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (-(1 / 2) : ℝ)) t, sub_self,
      sub_zero, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]
    norm_num
    ring

/-- The integral of the kernel `σ^(-3/4)`. -/
theorem pulse_kernel_quarter (t : ℝ) :
    IntervalIntegrable (fun σ : ℝ => σ ^ (-(3 / 4) : ℝ)) volume 0 t ∧
      ∫ σ in (0 : ℝ)..t, σ ^ (-(3 / 4) : ℝ) = 4 * t ^ (1 / 4 : ℝ) := by
  refine ⟨intervalIntegral.intervalIntegrable_rpow' (by norm_num), ?_⟩
  rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]
  norm_num
  ring

/-- The product of the two singular kernels is at most a sum of kernels with one singularity. -/
theorem pulse_majorant {t σ b₁ b₂ X : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hσ : 0 < σ) (hσt : σ < t)
    (h1 : X ≤ b₁ * (t - σ) ^ (-(1 / 2) : ℝ) + b₂ * σ ^ (-(3 / 4) : ℝ) * (t - σ)⁻¹)
    (h2 : X ≤ (b₁ + b₂ * σ ^ (-(5 / 4) : ℝ)) * (t - σ) ^ (-(1 / 2) : ℝ)) :
    X ≤ b₁ * (t - σ) ^ (-(1 / 2) : ℝ) + b₂ * (2 * t⁻¹ * σ ^ (-(3 / 4) : ℝ)
      + 4 * t ^ (-(5 / 4) : ℝ) * (t - σ) ^ (-(1 / 2) : ℝ)) := by
  have ht : 0 < t := hσ.trans hσt
  have hδ : 0 < t - σ := sub_pos.2 hσt
  have p1 : 0 ≤ (t - σ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hδ.le _
  have p2 : 0 ≤ σ ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hσ.le _
  have p3 : 0 ≤ t ^ (-(5 / 4) : ℝ) := Real.rpow_nonneg ht.le _
  rcases le_total σ (t / 2) with h | h
  · have e1 : (t - σ)⁻¹ ≤ 2 * t⁻¹ := by
      have h3 : t / 2 ≤ t - σ := by linarith
      calc (t - σ)⁻¹ ≤ (t / 2)⁻¹ := inv_anti₀ (by positivity) h3
        _ = 2 * t⁻¹ := by rw [inv_div, div_eq_mul_inv]
    have e2 : b₂ * σ ^ (-(3 / 4) : ℝ) * (t - σ)⁻¹ ≤ b₂ * σ ^ (-(3 / 4) : ℝ) * (2 * t⁻¹) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have e3 : 0 ≤ b₂ * (4 * t ^ (-(5 / 4) : ℝ) * (t - σ) ^ (-(1 / 2) : ℝ)) := by positivity
    linarith
  · have e1 : σ ^ (-(5 / 4) : ℝ) ≤ 4 * t ^ (-(5 / 4) : ℝ) := by
      have h3 : (2 : ℝ)⁻¹ ^ (-(5 / 4) : ℝ) ≤ 4 := by
        rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        calc (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 2 ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      calc σ ^ (-(5 / 4) : ℝ) ≤ (t / 2) ^ (-(5 / 4) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)
        _ = (2 : ℝ)⁻¹ ^ (-(5 / 4) : ℝ) * t ^ (-(5 / 4) : ℝ) := by
            rw [div_eq_inv_mul, Real.mul_rpow (by norm_num) ht.le]
        _ ≤ _ := by gcongr
    have e2 : b₂ * σ ^ (-(5 / 4) : ℝ) * (t - σ) ^ (-(1 / 2) : ℝ)
        ≤ b₂ * (4 * t ^ (-(5 / 4) : ℝ)) * (t - σ) ^ (-(1 / 2) : ℝ) := by gcongr
    have e3 : 0 ≤ b₂ * (2 * t⁻¹ * σ ^ (-(3 / 4) : ℝ)) := by positivity
    linarith

/-- The integral of the majorant. -/
theorem pulse_majorant_integral {t b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (ht : 0 < t) (ht1 : t ≤ 1) :
    IntervalIntegrable (fun σ => b₁ * (t - σ) ^ (-(1 / 2) : ℝ) + b₂ * (2 * t⁻¹ *
        σ ^ (-(3 / 4) : ℝ) + 4 * t ^ (-(5 / 4) : ℝ) * (t - σ) ^ (-(1 / 2) : ℝ))) volume 0 t ∧
      ∫ σ in (0 : ℝ)..t, (b₁ * (t - σ) ^ (-(1 / 2) : ℝ) + b₂ * (2 * t⁻¹ * σ ^ (-(3 / 4) : ℝ)
        + 4 * t ^ (-(5 / 4) : ℝ) * (t - σ) ^ (-(1 / 2) : ℝ)))
        ≤ 2 * b₁ + 16 * b₂ * t ^ (-(3 / 4) : ℝ) := by
  obtain ⟨i1, e1⟩ := pulse_kernel_half ht
  obtain ⟨i2, e2⟩ := pulse_kernel_quarter t
  have j1 := i1.const_mul b₁
  have j2 := i2.const_mul (2 * t⁻¹)
  have j3 := i1.const_mul (4 * t ^ (-(5 / 4) : ℝ))
  refine ⟨j1.add ((j2.add j3).const_mul b₂), ?_⟩
  rw [intervalIntegral.integral_add j1 ((j2.add j3).const_mul b₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add j2 j3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, e1, e2]
  have q1 : t⁻¹ * t ^ (1 / 4 : ℝ) = t ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; norm_num
  have q2 : t ^ (-(5 / 4) : ℝ) * t ^ (1 / 2 : ℝ) = t ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have q3 : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
  calc _ = 2 * b₁ * t ^ (1 / 2 : ℝ) + b₂ * (8 * (t⁻¹ * t ^ (1 / 4 : ℝ))
        + 8 * (t ^ (-(5 / 4) : ℝ) * t ^ (1 / 2 : ℝ))) := by ring
    _ = 2 * b₁ * t ^ (1 / 2 : ℝ) + 16 * b₂ * t ^ (-(3 / 4) : ℝ) := by rw [q1, q2]; ring
    _ ≤ 2 * b₁ * 1 + 16 * b₂ * t ^ (-(3 / 4) : ℝ) := by gcongr
    _ = _ := by ring

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M]

variable (𝓜 : EnergyModel M) {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V}

/-- An element of `V` that is small against all smooth fields is small. -/
theorem pulse_norm_of_test {X : 𝓜.V} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ψ : Sol M, |⟪X, 𝓜.toV ψ⟫_ℝ| ≤ B * ‖𝓜.toV ψ‖) : ‖X‖ ≤ B := by
  have hall : ∀ v : 𝓜.V, |⟪X, v⟫_ℝ| ≤ B * ‖v‖ := fun v =>
    𝓜.dense_toV.induction_on v (isClosed_le (continuous_const.inner continuous_id).abs
      (continuous_const.mul continuous_norm)) h
  have hfin := hall X
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity), pow_two] at hfin
  rcases (norm_nonneg X).eq_or_lt with h0 | h0
  · rw [← h0]; exact hB
  · exact le_of_mul_le_mul_right hfin h0

/-- The flow of an element `c` of `V` is the response to the source `c`. -/
theorem pulse_S_eq (hS : IsHeat 𝓜 S D) {t : ℝ} (ht : 0 < t) (c v : 𝓜.V) :
    ⟪S t c, v⟫_ℝ = ⟪𝓜.j c, 𝓜.j (D t v)⟫_ℝ := by
  suffices h : ∀ φ ψ : Sol M, ∀ t, 0 < t →
      ⟪S t (𝓜.toV φ), 𝓜.toV ψ⟫_ℝ = ⟪𝓜.toH ψ, 𝓜.j (D t (𝓜.toV φ))⟫_ℝ by
    refine 𝓜.dense_toV.induction_on₂ (p := fun c v => ⟪S t c, v⟫_ℝ = ⟪𝓜.j c, 𝓜.j (D t v)⟫_ℝ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun φ ψ => ?_) c v
    rw [𝓜.j_toV, ← h ψ φ t ht, hS.S_symm t ht.le, real_inner_comm]
  intro φ ψ
  -- the flow of `φ` solves the equation without source
  have h1 : ∀ t, 0 ≤ t → ⟪𝓜.j (S t (𝓜.toV φ)), 𝓜.toH ψ⟫_ℝ - ⟪𝓜.toH φ, 𝓜.toH ψ⟫_ℝ
      = - ∫ s in (0 : ℝ)..t, ⟪S s (𝓜.toV φ), 𝓜.toV ψ⟫_ℝ := fun t ht => by
    have h := (hS.weak_iff t (fun s => S s (𝓜.toV φ)) (fun _ => 0) ht
      ((hS.S_cont _).mono fun s hs => hs.1) continuousOn_const).2 (fun χ s _ => by
        simp [hS.S_zero]) ψ t ⟨ht, le_rfl⟩
    simpa [hS.S_zero, 𝓜.j_toV] using h
  -- a constant path solves the equation with a constant source
  set w := Flat.formFlow_adj 𝓜.j (𝓜.toH ψ) with hw
  have hwv : ∀ v, ⟪w, v⟫_ℝ = ⟪𝓜.toH ψ, 𝓜.j v⟫_ℝ := fun v => Flat.formFlow_adj_left 𝓜.j _ v
  have h2 : ∀ t, 0 ≤ t → ⟪w, 𝓜.toV φ⟫_ℝ = ⟪S t w, 𝓜.toV φ⟫_ℝ
      + ∫ s in (0 : ℝ)..t, ⟪w, D (t - s) (𝓜.toV φ)⟫_ℝ := fun t ht =>
    (hS.weak_iff t (fun _ => w) (fun _ => innerSL ℝ w) ht continuousOn_const
      continuousOn_const).1 (fun χ s _ => by simp) φ t ⟨ht, le_rfl⟩
  obtain ⟨C, hC, hD⟩ := defect_smooth_response 𝓜 hS φ
  have hgc : ContinuousOn (fun s => ⟪w, D s (𝓜.toV φ)⟫_ℝ) (Ioi 0) :=
    continuousOn_const.inner (𝕜 := ℝ) (hS.D_cont _)
  intro t ht
  rw [← hwv]
  refine pulse_eq_of_integral (f := fun s => ⟪S s (𝓜.toV φ), 𝓜.toV ψ⟫_ℝ)
    (g := fun s => ⟪w, D s (𝓜.toV φ)⟫_ℝ) ?_ hgc (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => ?_) ht
  · exact ContinuousOn.inner (𝕜 := ℝ) ((hS.S_cont _).mono Ioi_subset_Ici_self) continuousOn_const
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.le]
    exact ContinuousOn.inner (𝕜 := ℝ) ((hS.S_cont _).mono fun s hs => hs.1) continuousOn_const
  · have hi : IntervalIntegrable (fun s : ℝ => ‖w‖ * (C * s ^ (-(1 / 2) : ℝ))) volume 0 t :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul C).const_mul ‖w‖
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le] at hi ⊢
    refine hi.mono' ((hgc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_))
    exact (norm_inner_le_norm _ _).trans (by gcongr; exact hD s hs.1)
  · have e1 := h1 t ht.le
    have e2 := h2 t ht.le
    rw [intervalIntegral.integral_comp_sub_left (fun s => ⟪w, D s (𝓜.toV φ)⟫_ℝ) t, sub_self,
      sub_zero, hS.S_symm t ht.le, hwv, hwv, 𝓜.j_toV] at e2
    have e3 := real_inner_comm (𝓜.toH ψ) (𝓜.j (S t (𝓜.toV φ)))
    have e4 := real_inner_comm (𝓜.toH φ) (𝓜.toH ψ)
    linarith

/-- The scaled kernel of the response in the norm of `H`. -/
theorem pulse_jD_le (hS : IsHeat 𝓜 S D) {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) (x : 𝓜.V) :
    ‖𝓜.j (D (ℓ ^ 2 * δ) x)‖ ≤ ℓ⁻¹ * δ ^ (-(1 / 2) : ℝ) * ‖x‖ := by
  rw [← defect_kernel_scale hℓ hδ.le]
  exact ((𝓜.j ∘L D (ℓ ^ 2 * δ)).le_opNorm _).trans
    (by gcongr; exact hS.jD_norm _ (by positivity))

theorem pulse_D_le (hS : IsHeat 𝓜 S D) {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) (x : 𝓜.V) :
    ‖D (ℓ ^ 2 * δ) x‖ ≤ (ℓ ^ 2)⁻¹ * δ⁻¹ * ‖x‖ := by
  rw [← mul_inv]
  exact ((D (ℓ ^ 2 * δ)).le_opNorm _).trans (by gcongr; exact hS.D_norm _ (by positivity))

/-- The flow of an initial value `u₀` is close to the response to the source `q` if the two
functionals are close, with a bound that is balanced at each time `t`. -/
theorem pulse_initial (hS : IsHeat 𝓜 S D) {ℓ b₃ b₄ t : ℝ} (hℓ : 0 < ℓ) (hb₃ : 0 ≤ b₃)
    (hb₄ : 0 ≤ b₄) (ht : 0 < t) (u₀ q : 𝓜.V)
    (h : ∀ φ : Sol M, |⟪𝓜.j u₀, 𝓜.toH φ⟫_ℝ - ℓ ^ 2 * ⟪q, 𝓜.toV φ⟫_ℝ|
      ≤ ℓ * (b₃ + b₄ * t ^ (-(1 / 4) : ℝ)) * ‖𝓜.toH φ‖
        + ℓ ^ 2 * (b₄ * t ^ (1 / 4 : ℝ)) * ‖𝓜.toV φ‖) :
    ‖S (ℓ ^ 2 * t) u₀ - ℓ ^ 2 • D (ℓ ^ 2 * t) q‖
      ≤ b₃ * t ^ (-(1 / 2) : ℝ) + 2 * b₄ * t ^ (-(3 / 4) : ℝ) := by
  have hℓt : 0 < ℓ ^ 2 * t := by positivity
  have hv : ∀ v : 𝓜.V, |⟪𝓜.j u₀, 𝓜.j v⟫_ℝ - ℓ ^ 2 * ⟪q, v⟫_ℝ|
      ≤ ℓ * (b₃ + b₄ * t ^ (-(1 / 4) : ℝ)) * ‖𝓜.j v‖ + ℓ ^ 2 * (b₄ * t ^ (1 / 4 : ℝ)) * ‖v‖ := by
    intro v
    refine 𝓜.dense_toV.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) fun φ => ?_
    rw [𝓜.j_toV]
    exact h φ
  refine pulse_norm_of_test 𝓜 (by positivity) fun ψ => ?_
  rw [inner_sub_left, real_inner_smul_left, pulse_S_eq 𝓜 hS hℓt, hS.D_symm _ hℓt]
  refine (hv _).trans ?_
  have h1 := pulse_jD_le 𝓜 hS hℓ ht (𝓜.toV ψ)
  have h2 := pulse_D_le 𝓜 hS hℓ ht (𝓜.toV ψ)
  have q1 : t ^ (-(1 / 4) : ℝ) * t ^ (-(1 / 2) : ℝ) = t ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have q2 : t ^ (1 / 4 : ℝ) * t⁻¹ = t ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; norm_num
  calc _ ≤ ℓ * (b₃ + b₄ * t ^ (-(1 / 4) : ℝ)) * (ℓ⁻¹ * t ^ (-(1 / 2) : ℝ) * ‖𝓜.toV ψ‖)
        + ℓ ^ 2 * (b₄ * t ^ (1 / 4 : ℝ)) * ((ℓ ^ 2)⁻¹ * t⁻¹ * ‖𝓜.toV ψ‖) := by gcongr
    _ = (b₃ * t ^ (-(1 / 2) : ℝ) + b₄ * (t ^ (-(1 / 4) : ℝ) * t ^ (-(1 / 2) : ℝ))
        + b₄ * (t ^ (1 / 4 : ℝ) * t⁻¹)) * ‖𝓜.toV ψ‖ := by field_simp
    _ = _ := by rw [q1, q2]; ring

/-- A path that solves the scaled heat equation up to a residual is close to the flow of its
initial value. The residual has a bound with the singularity `σ^(-3/4)` against the norm of `V`, and
a bound with the singularity `σ^(-5/4)` against the norm of `H`. -/
theorem pulse_duhamel (hS : IsHeat 𝓜 S D) {ℓ b₁ b₂ : ℝ} (hℓ : 0 < ℓ) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) {α β : ℝ → 𝓜.V} (hα : ContinuousOn α (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1))
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ φ : Sol M, ⟪𝓜.j (α s), 𝓜.toH φ⟫_ℝ - ⟪𝓜.j (α 0), 𝓜.toH φ⟫_ℝ
      = ∫ σ in (0 : ℝ)..s, ⟪𝓜.j (β σ), 𝓜.toH φ⟫_ℝ)
    (h₁ : ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ φ : Sol M, |(ℓ ^ 2)⁻¹ * ⟪𝓜.j (β σ), 𝓜.toH φ⟫_ℝ
      + ⟪α σ, 𝓜.toV φ⟫_ℝ| ≤ ℓ⁻¹ * b₁ * ‖𝓜.toH φ‖ + b₂ * σ ^ (-(3 / 4) : ℝ) * ‖𝓜.toV φ‖)
    (h₂ : ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ φ : Sol M, |(ℓ ^ 2)⁻¹ * ⟪𝓜.j (β σ), 𝓜.toH φ⟫_ℝ
      + ⟪α σ, 𝓜.toV φ⟫_ℝ| ≤ ℓ⁻¹ * (b₁ + b₂ * σ ^ (-(5 / 4) : ℝ)) * ‖𝓜.toH φ‖) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ‖α t - S (ℓ ^ 2 * t) (α 0)‖
      ≤ 2 * b₁ + 16 * b₂ * t ^ (-(3 / 4) : ℝ) := by
  intro t ht
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  have hc : (ℓ ^ 2)⁻¹ * ℓ ^ 2 = 1 := inv_mul_cancel₀ hℓ2.ne'
  have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
  -- the functional on the right side of the equation in the time `ℓ² s`
  set R : ℝ → 𝓜.V →L[ℝ] ℝ := fun σ => (ℓ ^ 2)⁻¹ • (innerSL ℝ (𝓜.j (β σ))) ∘L 𝓜.j
    + innerSL ℝ (α σ) with hR
  have hRa : ∀ σ v, R σ v = (ℓ ^ 2)⁻¹ * ⟪𝓜.j (β σ), 𝓜.j v⟫_ℝ + ⟪α σ, v⟫_ℝ := fun σ v => by
    simp [hR]
  have hRc : ContinuousOn R (Icc 0 1) := by
    have c1 : ContinuousOn (fun σ => (innerSL ℝ (𝓜.j (β σ))) ∘L 𝓜.j) (Icc 0 1) :=
      (((innerSL ℝ).continuous.comp 𝓜.j.continuous).comp_continuousOn hβ).clm_comp
        continuousOn_const
    exact ((continuous_const_smul (ℓ ^ 2)⁻¹).comp_continuousOn c1).add
      ((innerSL ℝ).continuous.comp_continuousOn hα)
  have hmaps : MapsTo (fun r => (ℓ ^ 2)⁻¹ * r) (Icc 0 (ℓ ^ 2 * t)) (Icc 0 t) := fun r hr =>
    ⟨mul_nonneg (inv_nonneg.2 hℓ2.le) hr.1, by
      rw [inv_mul_le_iff₀ hℓ2]; exact hr.2⟩
  have hcm : ContinuousOn (fun r : ℝ => (ℓ ^ 2)⁻¹ * r) (Icc 0 (ℓ ^ 2 * t)) := by fun_prop
  have hweak := (hS.weak_iff (ℓ ^ 2 * t) (fun r => α ((ℓ ^ 2)⁻¹ * r))
    (fun r => R ((ℓ ^ 2)⁻¹ * r)) (mul_nonneg hℓ2.le ht.1.le)
    ((hα.mono hsub).comp hcm hmaps) ((hRc.mono hsub).comp hcm hmaps)).1 (fun φ r hr => by
      have h1 := hder _ (hsub (hmaps hr)) φ
      simp only [mul_zero, hRa, add_sub_cancel_right, 𝓜.j_toV]
      rw [h1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun σ => ⟪𝓜.j (β σ), 𝓜.toH φ⟫_ℝ)
          (inv_ne_zero hℓ2.ne'), mul_zero, smul_eq_mul, inv_inv, ← mul_assoc, hc, one_mul])
  -- the two bounds for all elements of `V`
  have hv₁ : ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ v : 𝓜.V, |R σ v|
      ≤ ℓ⁻¹ * b₁ * ‖𝓜.j v‖ + b₂ * σ ^ (-(3 / 4) : ℝ) * ‖v‖ := fun σ hσ v => by
    refine 𝓜.dense_toV.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) fun φ => ?_
    rw [hRa, 𝓜.j_toV]
    exact h₁ σ hσ φ
  have hv₂ : ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ v : 𝓜.V, |R σ v|
      ≤ ℓ⁻¹ * (b₁ + b₂ * σ ^ (-(5 / 4) : ℝ)) * ‖𝓜.j v‖ := fun σ hσ v => by
    refine 𝓜.dense_toV.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) fun φ => ?_
    rw [hRa, 𝓜.j_toV]
    exact h₂ σ hσ φ
  have hq : 0 ≤ t ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg ht.1.le _
  refine pulse_norm_of_test 𝓜 (by positivity) fun ψ => ?_
  have h1 := hweak ψ (ℓ ^ 2 * t) ⟨mul_nonneg hℓ2.le ht.1.le, le_rfl⟩
  simp only [mul_zero, ← mul_assoc, hc, one_mul] at h1
  have h2 : ∫ τ in (0 : ℝ)..ℓ ^ 2 * t, R ((ℓ ^ 2)⁻¹ * τ) (D (ℓ ^ 2 * t - τ) (𝓜.toV ψ))
      = ∫ σ in (0 : ℝ)..t, ℓ ^ 2 * R σ (D (ℓ ^ 2 * (t - σ)) (𝓜.toV ψ)) := by
    have h3 := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) (fun τ =>
      R ((ℓ ^ 2)⁻¹ * τ) (D (ℓ ^ 2 * t - τ) (𝓜.toV ψ))) hℓ2.ne'
    rw [mul_zero, smul_eq_mul] at h3
    rw [intervalIntegral.integral_const_mul]
    have h4 : ∀ σ, R ((ℓ ^ 2)⁻¹ * (ℓ ^ 2 * σ)) (D (ℓ ^ 2 * t - ℓ ^ 2 * σ) (𝓜.toV ψ))
        = R σ (D (ℓ ^ 2 * (t - σ)) (𝓜.toV ψ)) := fun σ => by
      rw [← mul_assoc, hc, one_mul, mul_sub]
    simp only [h4] at h3
    rw [h3, ← mul_assoc, mul_inv_cancel₀ hℓ2.ne', one_mul]
  have h4 : ⟪α t - S (ℓ ^ 2 * t) (α 0), 𝓜.toV ψ⟫_ℝ
      = ∫ σ in (0 : ℝ)..t, ℓ ^ 2 * R σ (D (ℓ ^ 2 * (t - σ)) (𝓜.toV ψ)) := by
    rw [inner_sub_left, h1, h2, add_sub_cancel_left]
  obtain ⟨hi, hI⟩ := pulse_majorant_integral (b₂ := b₂) hb₁ ht.1 ht.2
  rw [h4, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.1.le ?_ (hi.mul_const ‖𝓜.toV ψ‖)).trans
    ?_
  · have hne : ∀ᵐ σ : ℝ, σ ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with σ hσt hσ
    have hσ' : σ < t := lt_of_le_of_ne hσ.2 hσt
    have hδ : 0 < t - σ := sub_pos.2 hσ'
    have hσ1 : σ ∈ Ioc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans ht.2⟩
    set v := D (ℓ ^ 2 * (t - σ)) (𝓜.toV ψ) with hv
    have k1 : ‖𝓜.j v‖ ≤ _ := pulse_jD_le 𝓜 hS hℓ hδ (𝓜.toV ψ)
    have k2 : ‖v‖ ≤ _ := pulse_D_le 𝓜 hS hℓ hδ (𝓜.toV ψ)
    have p1 : 0 ≤ σ ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hσ.1.le _
    have p2 : 0 ≤ σ ^ (-(5 / 4) : ℝ) := Real.rpow_nonneg hσ.1.le _
    rw [norm_mul, Real.norm_of_nonneg hℓ2.le, Real.norm_eq_abs]
    rcases (norm_nonneg (𝓜.toV ψ)).eq_or_lt with h0 | h0
    · have hv0 : v = 0 := by rw [hv, norm_eq_zero.1 h0.symm, map_zero]
      rw [hv0, map_zero, ← h0]
      simp
    · rw [← div_le_iff₀ h0]
      refine pulse_majorant hb₁ hb₂ hσ.1 hσ' ?_ ?_
      · rw [div_le_iff₀ h0]
        calc _ ≤ ℓ ^ 2 * (ℓ⁻¹ * b₁ * (ℓ⁻¹ * (t - σ) ^ (-(1 / 2) : ℝ) * ‖𝓜.toV ψ‖)
              + b₂ * σ ^ (-(3 / 4) : ℝ) * ((ℓ ^ 2)⁻¹ * (t - σ)⁻¹ * ‖𝓜.toV ψ‖)) := by
              gcongr
              exact (hv₁ σ hσ1 v).trans (by gcongr)
          _ = _ := by field_simp
      · rw [div_le_iff₀ h0]
        calc _ ≤ ℓ ^ 2 * (ℓ⁻¹ * (b₁ + b₂ * σ ^ (-(5 / 4) : ℝ))
              * (ℓ⁻¹ * (t - σ) ^ (-(1 / 2) : ℝ) * ‖𝓜.toV ψ‖)) := by
              gcongr
              exact (hv₂ σ hσ1 v).trans (by gcongr)
          _ = _ := by field_simp
  · rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right hI (norm_nonneg _)

end ClosedNS
