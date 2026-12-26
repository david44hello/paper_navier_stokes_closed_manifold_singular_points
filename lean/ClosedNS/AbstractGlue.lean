-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.Evolution
public import ClosedNS.Flat.Fixed
public import ClosedNS.Flat.Glue.Path
public import ClosedNS.AbstractGlue.Paths
public import ClosedNS.AbstractGlue.Fixed

/-!
# The approximate inverse for several centers in Banach spaces

What the proof uses of Lemma 5.1 and Proposition 5.2, without geometry, for Banach spaces that satisfy
the conditions of `GlueData`. In the application `X` is the energy space of flat space, `Y` the energy
space of the manifold, `Z` the space of sources and `Γ` the space of corrections of the initial velocity.
One contraction with an approximate right inverse solves the nonlinear equation. The exact right
inverse of the linear equation on the manifold is not part of the result.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- The data of the gluing argument at `N` centers, with bounds `C` and errors `err`. -/
structure GlueData (κ C err : ℝ) (N : ℕ) (X Z Y Γ : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Γ] [NormedSpace ℝ Γ] where
  /-- the sources that are supported in the ball -/
  Zr : Submodule ℝ Z
  /-- the flat heat flow on data and on sources -/
  SX : ℝ → X →L[ℝ] X
  KX : ℝ → Z →L[ℝ] X
  /-- the flat source linearized about the profile, and about its cutoff -/
  ΘU : ℝ → X →L[ℝ] Z
  ΘX : ℝ → X →L[ℝ] Z
  /-- the corrections as flat data -/
  datX : Γ →L[ℝ] X
  /-- the right inverse of the cited theorem -/
  inv : (Ico (0 : ℝ) 1 →ᵇ X) →ₗ[ℝ] Γ × (Ico (0 : ℝ) 1 →ᵇ X)
  /-- the flow on the manifold, on data and on sources at each center -/
  SY : ℝ → Y →L[ℝ] Y
  KY : Fin N → ℝ → Z →L[ℝ] Y
  /-- the linearized source on the manifold at each center, and the corrections as data -/
  ΘY : Fin N → ℝ → Y →L[ℝ] Z
  datY : Fin N → Γ →L[ℝ] Y
  /-- the localized responses to sources and to data -/
  VZ : Fin N → ℝ → Z →L[ℝ] Y
  VE : Fin N → ℝ → Γ →L[ℝ] Y
  /-- the response to the quadratic term and to the term of order zero -/
  B : ℝ → Y →L[ℝ] Y →L[ℝ] Y
  L : ℝ → Y →L[ℝ] Y
  Zr_closed : IsClosed (Zr : Set Z)
  ΘX_mem : ∀ s x, ΘX s x ∈ Zr
  ΘY_mem : ∀ j s y, ΘY j s y ∈ Zr
  inv_norm : ∀ g, ‖inv g‖ ≤ C * ‖g‖
  inv_eq : ∀ g, ∀ t ∈ Ico (0 : ℝ) 1, Flat.ev κ (inv g).2 t = Flat.ev κ g t
    + SX t (datX (inv g).1) + ∫ s in (0 : ℝ)..t, KX (t - s) (ΘU s (Flat.ev κ (inv g).2 s))
  SX_cont : ∀ x, ContinuousOn (fun t => SX t x) (Icc 0 1)
  SX_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖SX t‖ ≤ C
  datX_norm : ‖datX‖ ≤ C
  KX_cont : ∀ z, ContinuousOn (fun t => KX t z) (Ioc 0 1)
  KX_norm : ∀ t ∈ Ioc (0 : ℝ) 1, ‖KX t‖ ≤ C * t ^ (-(3 / 4) : ℝ)
  ΘU_cont : ∀ x, ContinuousOn (fun s => ΘU s x) (Ico 0 1)
  ΘU_norm : ∀ s ∈ Ico (0 : ℝ) 1, ‖ΘU s‖ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ)
  ΘX_cont : ∀ x, ContinuousOn (fun s => ΘX s x) (Ico 0 1)
  ΘX_norm : ∀ s ∈ Ico (0 : ℝ) 1, ‖ΘX s‖ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ)
  Θ_close : ∀ s ∈ Ico (0 : ℝ) 1, ‖ΘX s - ΘU s‖ ≤ err
  SY_cont : ∀ y, ContinuousOn (fun t => SY t y) (Icc 0 1)
  SY_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖SY t‖ ≤ C
  datY_norm : ∀ j, ‖datY j‖ ≤ C
  KY_cont : ∀ j z, ContinuousOn (fun t => KY j t z) (Ioc 0 1)
  KY_norm : ∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, ‖KY j t‖ ≤ C * t ^ (-(3 / 4) : ℝ)
  ΘY_cont : ∀ j y, ContinuousOn (fun s => ΘY j s y) (Ico 0 1)
  ΘY_norm : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, ‖ΘY j s‖ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ)
  VZ_cont : ∀ j z, ContinuousOn (fun t => VZ j t z) (Ioc 0 1)
  VZ_near : ∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Zr,
    ‖VZ j t z - KY j t z‖ ≤ err * t ^ (-(3 / 4) : ℝ) * ‖z‖
  VZ_agree : ∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, ∀ z ∈ Zr,
    ‖ΘY j s (VZ j t z) - ΘX s (KX t z)‖
      ≤ err * (1 - s) ^ (-(1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ) * ‖z‖
  VZ_other : ∀ i j, i ≠ j → ∀ t ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, ∀ z ∈ Zr,
    ΘY i s (VZ j t z) = 0
  VE_cont : ∀ j γ, ContinuousOn (fun t => VE j t γ) (Icc 0 1)
  VE_near : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ γ, ‖VE j t γ - SY t (datY j γ)‖ ≤ err * ‖γ‖
  VE_agree : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, ∀ γ,
    ‖ΘY j s (VE j t γ) - ΘX s (SX t (datX γ))‖ ≤ err * (1 - s) ^ (-(1 / 4) : ℝ) * ‖γ‖
  VE_other : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, ∀ γ,
    ΘY i s (VE j t γ) = 0
  B_cont : ∀ y y', ContinuousOn (fun t => B t y y') (Ioc 0 1)
  B_norm : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y y', ‖B t y y'‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖
  L_cont : ∀ y, ContinuousOn (fun t => L t y) (Ioc 0 1)
  L_norm : ∀ t ∈ Ioc (0 : ℝ) 1, ‖L t‖ ≤ err * t ^ (-(1 / 2) : ℝ)

section Linear

variable {κ C err A : ℝ} {N : ℕ} {X Z Y Γ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Γ] [NormedSpace ℝ Γ]

/-- The bound of the errors may be increased. -/
def abstractGlue_relax (d : GlueData κ C err N X Z Y Γ) {e : ℝ} (h : err ≤ e) :
    GlueData κ C e N X Z Y Γ :=
  { d with
    Θ_close := fun s hs => (d.Θ_close s hs).trans h
    VZ_near := fun j t ht z hz => (d.VZ_near j t ht z hz).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht.1.le _))
        (norm_nonneg _)
    VZ_agree := fun j t ht s hs z hz => (d.VZ_agree j t ht s hs z hz).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        (Flat.glue_rpow_pos hs _).le) (Real.rpow_nonneg ht.1.le _)) (norm_nonneg _)
    VE_near := fun j t ht γ => (d.VE_near j t ht γ).trans <|
      mul_le_mul_of_nonneg_right h (norm_nonneg _)
    VE_agree := fun j t ht s hs γ => (d.VE_agree j t ht s hs γ).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Flat.glue_rpow_pos hs _).le)
        (norm_nonneg _)
    L_norm := fun t ht => (d.L_norm t ht).trans <|
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht.1.le _) }

theorem abstractGlue_KX (d : GlueData κ C err N X Z Y Γ) : abstractGlue_IsKernel C d.KX :=
  ⟨d.KX_norm, d.KX_cont⟩

theorem abstractGlue_KY (d : GlueData κ C err N X Z Y Γ) (j : Fin N) :
    abstractGlue_IsKernel C (d.KY j) := ⟨d.KY_norm j, d.KY_cont j⟩

theorem abstractGlue_L (d : GlueData κ C err N X Z Y Γ) (herr : 0 ≤ err) :
    abstractGlue_IsKernel err d.L := by
  refine ⟨fun t ht => (d.L_norm t ht).trans (mul_le_mul_of_nonneg_left ?_ herr), d.L_cont⟩
  exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num)

/-- The localized response to a source in the ball is integrable. -/
theorem abstractGlue_VZ_integrable (d : GlueData κ C err N X Z Y Γ) (hC : 0 ≤ C)
    (herr : 0 ≤ err) (j : Fin N) {F : ℝ → Z} (hF : ContinuousOn F (Ico 0 1))
    (hFr : ∀ s, F s ∈ d.Zr) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    IntervalIntegrable (fun s => d.VZ j (t - s) (F s)) volume 0 t := by
  have hK : abstractGlue_IsKernel (C + err) (fun t => d.VZ j t ∘L d.Zr.subtypeL) := by
    refine ⟨fun r hr => ?_, fun z => d.VZ_cont j z⟩
    have hr0 : 0 ≤ r ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hr.1.le _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    have h1 := (d.KY j r).le_of_opNorm_le (d.KY_norm j r hr) z
    have h2 := d.VZ_near j r hr z z.2
    have h3 := norm_add_le (d.VZ j r z - d.KY j r z) (d.KY j r z)
    rw [sub_add_cancel] at h3
    calc ‖d.VZ j r z‖ ≤ err * r ^ (-(3 / 4) : ℝ) * ‖(z : Z)‖
          + C * r ^ (-(3 / 4) : ℝ) * ‖(z : Z)‖ := h3.trans (add_le_add h2 h1)
      _ = (C + err) * r ^ (-(3 / 4) : ℝ) * ‖z‖ := by rw [Submodule.norm_coe]; ring
  exact abstractGlue_conv_integrable hK (F := fun s => (⟨F s, hFr s⟩ : d.Zr))
    (Topology.IsInducing.subtypeVal.continuousOn_iff.2 hF) ht

/-- The response on the manifold is close to the localized response. -/
theorem abstractGlue_near [CompleteSpace Y] (d : GlueData κ C err N X Z Y Γ)
    (hA : abstractGlue_IsConst κ A) (hC : 0 ≤ C) (herr : 0 ≤ err) (j : Fin N) {F : ℝ → Z}
    {Q : ℝ} (hQ : 0 ≤ Q) (hF : abstractGlue_IsSource κ Q F) (hFr : ∀ s, F s ∈ d.Zr) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    ‖abstractGlue_conv (d.KY j) F t - abstractGlue_conv (d.VZ j) F t‖
      ≤ A * (err * Q) * (1 - t) ^ (κ - 1 / 4) := by
  unfold abstractGlue_conv
  rw [← intervalIntegral.integral_sub (abstractGlue_conv_integrable (abstractGlue_KY d j)
    hF.cont ht) (abstractGlue_VZ_integrable d hC herr j hF.cont hFr ht)]
  refine abstractGlue_integral_le hA (mul_nonneg herr hQ) ht fun s hs => ?_
  have hts : t - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have hr0 : 0 ≤ (t - s) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hts.1.le _
  rw [norm_sub_rev]
  calc _ ≤ err * (t - s) ^ (-(3 / 4) : ℝ) * ‖F s‖ := d.VZ_near j _ hts _ (hFr s)
    _ ≤ err * (t - s) ^ (-(3 / 4) : ℝ) * (Q * (1 - s) ^ (-(1 / 2) + κ)) :=
        mul_le_mul_of_nonneg_left (hF.norm s ⟨hs.1, hs.2.trans ht.2⟩) (mul_nonneg herr hr0)
    _ = _ := by ring

/-- The source at one center does not see the localized response of another center. -/
theorem abstractGlue_other [CompleteSpace Y] [CompleteSpace Z] (d : GlueData κ C err N X Z Y Γ)
    (hA : abstractGlue_IsConst κ A) (hC : 0 ≤ C) (herr : 0 ≤ err) {i j : Fin N} (hij : i ≠ j)
    {F : ℝ → Z} (hF : ContinuousOn F (Ico 0 1)) (hFr : ∀ s, F s ∈ d.Zr) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : d.ΘY i t (abstractGlue_conv (d.VZ j) F t) = 0 := by
  unfold abstractGlue_conv
  rw [← (d.ΘY i t).intervalIntegral_comp_comm
    (abstractGlue_VZ_integrable d hC herr j hF hFr ht), ← norm_le_zero_iff]
  refine (abstractGlue_integral_le hA le_rfl ht fun s hs => ?_).trans_eq (by simp)
  have hts : t - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  rw [d.VZ_other i j hij _ hts t ht _ (hFr s)]
  simp

/-- At its own center the localized response gives the flat source. -/
theorem abstractGlue_agree [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    (d : GlueData κ C err N X Z Y Γ)
    (hA : abstractGlue_IsConst κ A) (hC : 0 ≤ C) (herr : 0 ≤ err) (j : Fin N) {F : ℝ → Z}
    {Q : ℝ} (hQ : 0 ≤ Q) (hF : abstractGlue_IsSource κ Q F) (hFr : ∀ s, F s ∈ d.Zr) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    ‖d.ΘY j t (abstractGlue_conv (d.VZ j) F t) - d.ΘX t (abstractGlue_conv d.KX F t)‖
      ≤ err * (A * Q) * (1 - t) ^ (-(1 / 2) + κ) := by
  have hi := abstractGlue_VZ_integrable d hC herr j hF.cont hFr ht
  have hi' := abstractGlue_conv_integrable (abstractGlue_KX d) hF.cont ht
  have hw := (Flat.glue_rpow_pos ht (-(1 / 4))).le
  unfold abstractGlue_conv
  rw [← (d.ΘY j t).intervalIntegral_comp_comm hi, ← (d.ΘX t).intervalIntegral_comp_comm hi',
    ← intervalIntegral.integral_sub ⟨(d.ΘY j t).integrable_comp hi.1, (d.ΘY j t).integrable_comp hi.2⟩
      ⟨(d.ΘX t).integrable_comp hi'.1, (d.ΘX t).integrable_comp hi'.2⟩]
  refine (abstractGlue_integral_le hA (M := err * (1 - t) ^ (-(1 / 4) : ℝ) * Q)
    (by positivity) ht fun s hs => ?_).trans_eq ?_
  · have hts : t - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have hr0 : 0 ≤ (t - s) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hts.1.le _
    calc _ ≤ err * (1 - t) ^ (-(1 / 4) : ℝ) * (t - s) ^ (-(3 / 4) : ℝ) * ‖F s‖ :=
          d.VZ_agree j _ hts t ht _ (hFr s)
      _ ≤ err * (1 - t) ^ (-(1 / 4) : ℝ) * (t - s) ^ (-(3 / 4) : ℝ)
            * (Q * (1 - s) ^ (-(1 / 2) + κ)) :=
          mul_le_mul_of_nonneg_left (hF.norm s ⟨hs.1, hs.2.trans ht.2⟩) (by positivity)
      _ = _ := by ring
  · rw [show -(1 / 2) + κ = -(1 / 4) + (κ - 1 / 4) by ring, ← Flat.glue_weight_mul ht]
    ring

/-- The linearized source at the center `i` of the response of the center `j`. -/
theorem abstractGlue_cross [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    (d : GlueData κ C err N X Z Y Γ) (hκ1 : κ < 1 / 4)
    (hA : abstractGlue_IsConst κ A) (hC : 0 ≤ C) (herr : 0 ≤ err) (i j : Fin N) {F : ℝ → Z}
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hF : abstractGlue_IsSource κ Q F)
    (hFr : ∀ s, F s ∈ d.Zr) {γ : Γ} (hγ : ‖γ‖ ≤ P) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ‖d.ΘY i t (abstractGlue_conv (d.KY j) F t + d.SY t (d.datY j γ))
        - if i = j then d.ΘX t (abstractGlue_conv d.KX F t + d.SX t (d.datX γ)) else 0‖
      ≤ err * (C * (A * Q) + C * P + A * Q + P) * (1 - t) ^ (-(1 / 2) + κ) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hw := (Flat.glue_rpow_pos ht (-(1 / 4))).le
  have hw0 := (Flat.glue_rpow_pos ht (-(1 / 2) + κ)).le
  have hw1 : (1 - t) ^ (-(1 / 4) : ℝ) ≤ (1 - t) ^ (-(1 / 2) + κ) :=
    Flat.glue_weight_le ht (by linarith)
  have hA0 := hA.1
  set u := abstractGlue_conv (d.KY j) F t with hu
  set v := abstractGlue_conv (d.VZ j) F t with hv
  set a := d.SY t (d.datY j γ) with ha
  set b := d.VE j t γ with hb
  set δ := if i = j then d.ΘX t (abstractGlue_conv d.KX F t + d.SX t (d.datX γ)) else 0
  have h1 : ‖d.ΘY i t (u - v)‖ ≤ err * (C * (A * Q)) * (1 - t) ^ (-(1 / 2) + κ) := by
    refine ((d.ΘY i t).le_of_opNorm_le_of_le (d.ΘY_norm i t ht)
      (abstractGlue_near d hA hC herr j hQ hF hFr ht)).trans_eq ?_
    rw [show -(1 / 2) + κ = -(1 / 4) + (κ - 1 / 4) by ring, ← Flat.glue_weight_mul ht]
    ring
  have h2 : ‖d.ΘY i t (b - a)‖ ≤ err * (C * P) * (1 - t) ^ (-(1 / 2) + κ) := by
    have h3 : ‖b - a‖ ≤ err * P :=
      (d.VE_near j t ht' γ).trans (mul_le_mul_of_nonneg_left hγ herr)
    refine ((d.ΘY i t).le_of_opNorm_le_of_le (d.ΘY_norm i t ht) h3).trans ?_
    calc C * (1 - t) ^ (-(1 / 4) : ℝ) * (err * P)
        = err * (C * P) * (1 - t) ^ (-(1 / 4) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw1 (by positivity)
  have h4 : ‖d.ΘY i t v + d.ΘY i t b - δ‖
      ≤ err * (A * Q) * (1 - t) ^ (-(1 / 2) + κ) + err * P * (1 - t) ^ (-(1 / 2) + κ) := by
    by_cases hij : i = j
    · subst hij
      have h5 := abstractGlue_agree d hA hC herr i hQ hF hFr ht
      have h6 : ‖d.ΘY i t b - d.ΘX t (d.SX t (d.datX γ))‖
          ≤ err * P * (1 - t) ^ (-(1 / 2) + κ) := by
        refine (d.VE_agree i t ht' t ht γ).trans ?_
        calc err * (1 - t) ^ (-(1 / 4) : ℝ) * ‖γ‖
            ≤ err * (1 - t) ^ (-(1 / 2) + κ) * P := by gcongr
          _ = _ := by ring
      have e : d.ΘY i t v + d.ΘY i t b - δ
          = (d.ΘY i t v - d.ΘX t (abstractGlue_conv d.KX F t))
            + (d.ΘY i t b - d.ΘX t (d.SX t (d.datX γ))) := by
        simp only [δ, ite_true, map_add]
        abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add h5 h6)
    · have h5 : d.ΘY i t v = 0 := abstractGlue_other d hA hC herr hij hF.cont hFr ht
      have h6 : d.ΘY i t b = 0 := d.VE_other i j hij t ht' t ht γ
      simp only [δ, h5, h6, ite_eq_right hij, add_zero, sub_zero, norm_zero]
      positivity
  have e : d.ΘY i t (u + a) - δ
      = d.ΘY i t (u - v) - d.ΘY i t (b - a) + (d.ΘY i t v + d.ΘY i t b - δ) := by
    simp only [map_add, map_sub]
    abel
  rw [e]
  calc _ ≤ _ := (norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h4)
    _ = _ := by ring

/-- The source that belongs to the approximate solution differs little from the source that
was put in. -/
theorem abstractGlue_source_close [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    (d : GlueData κ C err N X Z Y Γ) (hκ1 : κ < 1 / 4)
    (hA : abstractGlue_IsConst κ A) (hC : 0 ≤ C) (herr : 0 ≤ err) {P Q : ℝ} (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) {f F : Fin N → ℝ → Z} {x : Fin N → ℝ → X} {γ : Fin N → Γ} {g : ℝ → Y}
    (hf : ∀ j s, f j s = d.ΘY j s (g s)) (hfc : ∀ j, ContinuousOn (f j) (Ico 0 1))
    (hFx : ∀ j s, F j s = f j s + d.ΘX s (x j s)) (hF : ∀ j, abstractGlue_IsSource κ Q (F j))
    (hxc : ∀ j, ContinuousOn (x j) (Ico 0 1))
    (hxP : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, ‖x j s‖ ≤ P * (1 - s) ^ (κ - 1 / 4))
    (hγ : ∀ j, ‖γ j‖ ≤ P)
    (hx : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, x j t = abstractGlue_conv d.KX (f j) t
      + d.SX t (d.datX (γ j)) + abstractGlue_conv d.KX (fun s => d.ΘU s (x j s)) t)
    (i : Fin N) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ‖F i t - d.ΘY i t (g t + ∑ j, (abstractGlue_conv (d.KY j) (F j) t
        + d.SY t (d.datY j (γ j))))‖
      ≤ err * (C * (A * (C * P)) + N * (C * (A * Q) + C * P + A * Q + P))
        * (1 - t) ^ (-(1 / 2) + κ) := by
  have hFr : ∀ j s, F j s ∈ d.Zr := fun j s => by
    rw [hFx, hf]
    exact d.Zr.add_mem (d.ΘY_mem j s _) (d.ΘX_mem s _)
  set S : Fin N → Y := fun j => abstractGlue_conv (d.KY j) (F j) t + d.SY t (d.datY j (γ j))
  set δ : Z := d.ΘX t (abstractGlue_conv d.KX (F i) t + d.SX t (d.datX (γ i)))
  -- the profile and its cutoff give nearly the same response
  have hXc := abstractGlue_apply_continuousOn d.ΘX_cont d.ΘX_norm (hxc i)
  have hUc := abstractGlue_apply_continuousOn d.ΘU_cont d.ΘU_norm (hxc i)
  have h1 : abstractGlue_conv d.KX (F i) t + d.SX t (d.datX (γ i)) - x i t
      = abstractGlue_conv d.KX (fun s => d.ΘX s (x i s) - d.ΘU s (x i s)) t := by
    have e1 : abstractGlue_conv d.KX (F i) t = abstractGlue_conv d.KX (f i) t
        + abstractGlue_conv d.KX (fun s => d.ΘX s (x i s)) t := by
      have := abstractGlue_conv_lin (abstractGlue_KX d) (hfc i) hXc 1 ht
      simp only [one_smul] at this
      rw [← this]
      exact congrArg (abstractGlue_conv d.KX · t) (funext (hFx i))
    rw [abstractGlue_conv_sub (abstractGlue_KX d) hXc hUc ht, e1]
    nth_rewrite 1 [hx i t ht]
    abel
  have h2 : ‖δ - d.ΘX t (x i t)‖
      ≤ err * (C * (A * (C * P))) * (1 - t) ^ (-(1 / 2) + κ) := by
    have h3 : ‖abstractGlue_conv d.KX (fun s => d.ΘX s (x i s) - d.ΘU s (x i s)) t‖
        ≤ A * (C * (err * P)) * (1 - t) ^ (κ - 1 / 4) := by
      refine abstractGlue_conv_norm hA hC (mul_nonneg herr hP) d.KX_norm (fun s hs => ?_) ht
      have h4 := (d.ΘX s - d.ΘU s).le_of_opNorm_le_of_le (d.Θ_close s hs) (hxP i s hs)
      rw [sub_apply] at h4
      refine h4.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Flat.glue_weight_le hs (by linarith))
        (mul_nonneg herr hP)
    rw [← map_sub, h1]
    refine ((d.ΘX t).le_of_opNorm_le_of_le (d.ΘX_norm t ht) h3).trans_eq ?_
    rw [show -(1 / 2) + κ = -(1 / 4) + (κ - 1 / 4) by ring, ← Flat.glue_weight_mul ht]
    ring
  have h5 : ‖∑ j, (d.ΘY i t (S j) - if i = j then δ else 0)‖
      ≤ N * (err * (C * (A * Q) + C * P + A * Q + P) * (1 - t) ^ (-(1 / 2) + κ)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (err * (C * (A * Q) + C * P + A * Q + P)
      * (1 - t) ^ (-(1 / 2) + κ)) fun j _ => ?_).trans_eq (by simp)
    have h6 := abstractGlue_cross d hκ1 hA hC herr i j hP hQ (hF j) (hFr j) (hγ j) ht
    by_cases hij : i = j
    · subst hij; exact h6
    · simpa only [ite_eq_right hij] using h6
  have e : F i t - d.ΘY i t (g t + ∑ j, S j)
      = -(δ - d.ΘX t (x i t)) - ∑ j, (d.ΘY i t (S j) - if i = j then δ else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), map_add, map_sum,
      hFx, hf]
    abel
  rw [e]
  calc _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_neg _).trans_le h2) h5)
    _ = _ := by ring

/-- The approximate right inverse of the linear part. -/
theorem abstractGlue_exists_inverse [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    (d : GlueData κ C err N X Z Y Γ) (hκ1 : κ < 1 / 4) (hA : abstractGlue_IsConst κ A)
    (hC : 0 ≤ C) (herr : 0 ≤ err) :
    ∃ T : (Ico (0 : ℝ) 1 →ᵇ Y) →ₗ[ℝ] (Fin N → Γ) × (Ico (0 : ℝ) 1 →ᵇ Y),
      (∀ g, ‖T g‖ ≤ (abstractGlue_c1 A C + abstractGlue_c3 A C N) * ‖g‖) ∧
      ∀ g, ∀ t ∈ Ico (0 : ℝ) 1, ‖Flat.ev κ (T g).2 t
        - ∑ j, abstractGlue_conv (d.KY j) (fun s => d.ΘY j s (Flat.ev κ (T g).2 s)) t
        - ∑ j, d.SY t (d.datY j ((T g).1 j)) - abstractGlue_conv d.L (Flat.ev κ (T g).2) t
        - Flat.ev κ g t‖ ≤ err * abstractGlue_c5 A C N * ‖g‖ * (1 - t) ^ (κ - 1 / 4) := by
  have hA0 := hA.1
  obtain ⟨hc1, hc2, hc3, hc4, -⟩ := abstractGlue_const_nonneg hA0 hC N
  have hc3' := zero_le_one.trans hc3
  have hsrc : ∀ (j : Fin N) (z : Ico (0 : ℝ) 1 →ᵇ Y),
      abstractGlue_IsSource κ (C * ‖z‖) (fun s => d.ΘY j s (Flat.ev κ z s)) := fun j z =>
    abstractGlue_isSource (d.ΘY_cont j) (d.ΘY_norm j) (Flat.glue_ev_continuousOn κ z)
      fun s hs => Flat.glue_ev_norm_le κ z hs
  have hlin : ∀ (j : Fin N) (c : ℝ) (z z' : Ico (0 : ℝ) 1 →ᵇ Y) (s : ℝ),
      d.ΘY j s (Flat.ev κ (c • z + z') s)
        = c • d.ΘY j s (Flat.ev κ z s) + d.ΘY j s (Flat.ev κ z' s) := fun j c z z' s => by
    simp only [Flat.glue_ev_add, Flat.glue_ev_smul, map_add, map_smul]
  -- the flat responses to the sources, and their corrections
  have hHb : ∀ j g, ∀ t ∈ Ico (0 : ℝ) 1,
      ‖abstractGlue_conv d.KX (fun s => d.ΘY j s (Flat.ev κ g s)) t‖
        ≤ A * (C * (C * ‖g‖)) * (1 - t) ^ (κ - 1 / 4) := fun j g t ht =>
    abstractGlue_conv_norm hA hC (by positivity) d.KX_norm (hsrc j g).norm ht
  have hH : ∀ j : Fin N, ∃ H : (Ico (0 : ℝ) 1 →ᵇ Y) →ₗ[ℝ] (Ico (0 : ℝ) 1 →ᵇ X),
      ∀ g, ∀ t ∈ Ico (0 : ℝ) 1, Flat.ev κ (H g) t
        = abstractGlue_conv d.KX (fun s => d.ΘY j s (Flat.ev κ g s)) t := fun j =>
    Flat.glue_exists_linear _
      (fun g => abstractGlue_conv_continuousOn (abstractGlue_KX d) (hsrc j g).cont)
      (fun g => ⟨_, hHb j g⟩) fun c w w' t ht => by
        rw [← abstractGlue_conv_lin (abstractGlue_KX d) (hsrc j w).cont (hsrc j w').cont c ht]
        exact congrArg (abstractGlue_conv d.KX · t) (funext (hlin j c w w'))
  choose H hH using hH
  set I : Fin N → (Ico (0 : ℝ) 1 →ᵇ Y) →ₗ[ℝ] Γ × (Ico (0 : ℝ) 1 →ᵇ X) := fun j => d.inv ∘ₗ H j
    with hI
  have hIn : ∀ j g, ‖I j g‖ ≤ abstractGlue_c1 A C * ‖g‖ := fun j g => by
    have h1 : ‖H j g‖ ≤ A * (C * (C * ‖g‖)) :=
      Flat.glue_norm_le_of_ev (κ := κ) (by positivity) fun t ht => by
        rw [hH j g t ht]; exact hHb j g t ht
    refine (d.inv_norm (H j g)).trans ((mul_le_mul_of_nonneg_left h1 hC).trans_eq ?_)
    unfold abstractGlue_c1
    ring
  have hγ : ∀ j g, ‖(I j g).1‖ ≤ abstractGlue_c1 A C * ‖g‖ := fun j g =>
    (norm_fst_le _).trans (hIn j g)
  have hxP : ∀ j g, ∀ s ∈ Ico (0 : ℝ) 1,
      ‖Flat.ev κ (I j g).2 s‖ ≤ abstractGlue_c1 A C * ‖g‖ * (1 - s) ^ (κ - 1 / 4) :=
    fun j g s hs => (Flat.glue_ev_norm_le κ _ hs).trans (mul_le_mul_of_nonneg_right
      ((norm_snd_le _).trans (hIn j g)) (Flat.glue_rpow_pos hs _).le)
  -- the complete sources
  set F : Fin N → (Ico (0 : ℝ) 1 →ᵇ Y) → ℝ → Z := fun j g s =>
    d.ΘY j s (Flat.ev κ g s) + d.ΘX s (Flat.ev κ (I j g).2 s) with hFdef
  have hF : ∀ j g, abstractGlue_IsSource κ (abstractGlue_c2 A C * ‖g‖) (F j g) := fun j g => by
    have h1 := hsrc j g
    have h2 := abstractGlue_isSource d.ΘX_cont d.ΘX_norm (Flat.glue_ev_continuousOn κ (I j g).2)
      (hxP j g)
    refine ⟨h1.cont.add h2.cont, fun s hs => ?_⟩
    refine (norm_add_le _ _).trans ((add_le_add (h1.norm s hs) (h2.norm s hs)).trans_eq ?_)
    unfold abstractGlue_c2
    ring
  have hFlin : ∀ (j : Fin N) (c : ℝ) (g g' : Ico (0 : ℝ) 1 →ᵇ Y) (s : ℝ), F j (c • g + g') s = c • F j g s + F j g' s := fun j c g g' s => by
    simp only [hFdef, map_add, map_smul, Prod.snd_add, Prod.smul_snd, Flat.glue_ev_add,
      Flat.glue_ev_smul, smul_add]
    abel
  -- the approximate solution
  have hTb : ∀ g, ∀ t ∈ Ico (0 : ℝ) 1, ‖Flat.ev κ g t + ∑ j, (abstractGlue_conv (d.KY j) (F j g) t
      + d.SY t (d.datY j (I j g).1))‖
        ≤ abstractGlue_c3 A C N * ‖g‖ * (1 - t) ^ (κ - 1 / 4) := fun g t ht => by
    have h1 : ∀ j, ‖abstractGlue_conv (d.KY j) (F j g) t + d.SY t (d.datY j (I j g).1)‖
        ≤ (A * (C * (abstractGlue_c2 A C * ‖g‖)) + C * (C * (abstractGlue_c1 A C * ‖g‖)))
          * (1 - t) ^ (κ - 1 / 4) := fun j => by
      have h2 := abstractGlue_conv_norm hA hC (by positivity) (d.KY_norm j) (hF j g).norm ht
      have h3 : ‖d.SY t (d.datY j (I j g).1)‖ ≤ C * (C * (abstractGlue_c1 A C * ‖g‖)) :=
        (d.SY t).le_of_opNorm_le_of_le (d.SY_norm t ⟨ht.1, ht.2.le⟩)
          ((d.datY j).le_of_opNorm_le_of_le (d.datY_norm j) (hγ j g))
      have h4 := h3.trans (le_mul_of_one_le_right (by positivity)
        (Flat.glue_one_le_weight ht (p := κ - 1 / 4) (by linarith)))
      rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add h2 h4)
    refine (norm_add_le _ _).trans ((add_le_add (Flat.glue_ev_norm_le κ g ht)
      ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => h1 j))).trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold abstractGlue_c3
    ring
  obtain ⟨T, hT⟩ := Flat.glue_exists_linear (κ := κ) (fun g t => Flat.ev κ g t
      + ∑ j, (abstractGlue_conv (d.KY j) (F j g) t + d.SY t (d.datY j (I j g).1)))
    (fun g => (Flat.glue_ev_continuousOn κ g).add (continuousOn_finsetSum _ fun j _ =>
      (abstractGlue_conv_continuousOn (abstractGlue_KY d j) (hF j g).cont).add
        ((d.SY_cont _).mono Ico_subset_Icc_self)))
    (fun g => ⟨_, hTb g⟩) (fun c g g' t ht => by
      have h1 : ∀ j, abstractGlue_conv (d.KY j) (F j (c • g + g')) t
          = c • abstractGlue_conv (d.KY j) (F j g) t + abstractGlue_conv (d.KY j) (F j g') t :=
        fun j => by
          rw [← abstractGlue_conv_lin (abstractGlue_KY d j) (hF j g).cont (hF j g').cont c ht]
          exact congrArg (abstractGlue_conv (d.KY j) · t) (funext (hFlin j c g g'))
      simp only [h1, map_add, map_smul, Prod.fst_add, Prod.smul_fst, Flat.glue_ev_add,
        Flat.glue_ev_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
      abel)
  have hTn : ∀ g, ‖T g‖ ≤ abstractGlue_c3 A C N * ‖g‖ := fun g =>
    Flat.glue_norm_le_of_ev (κ := κ) (by positivity) fun t ht => by
      rw [hT g t ht]; exact hTb g t ht
  refine ⟨(LinearMap.pi fun j => LinearMap.fst ℝ _ _ ∘ₗ I j).prod T, fun g => ?_, fun g t ht => ?_⟩
  · refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_, ?_⟩
    · refine (hγ j g).trans ?_
      rw [add_mul]
      exact le_add_of_nonneg_right (by positivity)
    · refine (hTn g).trans ?_
      rw [add_mul]
      exact le_add_of_nonneg_left (by positivity)
  · change ‖Flat.ev κ (T g) t
        - ∑ j, abstractGlue_conv (d.KY j) (fun s => d.ΘY j s (Flat.ev κ (T g) s)) t
        - ∑ j, d.SY t (d.datY j (I j g).1) - abstractGlue_conv d.L (Flat.ev κ (T g)) t
        - Flat.ev κ g t‖ ≤ _
    have hclose : ∀ i, ∀ s ∈ Ico (0 : ℝ) 1, ‖F i g s - d.ΘY i s (Flat.ev κ (T g) s)‖
        ≤ err * (abstractGlue_c4 A C N * ‖g‖) * (1 - s) ^ (-(1 / 2) + κ) := fun i s hs => by
      rw [hT g s hs]
      refine (abstractGlue_source_close d hκ1 hA hC herr
        (P := abstractGlue_c1 A C * ‖g‖) (Q := abstractGlue_c2 A C * ‖g‖) (by positivity)
        (by positivity) (f := fun j s => d.ΘY j s (Flat.ev κ g s)) (F := fun j => F j g)
        (x := fun j => Flat.ev κ (I j g).2) (γ := fun j => (I j g).1) (g := Flat.ev κ g)
        (fun j s => rfl) (fun j => (hsrc j g).cont) (fun j s => rfl) (fun j => hF j g)
        (fun j => Flat.glue_ev_continuousOn κ _) (fun j => hxP j g) (fun j => hγ j g)
        (fun j r hr => ?_) i hs).trans_eq ?_
      · rw [← hH j g r hr]
        exact d.inv_eq (H j g) r hr
      · unfold abstractGlue_c4
        ring
    have h1 : ∀ j, ‖abstractGlue_conv (d.KY j) (F j g) t
        - abstractGlue_conv (d.KY j) (fun s => d.ΘY j s (Flat.ev κ (T g) s)) t‖
          ≤ A * (C * (err * (abstractGlue_c4 A C N * ‖g‖))) * (1 - t) ^ (κ - 1 / 4) := fun j => by
      rw [← abstractGlue_conv_sub (abstractGlue_KY d j) (hF j g).cont (hsrc j (T g)).cont ht]
      exact abstractGlue_conv_norm hA hC (by positivity) (d.KY_norm j) (hclose j) ht
    have h2 := abstractGlue_conv_norm hA herr
      (mul_nonneg hc3' (norm_nonneg g)) (abstractGlue_L d herr).norm
      (fun s hs => (Flat.glue_ev_norm_le κ (T g) hs).trans (mul_le_mul (hTn g)
        (Flat.glue_weight_le hs (q := κ - 1 / 4) (p := -(1 / 2) + κ) (by linarith))
        (Flat.glue_rpow_pos hs _).le (by positivity))) ht
    have e : Flat.ev κ (T g) t
        - ∑ j, abstractGlue_conv (d.KY j) (fun s => d.ΘY j s (Flat.ev κ (T g) s)) t
        - ∑ j, d.SY t (d.datY j (I j g).1) - abstractGlue_conv d.L (Flat.ev κ (T g)) t
        - Flat.ev κ g t = ∑ j, (abstractGlue_conv (d.KY j) (F j g) t
          - abstractGlue_conv (d.KY j) (fun s => d.ΘY j s (Flat.ev κ (T g) s)) t)
          - abstractGlue_conv d.L (Flat.ev κ (T g)) t := by
      nth_rewrite 1 [hT g t ht]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun j _ => h1 j)) h2).trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold abstractGlue_c5
    ring


end Linear

/-- If the errors are small enough, the nonlinear equation linearized about the sum of the profiles
has a small solution for every small right side. -/
theorem abstract_glue {κ C : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 4) (hC : 0 < C) (N : ℕ) :
    ∃ err₀ : ℝ, 0 < err₀ ∧ ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ (X Z Y Γ : Type*)
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Z]
      [NormedSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [CompleteSpace Y] [NormedAddCommGroup Γ] [NormedSpace ℝ Γ] [CompleteSpace Γ] (err : ℝ)
      (d : GlueData κ C err N X Z Y Γ), err ≤ err₀ → ∀ g : Ico (0 : ℝ) 1 →ᵇ Y, ‖g‖ ≤ ε →
      ∃ (γ : Fin N → Γ) (z : Ico (0 : ℝ) 1 →ᵇ Y), ‖z‖ ≤ η ∧ (∀ j, ‖γ j‖ ≤ η) ∧
        ∀ t ∈ Ico (0 : ℝ) 1, Flat.ev κ z t = Flat.ev κ g t + ∑ j, d.SY t (d.datY j (γ j))
          + ∑ j, (∫ s in (0 : ℝ)..t, d.KY j (t - s) (d.ΘY j s (Flat.ev κ z s)))
          + (∫ s in (0 : ℝ)..t, d.B (t - s) (Flat.ev κ z s) (Flat.ev κ z s))
          + ∫ s in (0 : ℝ)..t, d.L (t - s) (Flat.ev κ z s) := by
  obtain ⟨A, hA⟩ := abstractGlue_exists_const hκ hκ1
  have hA0 := hA.1
  obtain ⟨hc1, -, hc3, -, hc5⟩ := abstractGlue_const_nonneg hA0 hC.le N
  set a := abstractGlue_c5 A C N with ha
  set M := abstractGlue_c1 A C + abstractGlue_c3 A C N with hMdef
  have hM : 0 < M := by linarith
  obtain ⟨η₀, hη₀, hcorr⟩ := abstractGlue_correction M (A * C + 1) hM (by positivity)
  refine ⟨1 / (2 * (a + 1)), by positivity, fun η hη => ⟨min η₀ (η / (4 * M)), by positivity, ?_⟩⟩
  intro X Z Y Γ _ _ _ _ _ _ _ _ _ _ _ _ err d₀ herr g hg
  -- an error bound that is not negative
  set e : ℝ := max err 0 with he
  have he0 : 0 ≤ e := le_max_right _ _
  have he1 : e * a ≤ 1 / 2 := by
    have h1 : e ≤ 1 / (2 * (a + 1)) := max_le herr (by positivity)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set d := abstractGlue_relax d₀ (le_max_left err 0) with hd
  obtain ⟨Lin, hLin⟩ := abstractGlue_exists_lin (Γ := Γ) (datY := d.datY) hκ1 hA hC.le he0
    d.SY_cont d.SY_norm (abstractGlue_KY d) d.ΘY_cont d.ΘY_norm (abstractGlue_L d he0)
  obtain ⟨T, hTn, hT⟩ := abstractGlue_exists_inverse d hκ1 hA hC.le he0
  obtain ⟨Q, hQ, hQn⟩ := abstractGlue_exists_bilin hκ hA hC.le d.B_cont d.B_norm
  obtain ⟨w, hw, hwn⟩ := hcorr _ _ Lin T (fun v _ => Q v) hTn (fun g => by
      refine Flat.glue_norm_le_of_ev (κ := κ) (by positivity) fun t ht => ?_
      rw [Flat.glue_ev_sub, hLin _ t ht]
      refine (hT g t ht).trans (mul_le_mul_of_nonneg_right ?_ (Flat.glue_rpow_pos ht _).le)
      exact mul_le_mul_of_nonneg_right he1 (norm_nonneg _))
    (fun v w => (hQn v w).trans (by gcongr; linarith)) (by
      refine Flat.glue_ev_ext (κ := κ) fun t ht => ?_
      rw [hQ 0 t ht, Flat.glue_ev_zero]
      simp [Flat.glue_ev_zero]) g (hg.trans (min_le_left _ _))
  have hwη : ‖w‖ ≤ η := by
    have h1 := hg.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨w.1, w.2, (norm_snd_le _).trans hwη,
    fun j => (norm_le_pi_norm _ j).trans ((norm_fst_le _).trans hwη), fun t ht => ?_⟩
  have h1 := congrArg (fun v => Flat.ev κ v t) hw
  simp only [Flat.glue_ev_add, hLin w t ht, hQ w.2 t ht] at h1
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h1
  refine h1.trans ?_
  change _ = Flat.ev κ g t + ∑ j, d.SY t (d.datY j (w.1 j))
    + ∑ j, abstractGlue_conv (d.KY j) (fun s => d.ΘY j s (Flat.ev κ w.2 s)) t
    + (∫ s in (0 : ℝ)..t, d.B (t - s) (Flat.ev κ w.2 s) (Flat.ev κ w.2 s))
    + abstractGlue_conv d.L (Flat.ev κ w.2) t
  abel

end ClosedNS
