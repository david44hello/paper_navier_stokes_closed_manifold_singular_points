-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.AbstractGlue.Conv

/-!
# The linear and the quadratic part of the equation as maps of the weighted path space

Also the constants of the approximate inverse.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace ClosedNS

variable {κ C err A : ℝ} {N : ℕ} {Z Y Γ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Γ] [NormedSpace ℝ Γ]

/-- The constant of the corrections. -/
def abstractGlue_c1 (A C : ℝ) : ℝ := C * (A * (C * C))
/-- The constant of the sources. -/
def abstractGlue_c2 (A C : ℝ) : ℝ := C + C * abstractGlue_c1 A C
/-- The constant of the approximate solution. -/
def abstractGlue_c3 (A C : ℝ) (N : ℕ) : ℝ :=
  1 + N * (A * (C * abstractGlue_c2 A C) + C * (C * abstractGlue_c1 A C))
/-- The constant of the error of the sources. -/
def abstractGlue_c4 (A C : ℝ) (N : ℕ) : ℝ :=
  C * (A * (C * abstractGlue_c1 A C)) + N * (C * (A * abstractGlue_c2 A C)
    + C * abstractGlue_c1 A C + A * abstractGlue_c2 A C + abstractGlue_c1 A C)
/-- The constant of the error of the approximate inverse. -/
def abstractGlue_c5 (A C : ℝ) (N : ℕ) : ℝ :=
  N * (A * (C * abstractGlue_c4 A C N)) + A * abstractGlue_c3 A C N

theorem abstractGlue_const_nonneg (hA : 0 ≤ A) (hC : 0 ≤ C) (N : ℕ) :
    0 ≤ abstractGlue_c1 A C ∧ 0 ≤ abstractGlue_c2 A C ∧ 1 ≤ abstractGlue_c3 A C N ∧
      0 ≤ abstractGlue_c4 A C N ∧ 0 ≤ abstractGlue_c5 A C N := by
  have h1 : 0 ≤ abstractGlue_c1 A C := by unfold abstractGlue_c1; positivity
  have h2 : 0 ≤ abstractGlue_c2 A C := by unfold abstractGlue_c2; positivity
  have h3 : 1 ≤ abstractGlue_c3 A C N := by
    unfold abstractGlue_c3
    exact le_add_of_nonneg_right (by positivity)
  have h4 : 0 ≤ abstractGlue_c4 A C N := by unfold abstractGlue_c4; positivity
  have h3' : 0 ≤ abstractGlue_c3 A C N := zero_le_one.trans h3
  exact ⟨h1, h2, h3, h4, by unfold abstractGlue_c5; positivity⟩

/-- The linear part of the equation, as a map of path spaces. -/
theorem abstractGlue_exists_lin [CompleteSpace Y] [CompleteSpace Z]
    (hκ1 : κ < 1 / 4) (hA : abstractGlue_IsConst κ A) (hC : 0 ≤ C) (herr : 0 ≤ err)
    {SY : ℝ → Y →L[ℝ] Y} {KY : Fin N → ℝ → Z →L[ℝ] Y} {ΘY : Fin N → ℝ → Y →L[ℝ] Z}
    {datY : Fin N → Γ →L[ℝ] Y} {L : ℝ → Y →L[ℝ] Y}
    (hSYc : ∀ y, ContinuousOn (fun t => SY t y) (Icc 0 1))
    (hSY : ∀ t ∈ Icc (0 : ℝ) 1, ‖SY t‖ ≤ C) (hKY : ∀ j, abstractGlue_IsKernel C (KY j))
    (hΘc : ∀ j y, ContinuousOn (fun s => ΘY j s y) (Ico 0 1))
    (hΘ : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, ‖ΘY j s‖ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ))
    (hL : abstractGlue_IsKernel err L) :
    ∃ T : (Fin N → Γ) × (Ico (0 : ℝ) 1 →ᵇ Y) →ₗ[ℝ] (Ico (0 : ℝ) 1 →ᵇ Y),
      ∀ w, ∀ t ∈ Ico (0 : ℝ) 1, Flat.ev κ (T w) t = Flat.ev κ w.2 t
        - ∑ j, abstractGlue_conv (KY j) (fun s => ΘY j s (Flat.ev κ w.2 s)) t
        - ∑ j, SY t (datY j (w.1 j)) - abstractGlue_conv L (Flat.ev κ w.2) t := by
  have hsrc : ∀ (j : Fin N) (z : Ico (0 : ℝ) 1 →ᵇ Y),
      abstractGlue_IsSource κ (C * ‖z‖) (fun s => ΘY j s (Flat.ev κ z s)) := fun j z =>
    abstractGlue_isSource (hΘc j) (hΘ j) (Flat.glue_ev_continuousOn κ z)
      fun s hs => Flat.glue_ev_norm_le κ z hs
  refine Flat.glue_exists_linear _ (fun w => ?_) (fun w => ?_) ?_
  · refine (((Flat.glue_ev_continuousOn κ w.2).sub (continuousOn_finsetSum _ fun j _ =>
      abstractGlue_conv_continuousOn (hKY j) (hsrc j w.2).cont)).sub
      (continuousOn_finsetSum _ fun j _ => (hSYc _).mono Ico_subset_Icc_self)).sub
      (abstractGlue_conv_continuousOn hL (Flat.glue_ev_continuousOn κ w.2))
  · refine ⟨‖w.2‖ + ∑ j : Fin N, A * (C * (C * ‖w.2‖)) + ∑ j, C * ‖datY j (w.1 j)‖
      + A * (err * ‖w.2‖), fun t ht => ?_⟩
    have hw := (Flat.glue_rpow_pos ht (κ - 1 / 4)).le
    have h1 : ‖∑ j, abstractGlue_conv (KY j) (fun s => ΘY j s (Flat.ev κ w.2 s)) t‖
        ≤ (∑ j : Fin N, A * (C * (C * ‖w.2‖))) * (1 - t) ^ (κ - 1 / 4) := by
      rw [Finset.sum_mul]
      exact norm_sum_le_of_le _ fun j _ => abstractGlue_conv_norm hA hC (by positivity)
        (hKY j).norm (hsrc j w.2).norm ht
    have h2 : ‖∑ j, SY t (datY j (w.1 j))‖
        ≤ (∑ j, C * ‖datY j (w.1 j)‖) * (1 - t) ^ (κ - 1 / 4) := by
      rw [Finset.sum_mul]
      refine norm_sum_le_of_le _ fun j _ => ?_
      exact ((SY t).le_of_opNorm_le (hSY t ⟨ht.1, ht.2.le⟩) _).trans
        (le_mul_of_one_le_right (by positivity) (Flat.glue_one_le_weight ht (by linarith)))
    have h3 := abstractGlue_conv_norm hA herr (norm_nonneg w.2) hL.norm
      (fun s hs => (Flat.glue_ev_norm_le κ w.2 hs).trans (mul_le_mul_of_nonneg_left
        (Flat.glue_weight_le hs (by linarith)) (norm_nonneg _))) ht
    calc _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (Flat.glue_ev_norm_le κ w.2 ht) h1)) h2)) h3)
      _ = _ := by ring
  · intro c w w' t ht
    have h1 : ∀ j, abstractGlue_conv (KY j)
        (fun s => ΘY j s (Flat.ev κ (c • w + w').2 s)) t
        = c • abstractGlue_conv (KY j) (fun s => ΘY j s (Flat.ev κ w.2 s)) t
          + abstractGlue_conv (KY j) (fun s => ΘY j s (Flat.ev κ w'.2 s)) t := fun j => by
      rw [← abstractGlue_conv_lin (hKY j) (hsrc j w.2).cont (hsrc j w'.2).cont c ht]
      simp only [Prod.snd_add, Prod.smul_snd, Flat.glue_ev_add, Flat.glue_ev_smul, map_add,
        map_smul]
    have h2 : abstractGlue_conv L (Flat.ev κ (c • w + w').2) t
        = c • abstractGlue_conv L (Flat.ev κ w.2) t
          + abstractGlue_conv L (Flat.ev κ w'.2) t := by
      rw [← abstractGlue_conv_lin hL (Flat.glue_ev_continuousOn κ w.2)
        (Flat.glue_ev_continuousOn κ w'.2) c ht]
      refine congrArg (abstractGlue_conv L · t) (funext fun s => ?_)
      simp only [Prod.snd_add, Prod.smul_snd, Flat.glue_ev_add, Flat.glue_ev_smul]
    simp only [h1, h2]
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, Flat.glue_ev_add, Flat.glue_ev_smul, map_add, map_smul,
      Finset.sum_add_distrib, smul_sub, Finset.smul_sum]
    abel

/-- The quadratic term, as a map of the path space. -/
theorem abstractGlue_exists_bilin [CompleteSpace Y] (hκ : 0 < κ)
    (hA : abstractGlue_IsConst κ A) (hC : 0 ≤ C) {B : ℝ → Y →L[ℝ] Y →L[ℝ] Y}
    (hBc : ∀ y y', ContinuousOn (fun t => B t y y') (Ioc 0 1))
    (hBn : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y y', ‖B t y y'‖ ≤ C * t ^ (-(3 / 4) : ℝ) * ‖y‖ * ‖y'‖) :
    ∃ Q : (Ico (0 : ℝ) 1 →ᵇ Y) → (Ico (0 : ℝ) 1 →ᵇ Y),
      (∀ v, ∀ t ∈ Ico (0 : ℝ) 1, Flat.ev κ (Q v) t
        = ∫ s in (0 : ℝ)..t, B (t - s) (Flat.ev κ v s) (Flat.ev κ v s)) ∧
      ∀ v w, ‖Q v - Q w‖ ≤ A * C * (‖v‖ + ‖w‖) * ‖v - w‖ := by
  have hA0 := hA.1
  have hts : ∀ {t s : ℝ}, t ∈ Ico (0 : ℝ) 1 → s ∈ Ico (0 : ℝ) t →
      t - s ∈ Ioc (0 : ℝ) 1 ∧ s ∈ Ico (0 : ℝ) 1 := fun ht hs =>
    ⟨⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩, hs.1, hs.2.trans ht.2⟩
  have hB : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, ∀ a b : Y, ∀ P R : ℝ, 0 ≤ P → 0 ≤ R →
      ‖a‖ ≤ P * (1 - s) ^ (κ - 1 / 4) → ‖b‖ ≤ R * (1 - s) ^ (κ - 1 / 4) →
      ‖B r a b‖ ≤ C * (P * R) * r ^ (-(3 / 4) : ℝ) * (1 - s) ^ (-(1 / 2) + κ) := by
    intro r hr s hs a b P R hP hR ha hb
    have hr0 : 0 ≤ r ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hr.1.le _
    have hw := (Flat.glue_rpow_pos hs (κ - 1 / 4)).le
    calc ‖B r a b‖ ≤ C * r ^ (-(3 / 4) : ℝ) * ‖a‖ * ‖b‖ := hBn r hr a b
      _ ≤ C * r ^ (-(3 / 4) : ℝ) * (P * (1 - s) ^ (κ - 1 / 4)) * (R * (1 - s) ^ (κ - 1 / 4)) := by
          gcongr
      _ = C * (P * R) * r ^ (-(3 / 4) : ℝ) * ((1 - s) ^ (κ - 1 / 4) * (1 - s) ^ (κ - 1 / 4)) := by
          ring
      _ ≤ _ := by
          rw [Flat.glue_weight_mul hs]
          exact mul_le_mul_of_nonneg_left (Flat.glue_weight_le hs (by linarith)) (by positivity)
  have hjoint : ∀ v : Ico (0 : ℝ) 1 →ᵇ Y, ContinuousOn (fun p : ℝ × ℝ =>
      B p.1 (Flat.ev κ v p.2) (Flat.ev κ v p.2)) (Ioc 0 1 ×ˢ Ico 0 1) := fun v =>
    abstractGlue_bilin_continuousOn hBc hBn (Flat.glue_ev_continuousOn κ v)
  have hloc : ∀ v : Ico (0 : ℝ) 1 →ᵇ Y, ∀ b < (1 : ℝ), ∃ M : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
      ∀ s ∈ Icc 0 b, ‖B r (Flat.ev κ v s) (Flat.ev κ v s)‖ ≤ M * r ^ (-(3 / 4) : ℝ) := by
    intro v b hb
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((Flat.glue_ev_continuousOn κ v).mono
        (show Icc 0 b ⊆ Ico 0 1 from fun s hs => ⟨hs.1, hs.2.trans_lt hb⟩))
    refine ⟨C * R * R, fun r hr s hs => (hBn r hr _ _).trans ?_⟩
    have hr0 : 0 ≤ r ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hr.1.le _
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR s hs)
    calc _ ≤ C * r ^ (-(3 / 4) : ℝ) * R * R := by gcongr <;> exact hR s hs
      _ = _ := by ring
  have hex : ∀ v : Ico (0 : ℝ) 1 →ᵇ Y, ∃ V : Ico (0 : ℝ) 1 →ᵇ Y, ∀ t ∈ Ico (0 : ℝ) 1,
      Flat.ev κ V t = ∫ s in (0 : ℝ)..t, B (t - s) (Flat.ev κ v s) (Flat.ev κ v s) := fun v =>
    Flat.glue_exists_traj (M := A * (C * (‖v‖ * ‖v‖)))
      (abstractGlue_joint_continuousOn (G := fun r s => B r (Flat.ev κ v s) (Flat.ev κ v s))
        (hjoint v) (hloc v)) fun t ht =>
      abstractGlue_integral_le hA (by positivity) ht fun s hs =>
        hB _ (hts ht hs).1 s (hts ht hs).2 _ _ _ _ (norm_nonneg _) (norm_nonneg _)
          (Flat.glue_ev_norm_le κ v (hts ht hs).2) (Flat.glue_ev_norm_le κ v (hts ht hs).2)
  choose Q hQ using hex
  refine ⟨Q, hQ, fun v w => Flat.glue_norm_le_of_ev (κ := κ) (by positivity) fun t ht => ?_⟩
  rw [Flat.glue_ev_sub, hQ v t ht, hQ w t ht, ← intervalIntegral.integral_sub
    (abstractGlue_joint_integrable (G := fun r s => B r (Flat.ev κ v s) (Flat.ev κ v s))
      (hjoint v) (hloc v) ht)
    (abstractGlue_joint_integrable (G := fun r s => B r (Flat.ev κ w s) (Flat.ev κ w s))
      (hjoint w) (hloc w) ht)]
  refine (abstractGlue_integral_le hA (M := C * ((‖v‖ + ‖w‖) * ‖v - w‖)) (by positivity) ht
    fun s hs => ?_).trans_eq (by ring)
  obtain ⟨h1, h2⟩ := hts ht hs
  have e : B (t - s) (Flat.ev κ v s) (Flat.ev κ v s) - B (t - s) (Flat.ev κ w s) (Flat.ev κ w s)
      = B (t - s) (Flat.ev κ (v - w) s) (Flat.ev κ v s)
        + B (t - s) (Flat.ev κ w s) (Flat.ev κ (v - w) s) := by
    rw [Flat.glue_ev_sub, map_sub (B (t - s)), map_sub (B (t - s) (Flat.ev κ w s)), sub_apply]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add
    (hB _ h1 s h2 _ _ _ _ (norm_nonneg _) (norm_nonneg _) (Flat.glue_ev_norm_le κ (v - w) h2)
      (Flat.glue_ev_norm_le κ v h2))
    (hB _ h1 s h2 _ _ _ _ (norm_nonneg _) (norm_nonneg _) (Flat.glue_ev_norm_le κ w h2)
      (Flat.glue_ev_norm_le κ (v - w) h2))).trans_eq (by ring))

end ClosedNS
