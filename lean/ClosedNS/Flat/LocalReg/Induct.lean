-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.LocalReg.Boot
public import ClosedNS.Flat.LocalReg.Limit

/-!
# Weak solutions belong to all Sobolev classes

Induction on the order for a system on the whole space with smooth coefficients of compact
support. The equation holds for test fields with support in an open set `W`, and the result
holds after multiplication by any cutoff function of `W`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

theorem localReg_sum_in_apply (v : Fin 3 → E) (i : Fin 3) :
    (∑ j, localReg_in j (v j)) i = v i :=
  congrArg (fun g : G => g i) (localReg_sum_in (WithLp.toLp 2 v))

theorem localReg_cut_far {W : Set E} {ζ : E → ℝ} (hζ : localReg_Cut W ζ) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) :
    ∃ R : ℝ, ∀ x, R < ‖x‖ → ζ x • g x = 0 := by
  obtain ⟨R, hR⟩ := localReg_far hζ.compact
  exact ⟨R, fun x hx => by rw [hR x hx, zero_smul]⟩

theorem localReg_H_const_zero (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    localReg_H m (fun _ : E => (0 : F)) :=
  localReg_H_smooth m contDiff_const HasCompactSupport.zero

/-- The field with the entries `v j` has the order of its entries. -/
theorem localReg_H_in {m : ℕ} {v : Fin 3 → E → E} (hv : ∀ j, localReg_H m (v j)) :
    localReg_H m (fun y => ∑ j, localReg_in j (v j y)) :=
  localReg_H.sum _ (fun j => (hv j).clm (localReg_in j)) (localReg_H_const_zero m)

variable {W : Set E} {w f : E → E} {Dw : E → G} {B : E → G →L[ℝ] G} {b : E → G →L[ℝ] E}
  {c : E → E →L[ℝ] G} {e : E → E →L[ℝ] E}

/-- The flux of the system. -/
def localReg_V (B : E → G →L[ℝ] G) (c : E → E →L[ℝ] G) (w : E → E) (Dw : E → G) (y : E) : G :=
  Dw y + B y (Dw y) + c y (w y)

/-- The terms of order zero of the system. -/
def localReg_U (b : E → G →L[ℝ] E) (e : E → E →L[ℝ] E) (w : E → E) (Dw : E → G) (y : E) : E :=
  b y (Dw y) + e y (w y)

/-- Smooth coefficients with compact support. -/
structure localReg_Coef (B : E → G →L[ℝ] G) (b : E → G →L[ℝ] E) (c : E → E →L[ℝ] G)
    (e : E → E →L[ℝ] E) (f : E → E) : Prop where
  B_smooth : ContDiff ℝ ∞ B
  B_compact : HasCompactSupport B
  b_smooth : ContDiff ℝ ∞ b
  b_compact : HasCompactSupport b
  c_smooth : ContDiff ℝ ∞ c
  c_compact : HasCompactSupport c
  e_smooth : ContDiff ℝ ∞ e
  e_compact : HasCompactSupport e
  f_smooth : ContDiff ℝ ∞ f
  f_compact : HasCompactSupport f

/-- The induction hypothesis: the localized solution and its localized gradient have order `m`. -/
def localReg_Ind (W : Set E) (w : E → E) (Dw : E → G) (m : ℕ) : Prop :=
  ∀ ζ, localReg_Cut W ζ → localReg_H m (fun y => ζ y • w y) ∧ localReg_H m (fun y => ζ y • Dw y)

theorem localReg_Ind.entry {m : ℕ} (h : localReg_Ind W w Dw m) {ζ : E → ℝ}
    (hζ : localReg_Cut W ζ) (i : Fin 3) : localReg_H m (fun y => ζ y • Dw y i) :=
  (h ζ hζ).2.clm (localReg_pr i)

/-- The right side of the localized equation has order `m`. -/
theorem localReg_Ind.rhs {m : ℕ} (h : localReg_Ind W w Dw m) (hco : localReg_Coef B b c e f)
    {ζ : E → ℝ} (hζ : localReg_Cut W ζ) :
    localReg_H m (localReg_rhs ζ (localReg_V B c w Dw) (localReg_U b e w Dw) f) := by
  have h1 : localReg_H m (fun y => ζ y • f y) :=
    localReg_H_smooth m (hζ.smooth.smul hco.f_smooth) hζ.compact.smul_right
  have h2 : localReg_H m (fun y => ζ y • localReg_U b e w Dw y) := by
    have h3 := ((h ζ hζ).2.mul hco.b_smooth hco.b_compact).add
      ((h ζ hζ).1.mul hco.e_smooth hco.e_compact)
    simpa only [localReg_U, smul_add, map_smul] using h3
  have h4 : ∀ i, localReg_H m (fun y => localReg_d i ζ y • localReg_V B c w Dw y i) := fun i => by
    have h5 := h _ (hζ.d i)
    have h6 := ((h5.2.add (h5.2.mul hco.B_smooth hco.B_compact)).add
      (h5.1.mul hco.c_smooth hco.c_compact)).clm (localReg_pr i)
    have h7 : (fun y => localReg_d i ζ y • localReg_V B c w Dw y i) = fun y =>
        localReg_pr i (localReg_d i ζ y • Dw y + B y (localReg_d i ζ y • Dw y)
          + c y (localReg_d i ζ y • w y)) := by
      ext1 y
      rw [map_smul, map_smul, ← smul_add, ← smul_add, map_smul]
      rfl
    rw [h7]
    exact h6
  exact (h1.sub h2).sub (localReg_H.sum _ h4 (localReg_H_const_zero m))

/-- The induction on the order. -/
theorem localReg_all : ∃ θ : ℝ, 0 < θ ∧ ∀ (W : Set E) (w f : E → E) (Dw : E → G)
    (B : E → G →L[ℝ] G) (b : E → G →L[ℝ] E) (c : E → E →L[ℝ] G) (e : E → E →L[ℝ] E),
    localReg_Coef B b c e f → (∀ y, ‖B y‖ ≤ θ) →
    localReg_Sys W w Dw (localReg_V B c w Dw) (localReg_U b e w Dw) f →
    ∀ m, localReg_Ind W w Dw m := by
  obtain ⟨θ, hθ, hgain⟩ := localReg_gain
  refine ⟨θ, hθ, fun W w f Dw B b c e hco hBθ hsys m => ?_⟩
  have h0 : localReg_Ind W w Dw 0 := fun ζ hζ =>
    ⟨localReg_H_zero (localReg_cut_mem hζ hsys.w_mem) (localReg_cut_far hζ w),
      localReg_H_zero (localReg_cut_mem hζ hsys.Dw_mem) (localReg_cut_far hζ Dw)⟩
  induction m with
  | zero => exact h0
  | succ m ih =>
    have hD : ∀ ζ, localReg_Cut W ζ → ∀ i,
        localReg_H m (fun y => localReg_d i ζ y • w y + ζ y • Dw y i) := fun ζ hζ i =>
      (ih _ (hζ.d i)).1.add (ih.entry hζ i)
    have h1 : ∀ ζ, localReg_Cut W ζ → localReg_H (m + 1) (fun y => ζ y • w y) := fun ζ hζ =>
      localReg_H_succ (h0 ζ hζ).1 (fun i => hsys.weak_cut hζ i) (hD ζ hζ)
    have h2 : ∀ ζ, localReg_Cut W ζ → localReg_H (m + 2) (fun y => ζ y • w y) := fun ζ hζ => by
      set T : E → G := fun y => ∑ i, localReg_in i (localReg_d i ζ y • w y)
      have hT : localReg_H (m + 1) T := localReg_H_in fun i => h1 _ (hζ.d i)
      have hent : ∀ i, (fun y => (ζ y • Dw y + T y) i)
          = fun y => localReg_d i ζ y • w y + ζ y • Dw y i := fun i => by
        ext1 y
        rw [add_comm, PiLp.add_apply, localReg_sum_in_apply]
        rfl
      refine hgain B hco.B_smooth hco.B_compact hBθ m _
        (localReg_rhs ζ (localReg_V B c w Dw) (localReg_U b e w Dw) f)
        (fun y => ζ y • Dw y + T y) (fun y => ζ y • localReg_V B c w Dw y)
        (fun y => T y + B y (T y) - c y (ζ y • w y)) (h1 ζ hζ)
        ((ih ζ hζ).2.add (hT.mono (Nat.le_succ m))) (fun i => ?_)
        (localReg_cut_mem hζ hsys.V_mem) (ih.rhs hco hζ)
        ((hT.add (hT.mul hco.B_smooth hco.B_compact)).sub
          ((h1 ζ hζ).mul hco.c_smooth hco.c_compact)) (fun y => ?_) fun n x => ?_
      · rw [hent i]
        exact hsys.weak_cut hζ i
      · simp only [localReg_V, smul_add, map_add, map_smul]
        abel
      · rw [localReg_moll, localReg_div_conv (localReg_ker_ker n) (localReg_cut_mem hζ hsys.V_mem)]
        exact hsys.div_cut hζ (localReg_ker_ker n) x
    refine fun ζ hζ => ⟨h1 ζ hζ, ?_⟩
    have h3 : ∀ i, localReg_H (m + 1) (fun y => ζ y • Dw y i) := fun i => by
      have h4 := ((h2 ζ hζ).weak (hsys.weak_cut hζ i) (hD ζ hζ i).memLp (hD ζ hζ i).support).sub
        (h1 _ (hζ.d i))
      simpa only [add_sub_cancel_left] using h4
    have h5 := localReg_H_in h3
    have h6 : (fun y => ∑ j, localReg_in j (ζ y • Dw y j)) = fun y => ζ y • Dw y := by
      ext1 y
      exact localReg_sum_in (ζ y • Dw y)
    rwa [h6] at h5

end ClosedNS.Flat
