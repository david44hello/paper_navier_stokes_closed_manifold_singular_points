-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.LocalReg.Approx

/-!
# Friedrichs' commutator lemma and the Sobolev classes

The commutator of mollification and multiplication by a smooth coefficient gains one
derivative, with a bound that does not depend on the scale. The class `localReg_H m` consists of
the square integrable fields with bounded support whose mollifications are bounded in the norm
of order `m`. It is closed under multiplication by smooth coefficients.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

variable {F F₁ F₂ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-! ## Mollification and derivatives -/

theorem localReg_moll_d (n : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    localReg_d i (localReg_moll n f) = localReg_moll n (localReg_d i f) := by
  rw [localReg_moll, localReg_conv_d (localReg_ker_ker n) hf.continuous.locallyIntegrable]
  exact localReg_conv_weak (localReg_ker_ker n) (localReg_WD_smooth hf i)

theorem localReg_memLp {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc

theorem localReg_moll_N (m n : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    localReg_N m (localReg_moll n f) ≤ localReg_N m f := by
  induction m generalizing f with
  | zero => exact localReg_moll_le n (localReg_memLp hf hc)
  | succ m ih =>
    rw [localReg_N, localReg_N]
    refine add_le_add (localReg_moll_le n (localReg_memLp hf hc)) (Finset.sum_le_sum fun i _ => ?_)
    rw [localReg_moll_d n hf]
    exact ih (localReg_d_smooth hf i) (localReg_d_compact hc i)

theorem localReg_mul_memLp {a : E → F₁ →L[ℝ] F₂} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {f : E → F₁} (hf : MemLp f 2 volume) : MemLp (fun x => a x (f x)) 2 volume := by
  obtain ⟨M, hM⟩ := localReg_bdd ha.continuous hc
  exact (memLp_iff_eLpNorm_of_pos (by norm_num)).2
    ((localReg_mul_norm hM ha.continuous hf.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top))

/-! ## The commutator -/

/-- The commutator of mollification and multiplication by `a`. -/
def localReg_comm (n : ℕ) (a : E → F₁ →L[ℝ] F₂) (f : E → F₁) (x : E) : F₂ :=
  a x (localReg_moll n f x) - localReg_moll n (fun y => a y (f y)) x

theorem localReg_comm_smooth (n : ℕ) {a : E → F₁ →L[ℝ] F₂} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {f : E → F₁} (hf : MemLp f 2 volume) :
    ContDiff ℝ ∞ (localReg_comm n a f) :=
  (ha.clm_apply (localReg_moll_smooth n hf)).sub
    (localReg_moll_smooth n (localReg_mul_memLp ha hc hf))

theorem localReg_comm_d (n : ℕ) {a : E → F₁ →L[ℝ] F₂} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {f : E → F₁} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (i : Fin 3) : localReg_d i (localReg_comm n a f)
      = fun x => localReg_comm n (localReg_d i a) f x + localReg_comm n a (localReg_d i f) x := by
  have hL := localReg_memLp hf hfc
  have hs := localReg_moll_smooth n hL
  have hda := localReg_d_smooth ha i
  have hdf := localReg_d_smooth hf i
  have h1 := localReg_d_sub (ha.clm_apply hs)
    (localReg_moll_smooth n (localReg_mul_memLp ha hc hL)) i
  have h2 := localReg_conv_add (localReg_ker_ker n)
    (hda.clm_apply hf).continuous.locallyIntegrable
    (ha.clm_apply hdf).continuous.locallyIntegrable
  ext1 x
  refine (congrFun h1 x).trans ?_
  rw [localReg_d_mul ha hs, localReg_moll_d n hf, localReg_moll_d n (ha.clm_apply hf),
    localReg_d_mul ha hf]
  simp only [localReg_comm, localReg_moll] at h2 ⊢
  rw [h2]
  beta_reduce
  abel

/-- The commutator with a derivative of the mollifier is an integral with a bounded kernel. -/
theorem localReg_comm_kernel [CompleteSpace F₁] [CompleteSpace F₂] (n : ℕ) (i : Fin 3)
    {a : E → F₁ →L[ℝ] F₂} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {K : ℝ≥0} (hK : LipschitzWith K a) {f : E → F₁}
    (hf : MemLp f 2 volume) (x : E) :
    ‖a x (localReg_conv (localReg_d i (localReg_ker n)) f x)
      - localReg_conv (localReg_d i (localReg_ker n)) (fun y => a y (f y)) x‖ₑ
      ≤ ∫⁻ y, ‖(K : ℝ) * (‖x - y‖ * localReg_d i (localReg_ker n) (x - y))‖ₑ * ‖f y‖ₑ := by
  have hk := (localReg_ker_ker n).d i
  have h1 := localReg_conv_integrable hk (localReg_locInt hf) x
  have h2 := localReg_conv_integrable hk (localReg_locInt (localReg_mul_memLp ha hc hf)) x
  rw [localReg_conv, localReg_conv, ← (a x).integral_comp_comm h1,
    ← integral_sub ((a x).integrable_comp h1) h2]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  have h4 : a x (f y) - a y (f y) = (a x - a y) (f y) := rfl
  rw [map_smul, ← smul_sub, h4, eNorm_smul, eNorm_mul, eNorm_mul,
    mul_comm ‖‖x - y‖‖ₑ, ← mul_assoc, mul_comm ‖(K : ℝ)‖ₑ, mul_assoc, mul_assoc]
  gcongr
  rw [← mul_assoc]
  refine ((a x - a y).le_opENorm (f y)).trans ?_
  gcongr
  have h3 := hK.norm_sub_le x y
  rw [← eNorm_mul]
  refine eNorm_le_iff_norm_le.2 ?_
  rw [norm_mul, norm_norm, NNReal.norm_eq]
  exact h3

/-- The first bound of the commutator: it gains one derivative. -/
theorem localReg_comm_zero [CompleteSpace F₁] [CompleteSpace F₂] {a : E → F₁ →L[ℝ] F₂}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) : ∃ C : ℝ≥0, ∀ n, ∀ f : E → F₁,
      MemLp f 2 volume → localReg_N 1 (localReg_comm n a f) ≤ C * eLpNorm f 2 volume := by
  obtain ⟨M, hM⟩ := localReg_bdd ha.continuous hc
  choose D hD using fun i => localReg_bdd (localReg_d_smooth ha i).continuous
    (localReg_d_compact hc i)
  obtain ⟨K, hK⟩ := ha.lipschitzWith_of_hasCompactSupport hc (by simp)
  choose B hB using localReg_ker_d_bound
  refine ⟨(M + M) + ∑ i, (D i + K * B i), fun n f hf => ?_⟩
  have hs := localReg_moll_smooth n hf
  have haf := localReg_mul_memLp ha hc hf
  have h1 : ∀ {b : E → F₁ →L[ℝ] F₂} {N : ℝ≥0}, ContDiff ℝ ∞ b → (∀ x, ‖b x‖ ≤ N) →
      eLpNorm (fun x => b x (localReg_moll n f x)) 2 (volume : Measure E)
        ≤ N * eLpNorm f 2 volume := fun hb hN =>
    (localReg_mul_norm hN hb.continuous hs.continuous.aestronglyMeasurable).trans
      (by gcongr; exact localReg_moll_le n hf)
  rw [localReg_N, ENNReal.coe_add, add_mul, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · rw [ENNReal.coe_add, add_mul]
    refine (eLpNorm_sub_le (f := fun x => a x (localReg_moll n f x))
      (g := localReg_moll n fun y => a y (f y)) one_le_two).trans (add_le_add (h1 ha hM) ?_)
    exact (localReg_moll_le n haf).trans
      (localReg_mul_norm hM ha.continuous hf.aestronglyMeasurable)
  · have hk := (localReg_ker_ker n).d i
    have h2 : localReg_d i (localReg_comm n a f) = (fun x => localReg_d i a x (localReg_moll n f x))
        + fun x => a x (localReg_conv (localReg_d i (localReg_ker n)) f x)
          - localReg_conv (localReg_d i (localReg_ker n)) (fun y => a y (f y)) x := by
      ext1 x
      refine (congrFun (localReg_d_sub (ha.clm_apply hs) (localReg_moll_smooth n haf) i) x).trans ?_
      rw [localReg_d_mul ha hs]
      simp only [localReg_moll, Pi.add_apply]
      rw [localReg_conv_d (localReg_ker_ker n) (localReg_locInt hf),
        localReg_conv_d (localReg_ker_ker n) (localReg_locInt haf)]
      abel
    rw [localReg_N, h2, ENNReal.coe_add, add_mul]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add (h1 (localReg_d_smooth ha i) (hD i)) ?_)
    refine (localReg_young (k := fun z => (K : ℝ) * (‖z‖ * localReg_d i (localReg_ker n) z))
      (continuous_const.mul (continuous_norm.mul hk.smooth.continuous)) hf.aestronglyMeasurable
      ((ha.clm_apply (localReg_conv_smooth hk (localReg_locInt hf))).sub
        (localReg_conv_smooth hk (localReg_locInt haf))).continuous.aestronglyMeasurable
      (localReg_comm_kernel n i ha hc hK hf)).trans ?_
    gcongr
    have h3 : ∀ z : E, ‖(K : ℝ) * (‖z‖ * localReg_d i (localReg_ker n) z)‖ₑ
        = K * ‖‖z‖ * localReg_d i (localReg_ker n) z‖ₑ := fun z => by
      rw [eNorm_mul]
      congr 1
      simp
    simp only [h3]
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul]
    gcongr
    exact hB i n

/-- Friedrichs' lemma in every order. -/
theorem localReg_comm_N [CompleteSpace F₁] [CompleteSpace F₂] (m : ℕ) {a : E → F₁ →L[ℝ] F₂}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) : ∃ C : ℝ≥0, ∀ n, ∀ f : E → F₁,
      ContDiff ℝ ∞ f → HasCompactSupport f →
      localReg_N (m + 1) (localReg_comm n a f) ≤ C * localReg_N m f := by
  induction m generalizing a with
  | zero =>
    obtain ⟨C, hC⟩ := localReg_comm_zero ha hc
    exact ⟨C, fun n f hf hfc => hC n f (localReg_memLp hf hfc)⟩
  | succ m ih =>
    obtain ⟨C₀, hC₀⟩ := localReg_comm_zero ha hc
    obtain ⟨C, hC⟩ := ih ha hc
    choose D hD using fun i => ih (localReg_d_smooth ha i) (localReg_d_compact hc i)
    refine ⟨C₀ + ∑ i, (D i + C), fun n f hf hfc => ?_⟩
    have hL := localReg_memLp hf hfc
    rw [localReg_N, ENNReal.coe_add, add_mul, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
    · refine (localReg_N_zero_le 1 _).trans ((hC₀ n f hL).trans ?_)
      gcongr
      exact localReg_N_zero_le _ f
    · have hdf := localReg_d_smooth hf i
      have hdc := localReg_d_compact hfc i
      rw [localReg_comm_d n ha hc hf hfc]
      refine (localReg_N_add _ (localReg_comm_smooth n (localReg_d_smooth ha i)
        (localReg_d_compact hc i) hL)
        (localReg_comm_smooth n ha hc (localReg_memLp hdf hdc))).trans ?_
      rw [ENNReal.coe_add, add_mul]
      refine add_le_add ((hD i n f hf hfc).trans ?_) ((hC n _ hdf hdc).trans ?_)
      · gcongr
        exact localReg_N_succ_le m f
      · gcongr
        exact localReg_N_d m f i

end ClosedNS.Flat
