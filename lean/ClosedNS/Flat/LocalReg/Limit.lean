-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.LocalReg.Class

/-!
# A field that belongs to all Sobolev classes is smooth

The mollifications are bounded with all derivatives, by the Sobolev inequality. They converge
with all derivatives at the rate `2⁻ⁿ`, so their limit is smooth.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All iterated partial derivatives up to order `k` are bounded by `C`. -/
def localReg_B : ℕ → (E → F) → ℝ → Prop
  | 0, f, C => ∀ x, ‖f x‖ ≤ C
  | k + 1, f, C => (∀ x, ‖f x‖ ≤ C) ∧ ∀ i, localReg_B k (localReg_d i f) C

theorem localReg_B.zero {k : ℕ} {f : E → F} {C : ℝ} (h : localReg_B k f C) (x : E) :
    ‖f x‖ ≤ C := by
  cases k with
  | zero => exact h x
  | succ k => exact h.1 x

theorem localReg_B.mono {k : ℕ} {f : E → F} {C D : ℝ} (h : localReg_B k f C) (hCD : C ≤ D) :
    localReg_B k f D := by
  induction k generalizing f with
  | zero => exact fun x => (h x).trans hCD
  | succ k ih => exact ⟨fun x => (h.1 x).trans hCD, fun i => ih (h.2 i)⟩

theorem localReg_B.sub {k : ℕ} {f g : E → F} {C D : ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h : localReg_B k f C) (h' : localReg_B k g D) :
    localReg_B k (fun x => f x - g x) (C + D) := by
  induction k generalizing f g with
  | zero => exact fun x => (norm_sub_le _ _).trans (add_le_add (h x) (h' x))
  | succ k ih =>
    refine ⟨fun x => (norm_sub_le _ _).trans (add_le_add (h.1 x) (h'.1 x)), fun i => ?_⟩
    rw [localReg_d_sub hf hg]
    exact ih (localReg_d_smooth hf i) (localReg_d_smooth hg i) (h.2 i) (h'.2 i)

/-- Bounds that hold with every larger constant hold. -/
theorem localReg_B_closed {k : ℕ} {f : E → F} {C : ℝ}
    (h : ∀ δ, 0 < δ → localReg_B k f (C + δ)) : localReg_B k f C := by
  induction k generalizing f with
  | zero => exact fun x => le_of_forall_pos_le_add fun δ hδ => h δ hδ x
  | succ k ih => exact ⟨fun x => le_of_forall_pos_le_add fun δ hδ => (h δ hδ).1 x,
      fun i => ih fun δ hδ => (h δ hδ).2 i⟩

/-- Bounds of the partial derivatives give bounds of the full derivatives. -/
theorem localReg_B_iterated (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : E → F) (C : ℝ), ContDiff ℝ ∞ f →
    localReg_B k f C → ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ K * C := by
  induction k with
  | zero => exact ⟨1, zero_le_one, fun f C _ h x => by
      rw [norm_iteratedFDeriv_zero, one_mul]; exact h x⟩
  | succ k ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    set S : Fin 3 → F →L[ℝ] E →L[ℝ] F := fun i =>
      StrongDual.smulRightL ℝ E F (EuclideanSpace.proj i)
    refine ⟨∑ i, ‖S i‖ * K, by positivity, fun f C hf h x => ?_⟩
    have h1 : fderiv ℝ f = fun y => ∑ i, S i (localReg_d i f y) := by
      ext1 y
      ext1 v
      conv_lhs => rw [← localReg_sum_ee v, map_sum]
      simp [S, localReg_d]
    have hs : ∀ i, ContDiff ℝ ∞ (fun y => S i (localReg_d i f y)) := fun i =>
      (S i).contDiff.comp (localReg_d_smooth hf i)
    rw [← norm_iteratedFDeriv_fderiv, h1, iteratedFDeriv_fun_sum_apply
      (fun i _ => ((hs i).of_le (by exact_mod_cast le_top)).contDiffAt), Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine ((S i).norm_iteratedFDeriv_comp_left (localReg_d_smooth hf i).contDiffAt
      (by exact_mod_cast le_top)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK _ C (localReg_d_smooth hf i) (h.2 i) x) (norm_nonneg _)

/-- The Sobolev inequality for the recursive norm. -/
theorem localReg_B_of_N [FiniteDimensional ℝ F] (k : ℕ) : ∃ K : ℝ≥0, ∀ (f : E → F) (C : ℝ≥0),
    ContDiff ℝ ∞ f → HasCompactSupport f → localReg_N (k + 2) f ≤ C →
      localReg_B k f (K * C) := by
  obtain ⟨K₁, -, h1⟩ := sobE_sup (F := F) 0
  obtain ⟨K₂, h2⟩ := localReg_sobE_le (F := F) 2
  have key : ∀ (k : ℕ) (f : E → F) (C : ℝ≥0), ContDiff ℝ ∞ f → HasCompactSupport f →
      localReg_N (k + 2) f ≤ C → ∀ x, ‖f x‖ ≤ (K₁.toNNReal * K₂ : ℝ≥0) * C := by
    intro k f C hf hc h x
    have h3 : ‖f x‖ₑ ≤ ((K₁.toNNReal * K₂ * C : ℝ≥0) : ℝ≥0∞) := by
      have h4 : ‖f x‖ₑ ≤ ‖iteratedFDeriv ℝ 0 f x‖ₑ :=
        eNorm_le_iff_norm_le.2 norm_iteratedFDeriv_zero.ge
      refine (h4.trans (h1 f hf hc x)).trans ?_
      rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc]
      gcongr
      · exact le_rfl
      · refine (h2 f hf).trans ?_
        gcongr
        exact (localReg_N_mono (by omega) f).trans h
    have h5 : ‖f x‖₊ ≤ K₁.toNNReal * K₂ * C := by exact_mod_cast h3
    exact_mod_cast h5
  refine ⟨K₁.toNNReal * K₂, ?_⟩
  induction k with
  | zero => exact fun f C hf hc h => key 0 f C hf hc h
  | succ k ih => exact fun f C hf hc h => ⟨key (k + 1) f C hf hc h, fun i =>
      ih _ C (localReg_d_smooth hf i) (localReg_d_compact hc i)
        ((localReg_N_d (k + 2) f i).trans h)⟩

/-- Mollification of a smooth field at scale `2⁻ⁿ` changes it by at most a multiple of `2⁻ⁿ`. -/
theorem localReg_B_moll [CompleteSpace F] (k n : ℕ) {f : E → F} {C : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : localReg_B (k + 1) f C) :
    localReg_B k (fun x => localReg_moll n f x - f x) (3 * C * localReg_eps n) := by
  have h0 : ∀ g : E → F, ContDiff ℝ ∞ g → (∀ i x, ‖localReg_d i g x‖ ≤ C) → ∀ x,
      ‖localReg_moll n g x - g x‖ ≤ 3 * C * localReg_eps n := by
    intro g hg hgC x
    have hC : 0 ≤ C := (norm_nonneg _).trans (hgC 0 0)
    have h1 : ∀ y, ‖fderiv ℝ g y‖ ≤ 3 * C := fun y => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      conv_lhs => rw [← localReg_sum_ee v, map_sum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖fderiv ℝ g y (v i • ee i)‖ ≤ ∑ _i : Fin 3, ‖v‖ * C := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [map_smul, norm_smul]
            exact mul_le_mul (PiLp.norm_apply_le v i) (hgC i y) (norm_nonneg _) (norm_nonneg _)
        _ = 3 * C * ‖v‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    refine localReg_moll_near n hg.continuous.locallyIntegrable fun y hy => ?_
    have h2 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      (fun y _ => bridge_smooth_diff hg y) (fun y _ => h1 y) convex_univ (mem_univ x) (mem_univ y)
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rwa [norm_sub_rev]
  induction k generalizing f with
  | zero => exact h0 f hf fun i => h.2 i
  | succ k ih =>
    refine ⟨h0 f hf fun i => (h.2 i).zero, fun i => ?_⟩
    have hs : ContDiff ℝ ∞ (localReg_moll n f) :=
      localReg_conv_smooth (localReg_ker_ker n) hf.continuous.locallyIntegrable
    rw [localReg_d_sub hs hf, localReg_moll_d n hf]
    exact ih (localReg_d_smooth hf i) (h.2 i)

/-- The mollifications of a field in all classes are a Cauchy sequence with all derivatives. -/
theorem localReg_B_cauchy [FiniteDimensional ℝ F] {z : E → F} (hz : ∀ m, localReg_H m z) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n p, localReg_B k (fun x => localReg_moll n z x - localReg_moll p z x)
      (C * (localReg_eps n + localReg_eps p)) := by
  have := FiniteDimensional.completeSpace ℝ F
  have hL := (hz 0).memLp
  have hR := (hz 0).support
  obtain ⟨D, hD⟩ := (hz (k + 1 + 2)).bound
  obtain ⟨K, hK⟩ := localReg_B_of_N (F := F) (k + 1)
  obtain ⟨K', hK'⟩ := localReg_B_of_N (F := F) k
  have h1 : ∀ q, localReg_B (k + 1) (localReg_moll q z) (K * D) := fun q =>
    hK _ D (localReg_moll_smooth q hL) (localReg_moll_compact q hR) (hD q)
  refine ⟨3 * (K * D), by positivity, fun n p => localReg_B_closed fun δ hδ => ?_⟩
  -- the mollifications of `moll q z` converge to those of `z` with all derivatives
  have h2 : ∀ n, ∀ᶠ q in atTop, localReg_B k (fun x => localReg_moll n (localReg_moll q z) x
      - localReg_moll n z x) (δ / 2) := fun n => by
    obtain ⟨B, hB⟩ := localReg_conv_N (F := F) (k + 2) (localReg_ker_ker n)
    set η : ℝ≥0 := (δ / 2 / (K' + 1)).toNNReal
    have hη : 0 < η := Real.toNNReal_pos.2 (by positivity)
    have h3 : Tendsto (fun q => B * eLpNorm (fun x => localReg_moll q z x - z x) 2
        (volume : Measure E)) atTop (𝓝 (B * 0)) :=
      ENNReal.Tendsto.const_mul (localReg_moll_tendsto hL) (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h3
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 h3) η (by exact_mod_cast hη)] with q hq
    have hqL := localReg_moll_memLp q hL
    have h4 : (fun x => localReg_moll n (localReg_moll q z) x - localReg_moll n z x)
        = localReg_moll n (fun x => localReg_moll q z x - z x) := (localReg_moll_sub n hqL hL).symm
    rw [h4]
    refine (hK' _ η (localReg_moll_smooth n (hqL.sub hL)) (localReg_moll_compact n ?_)
      ((hB _ (hqL.sub hL)).trans hq)).mono ?_
    · obtain ⟨R, hR⟩ := hR
      exact ⟨R + 1, fun x hx => by
        rw [Pi.sub_apply, localReg_moll_support q hR hx, hR x (by linarith), sub_zero]⟩
    · rw [Real.coe_toNNReal _ (by positivity)]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [K'.2]
  obtain ⟨q, hq1, hq2⟩ := ((h2 n).and (h2 p)).exists
  have hs := localReg_moll_smooth q hL
  have hqL := localReg_moll_memLp q hL
  have e1 := fun n => localReg_moll_smooth n hqL
  have e2 := fun n => localReg_moll_smooth n hL
  have h5 := (localReg_B_moll k n hs (h1 q)).sub ((e1 n).sub hs) ((e1 p).sub hs)
    (localReg_B_moll k p hs (h1 q))
  have h6 := (h5.sub (((e1 n).sub hs).sub ((e1 p).sub hs)) ((e1 n).sub (e2 n)) hq1).sub
    ((((e1 n).sub hs).sub ((e1 p).sub hs)).sub ((e1 n).sub (e2 n)))
    ((e2 p).sub (e1 p)) (D := δ / 2) ?_
  · have h7 : (fun x => localReg_moll n z x - localReg_moll p z x) = fun x =>
        localReg_moll n (localReg_moll q z) x - localReg_moll q z x
          - (localReg_moll p (localReg_moll q z) x - localReg_moll q z x)
          - (localReg_moll n (localReg_moll q z) x - localReg_moll n z x)
          - (localReg_moll p z x - localReg_moll p (localReg_moll q z) x) := by
      ext1 x
      abel
    rw [h7]
    exact h6.mono (le_of_eq (by ring))
  · have h8 : localReg_B k (fun _ : E => (0 : F)) 0 := by
      have h9 : ∀ k, localReg_B k (fun _ : E => (0 : F)) 0 := fun k => by
        induction k with
        | zero => exact fun x => by simp
        | succ k ih =>
          refine ⟨fun x => by simp, fun i => ?_⟩
          have : localReg_d i (fun _ : E => (0 : F)) = fun _ => 0 := by
            ext1 x
            simp [localReg_d]
          rw [this]
          exact ih
      exact h9 k
    have h9 := h8.sub contDiff_const ((e1 p).sub (e2 p)) hq2
    simpa using h9

/-- A field that belongs to all classes is equal to a smooth field almost everywhere. -/
theorem localReg_smooth_of_H [FiniteDimensional ℝ F] {z : E → F} (hz : ∀ m, localReg_H m z) :
    ∃ v : E → F, ContDiff ℝ ∞ v ∧ z =ᵐ[volume] v := by
  have := FiniteDimensional.completeSpace ℝ F
  have hL := (hz 0).memLp
  choose C hC0 hC using localReg_B_cauchy hz
  choose K hK0 hK using fun k => localReg_B_iterated (F := F) k
  set g : ℕ → E → F := fun j x => localReg_moll (j + 1) z x - localReg_moll j z x
  have hg : ∀ j, ContDiff ℝ ∞ (g j) := fun j =>
    (localReg_moll_smooth _ hL).sub (localReg_moll_smooth _ hL)
  have hsum : Summable localReg_eps := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1 : ∀ (k j : ℕ) (x : E), ‖iteratedFDeriv ℝ k (g j) x‖
      ≤ K k * (C k * (localReg_eps (j + 1) + localReg_eps j)) := fun k j x =>
    hK k _ _ (hg j) (hC k (j + 1) j) x
  have hv : ∀ k, Summable fun j => K k * (C k * (localReg_eps (j + 1) + localReg_eps j)) :=
    fun k => ((((summable_nat_add_iff 1).2 hsum).add hsum).mul_left _).mul_left _
  have h2 : ContDiff ℝ ∞ fun x => ∑' j, g j x :=
    contDiff_tsum hg (fun k _ => hv k) fun k j x _ => h1 k j x
  refine ⟨fun x => localReg_moll 0 z x + ∑' j, g j x, (localReg_moll_smooth 0 hL).add h2, ?_⟩
  have h3 : ∀ x, Tendsto (fun n => localReg_moll n z x) atTop
      (𝓝 (localReg_moll 0 z x + ∑' j, g j x)) := fun x => by
    have h4 : Summable fun j => g j x := by
      refine Summable.of_norm_bounded (hv 0) fun j => ?_
      have := h1 0 j x
      rwa [norm_iteratedFDeriv_zero] at this
    have h5 := h4.hasSum.tendsto_sum_nat.const_add (localReg_moll 0 z x)
    refine h5.congr fun n => ?_
    rw [Finset.sum_range_sub (fun j => localReg_moll j z x)]
    abel
  have h6 : TendstoInMeasure volume (fun n => localReg_moll n z) atTop z :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (localReg_moll_tendsto hL)
  obtain ⟨ns, hns, h7⟩ := h6.exists_seq_tendsto_ae
  filter_upwards [h7] with x hx
  exact tendsto_nhds_unique hx ((h3 x).comp hns.tendsto_atTop)

end ClosedNS.Flat
