-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Elliptic.Coeff

/-!
# Weak derivatives and limits in the space of square integrable functions

Completeness, convergence of pairings, the weak gradient of a limit of smooth fields, and the
expression whose integral against a test field is zero.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS.Flat

section Limits

variable {X : Type*} [NormedAddCommGroup X] {μ : Measure E}

/-- A Cauchy sequence in the square integral norm converges. -/
theorem elliptic_complete [CompleteSpace X] {f : ℕ → E → X} (hf : ∀ n, MemLp (f n) 2 μ)
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, eLpNorm (f m - f n) 2 μ < ε) :
    ∃ g, MemLp g 2 μ ∧ Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0) := by
  have h1 : CauchySeq fun n => (hf n).toLp (f n) := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Lp.edist_toLp_toLp]
    exact hN m hm n hn
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete h1
  refine ⟨g, Lp.memLp g, ?_⟩
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g (Lp.memLp g)).1 ?_
  rwa [Lp.toLp_coeFn]

variable [InnerProductSpace ℝ X]

theorem elliptic_integrable_inner {f h : E → X} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    Integrable (fun y => inner ℝ (f y) (h y)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hh.toLp h)).congr ?_
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with y h1 h2
  rw [h1, h2]

theorem elliptic_inner_toLp {f h : E → X} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    inner ℝ (hf.toLp f) (hh.toLp h) = ∫ y, inner ℝ (f y) (h y) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with y h1 h2
  rw [h1, h2]

/-- Pairings with a square integrable function pass to the limit. -/
theorem elliptic_tendsto_inner {f : ℕ → E → X} (hf : ∀ n, MemLp (f n) 2 μ) {g h : E → X}
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hl : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, inner ℝ (f n y) (h y) ∂μ) atTop (𝓝 (∫ y, inner ℝ (g y) (h y) ∂μ)) := by
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 hl
  have h2 := h1.inner (tendsto_const_nhds (x := hh.toLp h)) (𝕜 := ℝ)
  simpa only [elliptic_inner_toLp] using h2

end Limits

section Weak

variable {W : Set E}

/-- `Dw` is the weak gradient of `w` in `W`. -/
def elliptic_Weak (W : Set E) (w : E → E) (Dw : E → G) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W → ∀ i,
    ∫ y in W, (fderiv ℝ ψ y (ee i)) • w y = - ∫ y in W, ψ y • Dw y i

/-- The integral of a partial derivative of a test field is zero. -/
theorem elliptic_integral_pd {P : E → E} (hP : ContDiff ℝ ∞ P) (hc : HasCompactSupport P)
    (i : Fin 3) : ∫ y, fderiv ℝ P y (ee i) = 0 := by
  refine ext_inner_right ℝ fun v => ?_
  have h1 := flow_parts hP hc (contDiff_const (c := v)) i
  have h2 : Integrable (fun y => fderiv ℝ P y (ee i)) volume :=
    (flow_smooth_partial hP i).continuous.integrable_of_hasCompactSupport
      (flow_compact_partial hc i)
  simp only [fderiv_fun_const, _root_.zero_apply, inner_zero_right, integral_zero,
    real_inner_comm v] at h1
  rw [inner_zero_left, real_inner_comm, ← integral_inner h2]
  linarith

/-- The gradient of a field that is smooth on an open set is its weak gradient. -/
theorem elliptic_weak_smooth (hW : IsOpen W) {v : E → E} (hv : ContDiffOn ℝ ∞ v W) :
    elliptic_Weak W v (grad v) := by
  intro ψ hψ hc hs i
  obtain ⟨hP, hPs⟩ := levelChart_mul_mem (K := tsupport ψ) hW hs
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip hv (g := ψ) ⟨hψ, subset_rfl⟩
  set P : E → E := fun y => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip (v y) (ψ y)
    with hPdef
  have hPc : HasCompactSupport P := hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hPs
  have h0 := elliptic_integral_pd hP hPc i
  obtain ⟨h1, h1s⟩ := levelChart_mul_mem (K := tsupport ψ) hW hs
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip hv (levelChart_pd_mem
      (f := ψ) ⟨hψ, subset_rfl⟩ i)
  have hvd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ v y (ee i)) W :=
    (levelChart_fderiv_smooth hW hv).clm_apply contDiffOn_const
  obtain ⟨h2, h2s⟩ := levelChart_mul_mem (K := tsupport ψ) hW hs
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip hvd (g := ψ) ⟨hψ, subset_rfl⟩
  have hi : ∀ {F : E → E}, ContDiff ℝ ∞ F → tsupport F ⊆ tsupport ψ → Integrable F volume :=
    fun hF hFs => hF.continuous.integrable_of_hasCompactSupport
      (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hFs)
  have h3 : ∀ y, fderiv ℝ P y (ee i) = fderiv ℝ ψ y (ee i) • v y + ψ y • fderiv ℝ v y (ee i) := by
    intro y
    by_cases hy : y ∈ W
    · have h4 : P = fun y => ψ y • v y := rfl
      rw [h4, fderiv_fun_smul (hψ.differentiable (by simp) y)
        ((hv.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp))]
      simp [add_comm]
    · have h5 : y ∉ tsupport ψ := fun h => hy (hs h)
      have h6 : fderiv ℝ P y = 0 := by
        by_contra h7
        exact h5 (hPs (tsupport_fderiv_subset ℝ (subset_tsupport _ h7)))
      have h8 : fderiv ℝ ψ y = 0 := by
        by_contra h7
        exact h5 (tsupport_fderiv_subset ℝ (subset_tsupport _ h7))
      rw [h6, h8, image_eq_zero_of_notMem_tsupport h5]
      simp
  simp only [h3] at h0
  rw [integral_add (f := fun y => fderiv ℝ ψ y (ee i) • v y)
    (g := fun y => ψ y • fderiv ℝ v y (ee i)) (hi h1 h1s) (hi h2 h2s)] at h0
  have h9 : ∀ {F : E → E}, tsupport F ⊆ tsupport ψ → ∫ y in W, F y = ∫ y, F y := fun hF =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => hy (hs (hF h))
  have e1 : ∫ y in W, fderiv ℝ ψ y (ee i) • v y = ∫ y, fderiv ℝ ψ y (ee i) • v y := h9 h1s
  have e2 : ∫ y in W, ψ y • grad v y i = ∫ y, ψ y • fderiv ℝ v y (ee i) := h9 h2s
  rw [e1, e2]
  exact eq_neg_of_add_eq_zero_left h0

theorem elliptic_memLp_test {X : Type*} [NormedAddCommGroup X] {h : E → X} (hh : Continuous h)
    (hc : HasCompactSupport h) : MemLp h 2 (volume.restrict W) :=
  (hh.memLp_of_hasCompactSupport hc).restrict W

theorem elliptic_memLp_coord {w : E → G} (hw : MemLp w 2 (volume.restrict W)) (i : Fin 3) :
    MemLp (fun y => w y i) 2 (volume.restrict W) :=
  (PiLp.proj 2 (fun _ : Fin 3 => E) i : G →L[ℝ] E).comp_memLp' hw

/-- The weak gradient, tested with a constant vector. -/
theorem elliptic_weak_iff {w : E → E} {Dw : E → G} (hw : MemLp w 2 (volume.restrict W))
    (hD : MemLp Dw 2 (volume.restrict W)) : elliptic_Weak W w Dw ↔
      ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W → ∀ i, ∀ v : E,
        ∫ y in W, inner ℝ (w y) (fderiv ℝ ψ y (ee i) • v)
          = - ∫ y in W, inner ℝ (Dw y i) (ψ y • v) := by
  have key : ∀ {η : E → ℝ} {u : E → E}, Continuous η → HasCompactSupport η →
      MemLp u 2 (volume.restrict W) → ∀ v : E,
        inner ℝ (∫ y in W, η y • u y) v = ∫ y in W, inner ℝ (u y) (η y • v) := by
    intro η u hη hηc hu v
    have h1 : Integrable (fun y => η y • u y) (volume.restrict W) :=
      memLp_one_iff_integrable.1 ((elliptic_memLp_test hη hηc).smul hu)
    rw [real_inner_comm, ← integral_inner h1]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [real_inner_smul_right, real_inner_comm v]
  have hc : ∀ {ψ : E → ℝ}, ContDiff ℝ ∞ ψ → ∀ i, Continuous fun y => fderiv ℝ ψ y (ee i) :=
    fun hψ i => (levelChart_pd_smooth i hψ).continuous
  constructor
  · intro h ψ hψ hψc hs i v
    rw [← key (hc hψ i) (hψc.fderiv_apply (𝕜 := ℝ) (ee i)) hw v, h ψ hψ hψc hs i, inner_neg_left,
      key hψ.continuous hψc (elliptic_memLp_coord hD i) v]
  · intro h ψ hψ hψc hs i
    refine ext_inner_right ℝ fun v => ?_
    rw [key (hc hψ i) (hψc.fderiv_apply (𝕜 := ℝ) (ee i)) hw v, h ψ hψ hψc hs i v, inner_neg_left,
      key hψ.continuous hψc (elliptic_memLp_coord hD i) v]

/-- The weak gradient passes to limits. -/
theorem elliptic_weak_limit {f : ℕ → E → E} {F : ℕ → E → G} {w : E → E} {Dw : E → G}
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict W)) (hF : ∀ n, MemLp (F n) 2 (volume.restrict W))
    (hw : MemLp w 2 (volume.restrict W)) (hD : MemLp Dw 2 (volume.restrict W))
    (h1 : Tendsto (fun n => eLpNorm (f n - w) 2 (volume.restrict W)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (F n - Dw) 2 (volume.restrict W)) atTop (𝓝 0))
    (h : ∀ n, elliptic_Weak W (f n) (F n)) : elliptic_Weak W w Dw := by
  refine (elliptic_weak_iff hw hD).2 fun ψ hψ hψc hs i v => ?_
  have h3 : MemLp (fun y => fderiv ℝ ψ y (ee i) • v) 2 (volume.restrict W) :=
    elliptic_memLp_test ((levelChart_pd_smooth i hψ).continuous.smul continuous_const)
      ((hψc.fderiv_apply (𝕜 := ℝ) (ee i)).smul_right (f' := fun _ => v))
  set T : E → G := fun y => WithLp.toLp 2 (Pi.single i (ψ y • v)) with hT
  have hTc : Continuous T := (PiLp.continuous_toLp 2 _).comp
    ((continuous_single i).comp (hψ.continuous.smul continuous_const))
  have h4 : MemLp T 2 (volume.restrict W) := elliptic_memLp_test hTc
    (hψc.mono fun y hy h0 => hy (by simp [hT, h0]))
  have h5 : ∀ (g : G) y, inner ℝ g (T y) = inner ℝ (g i) (ψ y • v) := by
    intro g y
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [hT]
    · intro j _ hj
      simp [hT, hj]
    · simp
  have h6 := elliptic_tendsto_inner hf hw h3 h1
  have h7 := (elliptic_tendsto_inner hF hD h4 h2).neg
  simp only [h5] at h7
  refine tendsto_nhds_unique h6 (h7.congr fun n => ?_)
  exact ((elliptic_weak_iff (hf n) (hF n)).1 (h n) ψ hψ hψc hs i v).symm

/-- The weak gradient, one coordinate at a time. -/
theorem elliptic_weak_coord {w : E → E} {Dw : E → G} (hw : MemLp w 2 (volume.restrict W))
    (hD : MemLp Dw 2 (volume.restrict W)) (h : elliptic_Weak W w Dw) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ W) (i j : Fin 3) :
    ∫ y in W, Dw y i j * ψ y = - ∫ y in W, w y j * fderiv ℝ ψ y (ee i) := by
  have h1 := (elliptic_weak_iff hw hD).1 h ψ hψ hc hs i (ee j)
  have h2 : ∀ (u : E) (r : ℝ), inner ℝ u (r • ee j) = u j * r := fun u r => by
    rw [real_inner_smul_right, ee, EuclideanSpace.inner_single_right]
    simp [mul_comm]
  simp only [h2] at h1
  linarith

/-- The part of the Dirichlet form that is not in the form of curl and divergence has integral
zero against a test field. -/
theorem elliptic_N_integral {w : E → E} {Dw : E → G} (hw : MemLp w 2 (volume.restrict W))
    (hD : MemLp Dw 2 (volume.restrict W)) (h : elliptic_Weak W w Dw) {ψ : E → E}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ W) :
    Integrable (fun y => elliptic_N (Dw y) (grad ψ y)) (volume.restrict W) ∧
      ∫ y in W, elliptic_N (Dw y) (grad ψ y) = 0 := by
  -- the second derivatives of the coordinates commute
  set η : Fin 3 → Fin 3 → E → ℝ := fun j i y => fderiv ℝ ψ y (ee j) i with hη
  have hηe : ∀ j i, η j i = fun y => (EuclideanSpace.proj i : E →L[ℝ] ℝ) (levelChart_pd j ψ y) :=
    fun j i => rfl
  have hηs : ∀ j i, ContDiff ℝ ∞ (η j i) := fun j i =>
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp (levelChart_pd_smooth j hψ)
  have hηt : ∀ j i, tsupport (η j i) ⊆ tsupport ψ := by
    intro j i
    have h1 : tsupport (η j i) ⊆ tsupport (levelChart_pd j ψ) := by
      refine closure_mono fun y hy h0 => hy ?_
      simp only [hηe, h0, map_zero]
    exact h1.trans (levelChart_pd_tsupport j ψ)
  have hηc : ∀ j i, HasCompactSupport (η j i) := fun j i =>
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (hηt j i)
  have hcomm : ∀ i j y, fderiv ℝ (η j i) y (ee i) = fderiv ℝ (η i i) y (ee j) := by
    intro i j y
    have h1 : ∀ k l, fderiv ℝ (η k i) y (ee l) = fderiv ℝ (fderiv ℝ ψ) y (ee l) (ee k) i := by
      intro k l
      have hd : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) y) y :=
        (((hψ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y).hasFDerivAt
      have h2 := (((EuclideanSpace.proj i : E →L[ℝ] ℝ) ∘L
        ContinuousLinearMap.apply ℝ E (ee k)).hasFDerivAt.comp y hd).fderiv
      change fderiv ℝ (η k i) y = _ at h2
      rw [h2]
      rfl
    rw [h1, h1, (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (ee i) (ee j)]
  have hint : ∀ i j k l, Integrable (fun y => Dw y i j * η k l y) (volume.restrict W) := by
    intro i j k l
    have h1 : MemLp (fun y => Dw y i j) 2 (volume.restrict W) :=
      (EuclideanSpace.proj j : E →L[ℝ] ℝ).comp_memLp' (elliptic_memLp_coord hD i)
    have h2 := elliptic_integrable_inner h1
      (elliptic_memLp_test (W := W) (hηs k l).continuous (hηc k l))
    refine h2.congr (ae_of_all _ fun y => ?_)
    simp [mul_comm]
  have hint2 : ∀ i j, Integrable (fun y => Dw y i j * η j i y - Dw y j j * η i i y)
      (volume.restrict W) := fun i j => (hint i j j i).sub (hint j j i i)
  have h3 : ∀ y, elliptic_N (Dw y) (grad ψ y)
      = ∑ i, ∑ j, (Dw y i j * η j i y - Dw y j j * η i i y) := fun y => elliptic_N_eq _ _
  simp only [h3]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint2 i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint2 i j]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint2 i j]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_sub (hint i j j i) (hint j j i i),
    elliptic_weak_coord hw hD h (hηs j i) (hηc j i) ((hηt j i).trans hs) i j,
    elliptic_weak_coord hw hD h (hηs i i) (hηc i i) ((hηt i i).trans hs) j j]
  simp only [hcomm i j, sub_self]

end Weak

section Tools

variable {X : Type*} [NormedAddCommGroup X] {μ : Measure E} {W K : Set E}

theorem elliptic_eLpNorm_sq {f : E → X} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero hf
  simpa using h

/-- A continuous function on an open set that vanishes off a compact part is integrable. -/
theorem elliptic_int_on {f : E → ℝ} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hf : ContinuousOn f W) (h0 : ∀ y ∈ W, y ∉ K → f y = 0) : IntegrableOn f W :=
  ((hf.mono hKW).integrableOn_compact hK).of_forall_sdiff_eq_zero hW.measurableSet
    fun y hy => h0 y hy.1 hy.2

theorem elliptic_integral_four {a b c d : E → ℝ} (ha : IntegrableOn a W) (hb : IntegrableOn b W)
    (hc : IntegrableOn c W) (hd : IntegrableOn d W) :
    ∫ y in W, (((a y + b y) + c y) + d y)
      = (∫ y in W, a y) + (∫ y in W, b y) + (∫ y in W, c y) + ∫ y in W, d y := by
  have h1 : IntegrableOn (fun y => a y + b y) W := ha.add hb
  have h2 : IntegrableOn (fun y => (a y + b y) + c y) W := h1.add hc
  rw [integral_add h2 hd, integral_add h1 hc, integral_add ha hb]

theorem elliptic_grad_zero {ψ : E → E} {y : E} (hy : y ∉ tsupport ψ) : fderiv ℝ ψ y = 0 := by
  by_contra h
  exact hy (tsupport_fderiv_subset ℝ (subset_tsupport _ h))

theorem elliptic_grad_mem {ψ : E → E} (hψ : ContDiff ℝ ∞ ψ) :
    grad ψ ∈ levelChart_T (tsupport ψ) G := by
  refine ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => E)).symm.contDiff.comp
    (contDiff_pi.2 fun i => levelChart_pd_smooth i hψ), ?_⟩
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport ψ)
  by_contra h
  refine hy ?_
  simp only [grad, elliptic_grad_zero h, _root_.zero_apply]
  rfl

/-- A smooth family of operators applied to a test function is square integrable. -/
theorem elliptic_memLp_mul {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {T : E → X →L[ℝ] Y} (hT : ContDiffOn ℝ ∞ T W) {g : E → X} (hg : g ∈ levelChart_T K X) :
    MemLp (fun y => T y (g y)) 2 (volume.restrict W) := by
  obtain ⟨h1, h2⟩ := levelChart_mul_mem hW hKW (ContinuousLinearMap.id ℝ (X →L[ℝ] Y)) hT hg
  exact elliptic_memLp_test h1.continuous (hK.of_isClosed_subset (isClosed_tsupport _) h2)

end Tools

end ClosedNS.Flat
