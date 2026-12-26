-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Joint.Field

/-!
# The derivatives in time and in space commute

For a function that is smooth in time and space, time zero included, the one-sided derivative in
time of the differential in space is the differential in space of the derivative in time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

/-- The mixed derivatives on `[0, T)` times an open set of the Euclidean space. -/
theorem joint_flat_mixed {T t : ℝ} {F : ℝ × E → ℝ} {V : Set E} (hV : IsOpen V) {y₀ : E}
    (hy₀ : y₀ ∈ V) (hF : ContDiffOn ℝ ∞ F (Ico 0 T ×ˢ V)) (ht : t ∈ Ico 0 T) (w : E) :
    HasDerivWithinAt (fun s => fderiv ℝ (fun y => F (s, y)) y₀ w)
      (fderiv ℝ (fun y => derivWithin (fun s => F (s, y)) (Ico 0 T) t) y₀ w) (Ico 0 T) t := by
  set S := Ico 0 T ×ˢ V with hSdef
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod hV.uniqueDiffOn
  have h1 : ∀ s ∈ Ico 0 T, ∀ y ∈ V, HasFDerivWithinAt F (fderivWithin ℝ F S (s, y)) S (s, y) :=
    fun s hs y hy => ((hF (s, y) ⟨hs, hy⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hpr : ∀ (s : ℝ) (y : E), HasFDerivAt (fun y : E => (s, y))
      (ContinuousLinearMap.inr ℝ ℝ E) y := fun s y => hasFDerivAt_prodMk_right s y
  have hpl : ∀ (s : ℝ) (y : E), HasDerivWithinAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : E))
      (Ico 0 T) s := fun s y =>
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s y)).hasDerivWithinAt
  have a1 : ∀ s ∈ Ico 0 T, fderiv ℝ (fun y => F (s, y)) y₀ w
      = fderivWithin ℝ F S (s, y₀) (0, w) := by
    intro s hs
    have h := ((h1 s hs y₀ hy₀).comp (t := S) (s := V) (f := fun y : E => (s, y)) y₀
      (hpr s y₀).hasFDerivWithinAt fun y hy => ⟨hs, hy⟩).hasFDerivAt (hV.mem_nhds hy₀)
    have h' : HasFDerivAt (fun y => F (s, y))
      ((fderivWithin ℝ F S (s, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y₀ := h
    rw [h'.fderiv]
    simp
  have a2 : ∀ y ∈ V, derivWithin (fun s => F (s, y)) (Ico 0 T) t
      = fderivWithin ℝ F S (t, y) (1, 0) := by
    intro y hy
    have h : HasDerivWithinAt (fun s => F (s, y)) (fderivWithin ℝ F S (t, y) (1, 0))
        (Ico 0 T) t :=
      (h1 t ht y hy).comp_hasDerivWithinAt (f := fun s : ℝ => (s, y)) t (hpl t y)
        fun s hs => ⟨hs, hy⟩
    exact h.derivWithin (uniqueDiffOn_Ico 0 T t ht)
  have h2 : ContDiffOn ℝ ∞ (fderivWithin ℝ F S) S := hF.fderivWithin hS (by simp)
  have hD : HasFDerivWithinAt (fderivWithin ℝ F S)
      (fderivWithin ℝ (fderivWithin ℝ F S) S (t, y₀)) S (t, y₀) :=
    ((h2 (t, y₀) ⟨ht, hy₀⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have b1 : HasDerivWithinAt (fun s => fderivWithin ℝ F S (s, y₀))
      (fderivWithin ℝ (fderivWithin ℝ F S) S (t, y₀) (1, 0)) (Ico 0 T) t :=
    hD.comp_hasDerivWithinAt (f := fun s : ℝ => (s, y₀)) t (hpl t y₀) fun s hs => ⟨hs, hy₀⟩
  have b2 : HasFDerivAt (fun y => fderivWithin ℝ F S (t, y))
      ((fderivWithin ℝ (fderivWithin ℝ F S) S (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y₀ :=
    (hD.comp (t := S) (s := V) (f := fun y : E => (t, y)) y₀ (hpr t y₀).hasFDerivWithinAt
      fun y hy => ⟨ht, hy⟩).hasFDerivAt (hV.mem_nhds hy₀)
  have hT : (0 : ℝ) < T := ht.1.trans_lt ht.2
  have hsymm : IsSymmSndFDerivWithinAt ℝ F S (t, y₀) := by
    refine (hF (t, y₀) ⟨ht, hy₀⟩).isSymmSndFDerivWithinAt ?_ hS ?_ ⟨ht, hy₀⟩
    · simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top
    · rw [hSdef, interior_prod_eq, interior_Ico, hV.interior_eq, closure_prod_eq,
        closure_Ioo hT.ne]
      exact ⟨⟨ht.1, ht.2.le⟩, subset_closure hy₀⟩
  have b3 : fderiv ℝ (fun y => derivWithin (fun s => F (s, y)) (Ico 0 T) t) y₀ w
      = fderivWithin ℝ (fderivWithin ℝ F S) S (t, y₀) (1, 0) (0, w) := by
    have h3 : (fun y => derivWithin (fun s => F (s, y)) (Ico 0 T) t)
        =ᶠ[𝓝 y₀] fun y => fderivWithin ℝ F S (t, y) (1, 0) := by
      filter_upwards [hV.mem_nhds hy₀] with y hy using a2 y hy
    have h4 := b2.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) y₀)
    rw [h3.fderiv_eq, h4.fderiv, hsymm.eq]
    simp
  rw [b3]
  have b4 := b1.clm_apply (hasDerivWithinAt_const t (Ico 0 T) ((0 : ℝ), w))
  simp only [map_zero, add_zero] at b4
  exact b4.congr (fun s hs => a1 s hs) (a1 t ht)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {T t : ℝ} {p : ℝ → M → ℝ}

/-- The differential of a function at a point, read in the chart at this point. -/
theorem joint_mvfderiv_chart {f : M → ℝ} {x : M} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (v : TangentSpace (𝓡 3) x) : mvfderiv (𝓡 3) f x v
      = fderiv ℝ (fun y => f ((extChartAt (𝓡 3) x).symm y)) (extChartAt (𝓡 3) x x) (v : E) := by
  rw [mvfderiv, hf.mfderiv_abuse]
  simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

/-- The one-sided derivative in time of the differential in space is the differential of the
derivative in time. -/
theorem joint_mixed [IsManifold (𝓡 3) ∞ M] {x : M}
    (hp : ∀ᶠ y in 𝓝 x, ∀ s ∈ Ico 0 T, joint_FunAt (Ico 0 T) p (s, y)) (ht : t ∈ Ico 0 T)
    (hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => derivWithin (fun s => p s y) (Ico 0 T) t) x)
    (v : TangentSpace (𝓡 3) x) :
    HasDerivWithinAt (fun s => mvfderiv (𝓡 3) (p s) x v)
      (mvfderiv (𝓡 3) (fun y => derivWithin (fun s => p s y) (Ico 0 T) t) x v) (Ico 0 T) t := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hp
  set φ := extChartAt (𝓡 3) x with hφ
  have hV : IsOpen (φ.target ∩ φ.symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hUo
  have hx : φ x ∈ φ.target ∩ φ.symm ⁻¹' U :=
    ⟨mem_extChartAt_target x, by rw [mem_preimage, hφ, extChartAt_to_inv]; exact hxU⟩
  have hF : ContDiffOn ℝ ∞ (fun w : ℝ × E => p w.1 (φ.symm w.2))
      (Ico 0 T ×ˢ (φ.target ∩ φ.symm ⁻¹' U)) := by
    intro w hw
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun w : ℝ × E => (w.1, φ.symm w.2)) (Ico 0 T ×ˢ (φ.target ∩ φ.symm ⁻¹' U)) w := by
      refine ContMDiffWithinAt.prodMk (contDiff_fst.contMDiff w).contMDiffWithinAt ?_
      exact ContMDiffWithinAt.comp (I' := 𝓘(ℝ, E)) w
        (contMDiffOn_extChartAt_symm x w.2 hw.2.1)
        (contDiff_snd.contMDiff w).contMDiffWithinAt fun y hy => hy.2.1
    exact (ContMDiffWithinAt.comp (f := fun w : ℝ × E => (w.1, φ.symm w.2)) w
      (hU _ hw.2.2 w.1 hw.1) h1 fun y hy => ⟨hy.1, mem_univ _⟩).contDiffWithinAt
  have key := joint_flat_mixed hV hx hF ht (v : E)
  rw [joint_mvfderiv_chart hd]
  have h2 : ∀ s ∈ Ico 0 T, mvfderiv (𝓡 3) (p s) x v
      = fderiv ℝ (fun y => p s (φ.symm y)) (φ x) (v : E) := fun s hs =>
    joint_mvfderiv_chart (smooth_funAt_mdiff (joint_funAt_slice hs (hU x hxU s hs))) v
  exact key.congr h2 (h2 t ht)

end ClosedNS
