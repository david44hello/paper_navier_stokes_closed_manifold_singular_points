-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Flat.Cutoff

/-!
# Joint smoothness of partial derivatives

The partial derivatives in space and in time of a function that is smooth in time and space for
`t < 1` are again smooth in time and space.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace ClosedNS.Flat

section Joint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ → E → F}

theorem profileCut_mem_nhds {z : ℝ × E} (hz : z ∈ Iio (1 : ℝ) ×ˢ (univ : Set E)) :
    Iio (1 : ℝ) ×ˢ (univ : Set E) ∈ 𝓝 z :=
  (isOpen_Iio.prod isOpen_univ).mem_nhds hz

theorem profileCut_space_eq
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E => a z.1 z.2) (Iio 1 ×ˢ univ)) {z : ℝ × E}
    (hz : z ∈ Iio (1 : ℝ) ×ˢ (univ : Set E)) (v : E) :
    fderiv ℝ (a z.1) z.2 v = fderiv ℝ (fun z : ℝ × E => a z.1 z.2) z (0, v) := by
  have hd := ((ha.contDiffAt (profileCut_mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h : HasFDerivAt (fun y : E => (z.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) z.2 :=
    hasFDerivAt_prodMk_right _ _
  have h3 : HasFDerivAt (a z.1) ((fderiv ℝ (fun z : ℝ × E => a z.1 z.2) z).comp
      (ContinuousLinearMap.inr ℝ ℝ E)) z.2 :=
    HasFDerivAt.comp (g := fun z : ℝ × E => a z.1 z.2) (f := fun y : E => (z.1, y)) z.2 hd h
  rw [h3.fderiv]
  simp

theorem profileCut_time_eq
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E => a z.1 z.2) (Iio 1 ×ˢ univ)) {z : ℝ × E}
    (hz : z ∈ Iio (1 : ℝ) ×ˢ (univ : Set E)) :
    deriv (fun s => a s z.2) z.1 = fderiv ℝ (fun z : ℝ × E => a z.1 z.2) z (1, 0) := by
  have hd := ((ha.contDiffAt (profileCut_mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h : HasDerivAt (fun s : ℝ => (s, z.2)) ((1 : ℝ), (0 : E)) z.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  exact (hd.comp_hasDerivAt z.1 h).deriv

theorem profileCut_contDiffOn_space
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E => a z.1 z.2) (Iio 1 ×ˢ univ)) (v : E) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => fderiv ℝ (a z.1) z.2 v) (Iio 1 ×ˢ univ) := by
  have h1 := ha.fderiv_of_isOpen (m := ∞) (isOpen_Iio.prod isOpen_univ) (by simp)
  exact (h1.clm_apply contDiffOn_const).congr fun z hz => profileCut_space_eq ha hz v

theorem profileCut_contDiffOn_time
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × E => a z.1 z.2) (Iio 1 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => deriv (fun s => a s z.2) z.1) (Iio 1 ×ˢ univ) := by
  have h1 := ha.fderiv_of_isOpen (m := ∞) (isOpen_Iio.prod isOpen_univ) (by simp)
  exact (h1.clm_apply contDiffOn_const).congr fun z hz => profileCut_time_eq ha hz

end Joint

end ClosedNS.Flat
