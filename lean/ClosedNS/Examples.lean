-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Paper.Statements
public import ClosedNS.Examples.Metric
public import ClosedNS.Examples.Field

/-!
# An example: the round three-sphere

The conditions of Theorem 1.2 on the manifold and on the background can be met with a background
that is not at rest: the unit sphere of four-space with its round metric carries a smooth
solenoidal field that is not zero. That a singular flow exists there still rests on the profile
and on the three cited results.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

/-- The unit sphere of four-space. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

instance example_manifold : IsManifold (𝓡 3) ∞ S3 := IsManifold.of_le (n := ω) le_top

/-- The derivative of the inclusion of the sphere in four-space. -/
def exampleIncl (x : S3) : TangentSpace (𝓡 3) x →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) x

/-- The inclusion of the sphere is smooth. -/
theorem examples_incl_smooth :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact contMDiff_coe_sphere (n := 3)

/-- The inclusion of the sphere is an immersion. -/
theorem examples_incl_injective (x : S3) : Function.Injective (exampleIncl x) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact injective_mvfderiv_subtypeVal_sphere (n := 3) x

/-- The round metric: the scalar product of four-space on the tangent spaces. -/
theorem example_metric :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ E (fun x : S3 => TangentSpace (𝓡 3) x),
      ∀ (x : S3) (v w : TangentSpace (𝓡 3) x),
        g.inner x v w = ⟪exampleIncl x v, exampleIncl x w⟫_ℝ := by
  exact examples_metric examples_incl_smooth examples_incl_injective

/-- A coordinate function of four-space on the sphere. -/
def examples_coord (i : Fin 4) (x : S3) : ℝ := (x : EuclideanSpace ℝ (Fin 4)) i

/-- The coordinate functions are smooth on the sphere. -/
theorem examples_coord_smooth (i : Fin 4) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (examples_coord i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp examples_incl_smooth

/-- The derivative of a coordinate function is the coordinate of the derivative of the
inclusion. -/
theorem examples_coord_deriv (i : Fin 4) (x : S3) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (examples_coord i) x v = exampleIncl x v i := by
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) x (exampleIncl x) :=
    ((examples_incl_smooth x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) i) (x : EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace.proj (𝕜 := ℝ) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.hasMFDerivAt
  have h3 := (h2.comp x h1).mfderiv
  exact congrArg (fun A => A v) h3

/-- The third unit vector of four-space, as a point of the sphere. -/
def examples_point : S3 := ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The first two unit vectors are tangent to the sphere at the third one. -/
theorem examples_tangent (i : Fin 4) (hi : i ≠ 2) :
    ∃ v : TangentSpace (𝓡 3) examples_point,
      exampleIncl examples_point v = EuclideanSpace.single i 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h1 := range_mvfderiv_subtypeVal (n := 3) examples_point
  have h2 : EuclideanSpace.single i (1 : ℝ)
      ∈ (ℝ ∙ (examples_point : EuclideanSpace ℝ (Fin 4)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)),
      EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0
    rw [EuclideanSpace.inner_single_left]
    simp [hi.symm]
  rw [← h1] at h2
  exact h2

/-- For every smooth metric the sphere carries a smooth solenoidal field that is not zero. -/
theorem example_background
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ E (fun x : S3 => TangentSpace (𝓡 3) x)) :
    letI : RiemannianBundle (fun x : S3 => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    ∃ b : VF S3, IsSmooth b ∧ (∀ x, divg b x = 0) ∧ ∃ x, b x ≠ 0 := by
  let : RiemannianBundle (fun x : S3 => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have hf := examples_coord_smooth 0
  have hh := examples_coord_smooth 1
  have hu : IsSmooth fun y => examples_coord 0 y • grad (examples_coord 1) y :=
    fun x => smooth_at_smul (hf x) (grad_smooth hh x)
  refine examples_solenoidal hu (x₀ := examples_point) fun h0 => ?_
  obtain ⟨v, hv⟩ := examples_tangent 0 (by decide)
  obtain ⟨w, hw⟩ := examples_tangent 1 (by decide)
  have h1 := examples_rot_smul_grad hf hh examples_point v w
  rw [h0, _root_.zero_apply, inner_zero_left, examples_coord_deriv, examples_coord_deriv,
    examples_coord_deriv, examples_coord_deriv, hv, hw] at h1
  simp at h1

/-- Theorem 1.2 on the round sphere with a background that is not at rest and one prescribed
point, for viscosity one and the Hodge Laplacian. -/
theorem example_sphere (hAB1 : Flat.AlpogeBuckmaster_4_1_and_4_2)
    (hAB3 : Flat.AlpogeBuckmaster_4_3) (hPV : Flat.PineauVicol_9_1) (P : Flat.Profile) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ E (fun x : S3 => TangentSpace (𝓡 3) x),
      (∀ (x : S3) (v w : TangentSpace (𝓡 3) x),
        g.inner x v w = ⟪exampleIncl x v, exampleIncl x w⟫_ℝ) ∧
      letI : RiemannianBundle (fun x : S3 => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
      ∃ b : VF S3, IsSmooth b ∧ (∀ x, divg b x = 0) ∧ (∃ x, b x ≠ 0) ∧
        ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (T : ℝ) (p : S3), 0 < T → T < T₀ →
          ∃ (u₀ : VF S3) (u : ℝ → VF S3) (q : ℝ → S3 → ℝ),
            IsSolution 1 Viscosity.hodge T u₀ u q ∧ {x | IsSingularAt T u x} = {p} := by
  obtain ⟨g, hg⟩ := example_metric
  refine ⟨g, hg, ?_⟩
  let : RiemannianBundle (fun x : S3 => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b, hb, hdiv, hne⟩ := example_background g
  obtain ⟨K, T₀, c, C, Cp, Cs, -, hT₀, -, -, H⟩ :=
    theorem_1_2 hAB1 hAB3 hPV P 1 one_pos 1 le_rfl b hb hdiv
  refine ⟨b, hb, hdiv, hne, T₀, hT₀, fun T p hT hTT => ?_⟩
  obtain ⟨u₀, u, q, -, -, hsol, -, hsing, -⟩ :=
    H Viscosity.hodge T (fun _ => p) hT hTT fun i j hij => (hij (Subsingleton.elim i j)).elim
  exact ⟨u₀, u, q, hsol, hsing.trans range_const⟩

end ClosedNS
