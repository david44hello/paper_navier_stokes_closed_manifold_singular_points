-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Smooth.Tensor

/-!
# The curvature depends on the values of the three fields only

The curvature `R(X, Y) Z` is additive and linear over functions in each of the three fields, so
at a point it is a trilinear function of the three values. For smooth fields it is smooth.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Module Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

theorem smooth_bracket_smul_left {f : M → ℝ} {X Y : VF M} {x : M} (hf : smooth_FunAt f x)
    (hX : smooth_At X x) : VectorField.mlieBracket (𝓡 3) (fun y => f y • X y) Y x
      = - mvfderiv (𝓡 3) f x (Y x) • X x + f x • VectorField.mlieBracket (𝓡 3) X Y x :=
  VectorField.mlieBracket_smul_left (smooth_funAt_mdiff hf) (smooth_at_mdiff hX)

theorem smooth_bracket_add_left {X X' Y : VF M} {x : M} (hX : smooth_At X x)
    (hX' : smooth_At X' x) : VectorField.mlieBracket (𝓡 3) (fun y => X y + X' y) Y x
      = VectorField.mlieBracket (𝓡 3) X Y x + VectorField.mlieBracket (𝓡 3) X' Y x :=
  VectorField.mlieBracket_add_left (smooth_at_mdiff hX) (smooth_at_mdiff hX')

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-- The sum rule at all points near the given one. -/
theorem smooth_nabla_add_near {u v : VF M} {x : M} (hu : smooth_At u x) (hv : smooth_At v x) :
    ∀ᶠ y in 𝓝 x, nabla (fun z => u z + v z) y = nabla u y + nabla v y := by
  filter_upwards [smooth_at_mdiff_near hu, smooth_at_mdiff_near hv] with y h1 h2
  exact (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.add h1 h2

/-- The product rule at all points near the given one. -/
theorem smooth_nabla_smul_near {f : M → ℝ} {u : VF M} {x : M} (hf : smooth_FunAt f x)
    (hu : smooth_At u x) : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace (𝓡 3) y,
      nabla (fun z => f z • u z) y v = f y • nabla u y v + mvfderiv (𝓡 3) f y v • u y := by
  filter_upwards [smooth_funAt_mdiff_near hf, smooth_at_mdiff_near hu] with y h1 h2 v
  have h := (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.leibniz
    h2 h1
  exact congrArg (fun A => A v) h

theorem smooth_riem_swap (X Y Z : VF M) (x : M) : riem X Y Z x = - riem Y X Z x := by
  have h : VectorField.mlieBracket (𝓡 3) X Y x = - VectorField.mlieBracket (𝓡 3) Y X x :=
    VectorField.mlieBracket_swap_apply
  simp only [riem, h, map_neg]
  module

theorem smooth_riem_first {Y Z : VF M} {x : M} (hZ : smooth_At Z x) :
    smooth_Tensorial (fun X => riem X Y Z x) x where
  smul {f X} hf hX := by
    have h1 : nabla (fun y => nabla Z y (f y • X y)) x (Y x)
        = f x • nabla (fun y => nabla Z y (X y)) x (Y x)
          + mvfderiv (𝓡 3) f x (Y x) • nabla Z x (X x) := by
      simp_rw [map_smul]
      exact smooth_nabla_smul hf (smooth_nabla_at hZ hX) _
    simp only [riem]
    rw [h1, smooth_bracket_smul_left hf hX, map_add, map_smul, map_smul, map_smul]
    module
  add {X X'} hX hX' := by
    have h1 : nabla (fun y => nabla Z y (X y + X' y)) x
        = nabla (fun y => nabla Z y (X y)) x + nabla (fun y => nabla Z y (X' y)) x := by
      simp_rw [map_add]
      exact smooth_nabla_add (smooth_nabla_at hZ hX) (smooth_nabla_at hZ hX')
    simp only [riem]
    rw [h1, smooth_bracket_add_left hX hX', map_add, map_add, _root_.add_apply]
    module

theorem smooth_riem_second {X Z : VF M} {x : M} (hZ : smooth_At Z x) :
    smooth_Tensorial (fun Y => riem X Y Z x) x where
  smul {f Y} hf hY := by
    rw [smooth_riem_swap X, smooth_riem_swap X, (smooth_riem_first hZ).smul hf hY, smul_neg]
  add {Y Y'} hY hY' := by
    rw [smooth_riem_swap X, smooth_riem_swap X Y, smooth_riem_swap X Y',
      (smooth_riem_first hZ).add hY hY', neg_add]

theorem smooth_riem_third {X Y : VF M} {x : M} (hX : smooth_At X x) (hY : smooth_At Y x) :
    smooth_Tensorial (fun Z => riem X Y Z x) x where
  smul {f Z} hf hZ := by
    have key : ∀ V : VF M, smooth_At V x → ∀ v : TangentSpace (𝓡 3) x,
        nabla (fun y => nabla (fun z => f z • Z z) y (V y)) x v
          = (f x • nabla (fun y => nabla Z y (V y)) x v + mvfderiv (𝓡 3) f x v • nabla Z x (V x))
            + (mvfderiv (𝓡 3) f x (V x) • nabla Z x v
              + mvfderiv (𝓡 3) (fun y => mvfderiv (𝓡 3) f y (V y)) x v • Z x) := by
      intro V hV v
      have h1 := smooth_at_smul hf (smooth_nabla_at hZ hV)
      have h2 := smooth_at_smul (smooth_funAt_deriv hf hV) hZ
      have hc : nabla (fun y => f y • nabla Z y (V y) + mvfderiv (𝓡 3) f y (V y) • Z y) x
          = nabla (fun y => nabla (fun z => f z • Z z) y (V y)) x :=
        smooth_nabla_congr (smooth_at_add h1 h2)
          ((smooth_nabla_smul_near hf hZ).mono fun y hy => (hy (V y)).symm)
      rw [← hc, smooth_nabla_add h1 h2, _root_.add_apply,
        smooth_nabla_smul hf (smooth_nabla_at hZ hV),
        smooth_nabla_smul (smooth_funAt_deriv hf hV) hZ]
    simp only [riem]
    rw [key Y hY, key X hX, smooth_nabla_smul hf hZ, smooth_bracket_apply hf hX hY]
    module
  add {Z Z'} hZ hZ' := by
    have key : ∀ V : VF M, smooth_At V x →
        nabla (fun y => nabla (fun z => Z z + Z' z) y (V y)) x
          = nabla (fun y => nabla Z y (V y)) x + nabla (fun y => nabla Z' y (V y)) x := by
      intro V hV
      have h1 := smooth_nabla_at hZ hV
      have h2 := smooth_nabla_at hZ' hV
      rw [← smooth_nabla_add h1 h2]
      refine (smooth_nabla_congr (smooth_at_add h1 h2) ?_).symm
      exact (smooth_nabla_add_near hZ hZ').mono fun y hy => by
        rw [hy, _root_.add_apply]
    simp only [riem]
    rw [key Y hY, key X hX, smooth_nabla_add hZ hZ']
    simp only [_root_.add_apply]
    module

/-- The curvature at a point is a function of the three values. -/
theorem smooth_riem_value {X Y Z : VF M} {x : M} (hX : smooth_At X x) (hY : smooth_At Y x)
    (hZ : smooth_At Z x) : riem X Y Z x = riem (ext (X x)) (ext (Y x)) (ext (Z x)) x := by
  have hX' := smooth_ext_at (X x)
  have hY' := smooth_ext_at (Y x)
  have hZ' := smooth_ext_at (Z x)
  rw [smooth_tensorial_pointwise (smooth_riem_first hZ) hX hX' (smooth_ext_self _).symm,
    smooth_tensorial_pointwise (smooth_riem_second hZ) hY hY' (smooth_ext_self _).symm,
    smooth_tensorial_pointwise (smooth_riem_third hX' hY') hZ hZ' (smooth_ext_self _).symm]

/-- The curvature of smooth fields is smooth. -/
theorem smooth_riem_at {X Y Z : VF M} {x : M} (hX : smooth_At X x) (hY : smooth_At Y x)
    (hZ : smooth_At Z x) : smooth_At (riem X Y Z) x :=
  smooth_at_sub (smooth_at_sub (smooth_nabla_at (smooth_nabla_at hZ hY) hX)
    (smooth_nabla_at (smooth_nabla_at hZ hX) hY)) (smooth_nabla_at hZ (smooth_at_bracket hX hY))

/-- The Ricci curvature may be computed with any orthonormal basis. -/
theorem smooth_ricci_basis {x : M} (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (v : TangentSpace (𝓡 3) x) :
    ricci x v = ∑ j, (∑ i, ⟪riem (ext (b i)) (ext v) (ext (b j)) x, b i⟫_ℝ) • b j := by
  have h1 : ∀ c : TangentSpace (𝓡 3) x,
      ∑ i, ⟪riem (ext (frame x i)) (ext v) (ext c) x, frame x i⟫_ℝ
        = ∑ i, ⟪riem (ext (b i)) (ext v) (ext c) x, b i⟫_ℝ := by
    intro c
    refine smooth_sum_basis (frame x) b
      (fun a a' => ⟪riem (ext a) (ext v) (ext c) x, a'⟫_ℝ) (fun a' => ?_) (fun a => ?_)
    · obtain ⟨L, hL⟩ := smooth_tensorial_ext
        (smooth_riem_first (Y := ext v) (smooth_ext_at c))
      refine ⟨(innerₛₗ ℝ a').comp L, fun a => ?_⟩
      rw [hL, LinearMap.comp_apply, innerₛₗ_apply_apply, real_inner_comm]
    · exact ⟨innerₛₗ ℝ (riem (ext a) (ext v) (ext c) x), fun _ => rfl⟩
  have h2 := smooth_sum_basis (frame x) b
    (fun c c' => (∑ i, ⟪riem (ext (b i)) (ext v) (ext c) x, b i⟫_ℝ) • c') (fun c' => ?_)
    (fun c => ?_)
  · simp only [ricci, h1]
    exact h2
  · choose L hL using fun i => smooth_tensorial_ext
      (smooth_riem_third (smooth_ext_at (b i)) (smooth_ext_at v))
    refine ⟨(∑ i, (innerₛₗ ℝ (b i)).comp (L i)).smulRight c', fun c => ?_⟩
    simp only [LinearMap.smulRight_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      innerₛₗ_apply_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hL, real_inner_comm]
  · exact ⟨(∑ i, ⟪riem (ext (b i)) (ext v) (ext c) x, b i⟫_ℝ) • LinearMap.id, fun _ => rfl⟩

/-- The Ricci curvature is linear. -/
theorem smooth_ricci_linear (x : M) :
    ∃ L : TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x, ∀ v, ricci x v = L v := by
  choose L hL using fun i j => smooth_tensorial_ext
    (smooth_riem_second (X := ext (frame x i)) (smooth_ext_at (frame x j)))
  refine ⟨∑ j, (∑ i, (innerₛₗ ℝ (frame x i)).comp (L i j)).smulRight (frame x j), fun v => ?_⟩
  simp only [ricci, LinearMap.smulRight_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    innerₛₗ_apply_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hL, real_inner_comm]

end ClosedNS
