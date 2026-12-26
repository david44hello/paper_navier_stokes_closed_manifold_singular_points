-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Smooth.Frame

/-!
# The Levi-Civita connection at a point

Rules for the covariant derivative of the Levi-Civita connection, its smoothness by the formula
of Koszul, and the rule `[X, Y] f = X (Y f) - Y (X f)` for the Lie bracket.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Module Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace ClosedNS

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

/-! ## The Lie bracket -/

theorem smooth_at_bracket {X Y : VF M} {x : M} (hX : smooth_At X x) (hY : smooth_At Y x) :
    smooth_At (VectorField.mlieBracket (𝓡 3) X Y) x := by
  have : IsManifold (𝓡 3) (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by simpa using ‹IsManifold (𝓡 3) ∞ M›
  have : IsManifold (𝓡 3) (minSmoothness ℝ 2) M := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  exact ContMDiffAt.mlieBracket_vectorField (n := (⊤ : ℕ∞)) (m := (⊤ : ℕ∞)) hX hY (by simp)

theorem smooth_funAt_deriv {f : M → ℝ} {X : VF M} {x : M} (hf : smooth_FunAt f x)
    (hX : smooth_At X x) : smooth_FunAt (fun y => mvfderiv (𝓡 3) f y (X y)) x :=
  ContMDiffAt.mvfderiv hf hX (by simp)

/-- The Lie bracket acts on functions as the commutator of the two derivatives. It follows from
the identity of Jacobi for `X`, `Y` and `f Z`. -/
theorem smooth_bracket_apply {f : M → ℝ} {X Y : VF M} {x : M} (hf : smooth_FunAt f x)
    (hX : smooth_At X x) (hY : smooth_At Y x) :
    mvfderiv (𝓡 3) f x (VectorField.mlieBracket (𝓡 3) X Y x)
      = mvfderiv (𝓡 3) (fun y => mvfderiv (𝓡 3) f y (Y y)) x (X x)
        - mvfderiv (𝓡 3) (fun y => mvfderiv (𝓡 3) f y (X y)) x (Y x) := by
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace (𝓡 3) x, v ≠ 0 :=
    ⟨(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E), by
      intro h
      have h1 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E) = (0 : E) := h
      have h2 := congrArg (fun w : E => w.ofLp 0) h1
      simp at h2⟩
  set Z : VF M := ext v with hZdef
  have hZ : smooth_At Z x := smooth_ext_at v
  have : IsManifold (𝓡 3) (minSmoothness ℝ 3) M := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  -- the bracket with `f Z`, near the point
  have hb : ∀ V : VF M, VectorField.mlieBracket (𝓡 3) V (f • Z) =ᶠ[𝓝 x]
      (fun y => mvfderiv (𝓡 3) f y (V y)) • Z + f • VectorField.mlieBracket (𝓡 3) V Z := by
    intro V
    filter_upwards [smooth_funAt_mdiff_near hf, smooth_at_mdiff_near hZ] with y hy hZy
    rw [VectorField.mlieBracket_smul_right hy hZy]
    rfl
  have hle : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top
  have hj1 := VectorField.leibniz_identity_mlieBracket_apply (I := 𝓡 3) (U := X) (V := Y)
    (W := Z) (x := x) (ContMDiffAt.of_le hX hle) (ContMDiffAt.of_le hY hle)
    (ContMDiffAt.of_le hZ hle)
  have hj2 := VectorField.leibniz_identity_mlieBracket_apply (I := 𝓡 3) (U := X) (V := Y)
    (W := f • Z) (x := x) (ContMDiffAt.of_le hX hle) (ContMDiffAt.of_le hY hle)
    (ContMDiffAt.of_le (smooth_at_smul hf hZ) hle)
  -- the double bracket with `f Z`
  have hd : ∀ V W : VF M, smooth_At V x → smooth_At W x →
      VectorField.mlieBracket (𝓡 3) V (VectorField.mlieBracket (𝓡 3) W (f • Z)) x
        = mvfderiv (𝓡 3) (fun y => mvfderiv (𝓡 3) f y (W y)) x (V x) • Z x
          + mvfderiv (𝓡 3) f x (W x) • VectorField.mlieBracket (𝓡 3) V Z x
          + (mvfderiv (𝓡 3) f x (V x) • VectorField.mlieBracket (𝓡 3) W Z x
          + f x • VectorField.mlieBracket (𝓡 3) V (VectorField.mlieBracket (𝓡 3) W Z) x) := by
    intro V W hV hW
    rw [Filter.EventuallyEq.mlieBracket_vectorField_eq (EventuallyEq.refl _ V) (hb W)]
    have hWZ := smooth_at_bracket hW hZ
    have hWf := smooth_funAt_deriv hf hW
    have a1 : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
        (fun y => (⟨y, ((fun y => mvfderiv (𝓡 3) f y (W y)) • Z) y⟩ : TangentBundle (𝓡 3) M)) x :=
      smooth_at_mdiff (smooth_at_smul hWf hZ)
    have a2 : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
        (fun y => (⟨y, (f • VectorField.mlieBracket (𝓡 3) W Z) y⟩ : TangentBundle (𝓡 3) M)) x :=
      smooth_at_mdiff (smooth_at_smul hf hWZ)
    rw [VectorField.mlieBracket_add_right a1 a2,
      VectorField.mlieBracket_smul_right (smooth_funAt_mdiff hWf) (smooth_at_mdiff hZ),
      VectorField.mlieBracket_smul_right (smooth_funAt_mdiff hf) (smooth_at_mdiff hWZ)]
  rw [hd X Y hX hY, hd Y X hY hX, (hb _).self_of_nhds] at hj2
  simp only [Pi.add_apply, Pi.smul_apply'] at hj2
  rw [hj1] at hj2
  have hZx : Z x = v := smooth_ext_self v
  have h0 : (mvfderiv (𝓡 3) f x (VectorField.mlieBracket (𝓡 3) X Y x)
      - (mvfderiv (𝓡 3) (fun y => mvfderiv (𝓡 3) f y (Y y)) x (X x)
        - mvfderiv (𝓡 3) (fun y => mvfderiv (𝓡 3) f y (X y)) x (Y x))) • Z x = 0 := by
    linear_combination (norm := module) -hj2
  rw [hZx] at h0
  exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hv)

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

/-! ## Rules for the covariant derivative -/

theorem smooth_nabla_congr {u v : VF M} {x : M} (hu : smooth_At u x)
    (h : ∀ᶠ y in 𝓝 x, u y = v y) : nabla u x = nabla v x :=
  (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (smooth_at_mdiff hu) (smooth_at_mdiff (smooth_at_congr hu (h.mono fun _ hy => hy.symm)))
    univ_mem h

theorem smooth_nabla_add {u v : VF M} {x : M} (hu : smooth_At u x) (hv : smooth_At v x) :
    nabla (fun y => u y + v y) x = nabla u x + nabla v x :=
  (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.add
    (smooth_at_mdiff hu) (smooth_at_mdiff hv)

theorem smooth_nabla_smul {f : M → ℝ} {u : VF M} {x : M} (hf : smooth_FunAt f x)
    (hu : smooth_At u x) (v : TangentSpace (𝓡 3) x) :
    nabla (fun y => f y • u y) x v = f x • nabla u x v + mvfderiv (𝓡 3) f x v • u x := by
  have h := (CovariantDerivative.leviCivitaConnection (𝓡 3) M).isCovariantDerivativeOnUniv.leibniz
    (smooth_at_mdiff hu) (smooth_funAt_mdiff hf)
  have h2 := congrArg (fun A => A v) h
  exact h2

/-- The connection is compatible with the metric. -/
theorem smooth_nabla_inner {u w : VF M} {x : M} (hu : smooth_At u x) (hw : smooth_At w x)
    (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => ⟪u y, w y⟫_ℝ) x v = ⟪nabla u x v, w x⟫_ℝ + ⟪u x, nabla w x v⟫_ℝ := by
  have h := (CovariantDerivative.isMetricCompatible_leviCivitaConnection
    (𝓡 3) (M := M)).mvfderiv_inner_eq (ext v) (smooth_at_mdiff hu) (smooth_at_mdiff hw)
  simpa [nabla] using h

/-- The connection has no torsion. -/
theorem smooth_nabla_torsion {X Y : VF M} {x : M} (hX : smooth_At X x) (hY : smooth_At Y x) :
    nabla Y x (X x) - nabla X x (Y x) = VectorField.mlieBracket (𝓡 3) X Y x :=
  (CovariantDerivative.torsion_eq_zero_iff _).1
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 3) (M := M))
    (smooth_at_mdiff hX) (smooth_at_mdiff hY)

/-- A field is smooth at a point if its inner products with smooth fields are smooth. -/
theorem smooth_of_inner {u : VF M} {x : M}
    (h : ∀ Z : VF M, smooth_At Z x → smooth_FunAt (fun y => ⟪u y, Z y⟫_ℝ) x) : smooth_At u x := by
  obtain ⟨e, he⟩ := smooth_exists_frame x
  have hs := he.self_of_nhds.1
  refine smooth_at_congr (smooth_at_sum (s := Finset.univ) (u := fun i y => ⟪u y, e i y⟫_ℝ • e i y)
    fun i _ => smooth_at_smul (h _ (hs i)) (hs i)) ?_
  filter_upwards [he] with y hy
  obtain ⟨b, hb⟩ := hy.2
  refine (b.sum_repr' (u y)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [hb, real_inner_comm]

/-- The covariant derivative of a smooth field along a smooth field is smooth. -/
theorem smooth_nabla_at {u X : VF M} {x : M} (hu : smooth_At u x) (hX : smooth_At X x) :
    smooth_At (fun y => nabla u y (X y)) x := by
  refine smooth_of_inner fun Z hZ => ?_
  have key : (fun y => ⟪nabla u y (X y), Z y⟫_ℝ) =ᶠ[𝓝 x] fun y =>
      (mvfderiv (𝓡 3) (fun y => ⟪u y, Z y⟫_ℝ) y (X y)
        + mvfderiv (𝓡 3) (fun y => ⟪Z y, X y⟫_ℝ) y (u y)
        - mvfderiv (𝓡 3) (fun y => ⟪X y, u y⟫_ℝ) y (Z y)
        - ⟪u y, VectorField.mlieBracket (𝓡 3) X Z y⟫_ℝ
        - ⟪Z y, VectorField.mlieBracket (𝓡 3) u X y⟫_ℝ
        + ⟪X y, VectorField.mlieBracket (𝓡 3) Z u y⟫_ℝ) * (2 : ℝ)⁻¹ := by
    filter_upwards [smooth_at_mdiff_near hu, smooth_at_mdiff_near hX, smooth_at_mdiff_near hZ]
      with y hy1 hy2 hy3
    rw [← div_eq_mul_inv]
    exact CovariantDerivative.leviCivitaConnection_apply_inner (𝓡 3) hy2 hy1 hy3
  refine ContMDiffAt.congr_of_eventuallyEq ?_ key
  have h1 := smooth_funAt_deriv (smooth_at_inner hu hZ) hX
  have h2 := smooth_funAt_deriv (smooth_at_inner hZ hX) hu
  have h3 := smooth_funAt_deriv (smooth_at_inner hX hu) hZ
  have h4 := smooth_at_inner hu (smooth_at_bracket hX hZ)
  have h5 := smooth_at_inner hZ (smooth_at_bracket hu hX)
  have h6 := smooth_at_inner hX (smooth_at_bracket hZ hu)
  exact ((((((h1.add h2).sub h3).sub h4).sub h5).add h6)).mul contMDiffAt_const

end ClosedNS
