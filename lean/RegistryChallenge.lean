-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Navier-Stokes flow on closed Riemannian three-manifolds: the statement of Theorem 1.2

This file holds every definition that the compared theorem uses, in the order of the library file
`ClosedNS/Defs.lean`, and then the statement of the theorem with an open proof. The proof is in the
library `ClosedNS`.

1. Euclidean three-space: vector calculus and the profile of Hypothesis 1.1, then the energy
   space, the heat flow and the quadratic source, which the cited results need.
2. The three cited results, each as a proposition with its source. The theorem takes them as
   named hypotheses. They are not proved here.
3. Vector calculus on a Riemannian manifold `M` of dimension three, through the Levi-Civita
   connection: divergence, gradient, the Hodge Laplacian on vector fields, the Ricci curvature, and
   the two viscous operators of the paper. Then the Riemannian volume, classical solutions of the
   unforced equations, singular points at the final time, and the norms of the theorem.
4. Theorem 1.2.

The metric is a Mathlib Riemannian metric on the tangent bundle, smooth of class `C^∞`. No
orientation is used.
-/

@[expose] public section

noncomputable section

/-! # Euclidean three-space and the cited results -/

section FlatSpace

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

namespace ClosedNS.Flat

/-! ## The objects of the theorem -/

/-- Three-dimensional Euclidean space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Values of velocity gradients: the three partial derivatives, with the Euclidean
(Frobenius) norm. -/
abbrev G := PiLp 2 (fun _ : Fin 3 => E)

/-- The `i`-th coordinate vector. -/
def ee (i : Fin 3) : E := EuclideanSpace.single i 1

/-- The gradient of a vector field: `(grad u x) i = ∂ᵢ u (x)`. -/
def grad (u : E → E) (x : E) : G := WithLp.toLp 2 fun i => fderiv ℝ u x (ee i)

/-- The divergence of a vector field. -/
def divg (u : E → E) (x : E) : ℝ := ∑ i, fderiv ℝ u x (ee i) i

/-- The Laplacian of a vector field, the sum of the second partial derivatives. -/
def lap (u : E → E) (x : E) : E := ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (ee i)) x (ee i)

/-- The transport term `(u · ∇) v`. -/
def adv (u v : E → E) (x : E) : E := fderiv ℝ v x (u x)

/-- Hypothesis 1.1: a smooth nonzero backward discretely self-similar profile, up to an
orthogonal map at each return, with velocity and gradient bounded by multiples of the inverse
first and second power of `1 + |y|`. Its existence is an assumption of the paper. -/
structure Profile where
  /-- the velocity profile in self-similar variables -/
  W : ℝ → E → E
  /-- the pressure profile -/
  q : ℝ → E → ℝ
  /-- the period in logarithmic time -/
  s₀ : ℝ
  /-- the orthogonal map applied after one period -/
  O : E ≃ₗᵢ[ℝ] E
  /-- the constant in the decay bound -/
  C : ℝ
  s₀_pos : 0 < s₀
  smooth_W : ContDiff ℝ ∞ (fun z : ℝ × E => W z.1 z.2)
  smooth_q : ContDiff ℝ ∞ (fun z : ℝ × E => q z.1 z.2)
  ne_zero : ∃ σ y, W σ y ≠ 0
  momentum : ∀ σ y, deriv (fun s => W s y) σ + (1 / 2 : ℝ) • W σ y
    + (1 / 2 : ℝ) • fderiv ℝ (W σ) y y - lap (W σ) y + adv (W σ) (W σ) y
    + gradient (q σ) y = 0
  div_free : ∀ σ y, divg (W σ) y = 0
  periodic : ∀ σ y, W (σ + s₀) y = O (W σ (O.symm y))
  decay : ∀ σ y, ‖W σ y‖ + (1 + ‖y‖) * ‖grad (W σ) y‖ ≤ C * (1 + ‖y‖)⁻¹

/-- The backward self-similar field `U(t,x) = (1-t)^(-1/2) W(-log(1-t), x/√(1-t))` of a
profile, with viscosity one and terminal time one. -/
def Profile.U (P : Profile) (t : ℝ) (x : E) : E :=
  (√(1 - t))⁻¹ • P.W (-Real.log (1 - t)) ((√(1 - t))⁻¹ • x)

/-! ## The energy space, the heat flow and the quadratic source

An element of the energy space of a domain is given by its gradient, a field of matrices in `L²` on
three-space that vanishes almost everywhere off the domain. -/

/-- Smooth divergence-free fields with compact support in `D`. -/
structure IsTestField (D : Set E) (φ : E → E) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ D
  div_free : ∀ x, divg φ x = 0

/-- Square integrable fields of 3 by 3 matrices on three-space, the space in which gradients lie. -/
abbrev L2G := Lp G 2 (volume : Measure E)

/-- Vector fields with integrable sixth power. -/
abbrev L6 := Lp E 6 (volume : Measure E)

instance fact_one_le_six : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩

/-- `X_D`: the completion of the solenoidal test fields of `D` in the gradient norm,
realized as the closure of their gradients in `L²`. The norm of an element is the `L²` norm
of the gradient. For `D = univ` this is the homogeneous space of the whole space. -/
def Xs (D : Set E) : Submodule ℝ L2G :=
  (Submodule.span ℝ {g : L2G | ∃ φ, IsTestField D φ ∧ ⇑g =ᵐ[volume] grad φ}).topologicalClosure

/-- `f` recovers a field from its gradient: it sends the gradient of a solenoidal test field
to the field, and it vanishes on the orthogonal complement of the gradients. -/
def IsVelocityMap (f : L2G →L[ℝ] L6) : Prop :=
  (∀ φ, IsTestField univ φ → ∀ g : L2G, ⇑g =ᵐ[volume] grad φ → ⇑(f g) =ᵐ[volume] φ) ∧
    ∀ g ∈ (Xs univ)ᗮ, f g = 0

/-- The Gaussian heat kernel of three-space at time `t > 0`. -/
def gaussian (t : ℝ) (x : E) : ℝ :=
  (4 * Real.pi * t) ^ (-(3 / 2) : ℝ) * Real.exp (-‖x‖ ^ 2 / (4 * t))

/-- The heat flow on three-space, `heat t ψ = e^{tΔ} ψ`, by convolution with the Gaussian. -/
def heat (t : ℝ) (ψ : E → E) (x : E) : E :=
  if t ≤ 0 then ψ x else ∫ y, gaussian t (x - y) • ψ y

/-- The quadratic source `-((v · ∇) w + (w · ∇) v) / 2` of two elements of the energy space,
given by their velocities `v, w` and their gradients `g, h`. -/
def source (v w : E → E) (g h : E → G) (x : E) : E :=
  -(1 / 2 : ℝ) • ∑ i, (v x i • h x i + w x i • g x i)

/-- The value `(1 - t)^(α - 1/4) V(t)` at time `0 ≤ t < 1` of the path stored in the bounded
function `V`. So the norm of `V` is the supremum of `(1 - t)^(1/4 - α) ‖v(t)‖`, `v(t)` the value. -/
def ev {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (α : ℝ)
    (V : Ico (0 : ℝ) 1 →ᵇ X) (t : ℝ) : X :=
  if h : t ∈ Ico (0 : ℝ) 1 then (1 - t) ^ (α - 1 / 4) • V ⟨t, h⟩ else 0

/-! ## The cited results of others that the proof uses -/

/-! ### Alpöge and Buckmaster, *Finite-time blow-up for the Navier-Stokes equations* -/

/-- The velocity field `U` of a profile as a path in the energy space of three-space. -/
structure IsProfilePath (P : Profile) (vel : L2G →L[ℝ] L6) (𝒰 : ℝ → Xs univ) : Prop where
  cont : ContinuousOn 𝒰 (Ico 0 1)
  gradient_eq : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(𝒰 t : L2G) =ᵐ[volume] grad (P.U t)
  velocity_eq : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(vel (𝒰 t)) =ᵐ[volume] P.U t

/-- The quadratic source of two fields that are given by their gradients. The velocities are
recovered with `vel`. -/
def pathSource (vel : L2G →L[ℝ] L6) (g h : L2G) : E → E := source (vel g) (vel h) g h

/-- `v(t) = r(t) + e^{tΔ} χ + ∫₀ᵗ e^{(t-s)Δ} P F(s) ds` for `0 ≤ t < 1` in the energy space of
three-space, tested against the gradients of solenoidal test fields. The heat flow and the
projection `P` are self-adjoint and commute with derivatives, which moves them to the test
field. The gradient pairing of `P F` with `ψ` is minus the pairing of `F` with `Δψ`. For
`0 ≤ t < 1` the values `r t`, `v t` and `χ` lie in the energy space, so the pairings determine `v t`.
It is used for sources that are products of a velocity in `L⁶` and a gradient in `L²`, for which
all pairings converge. -/
def IsMildOnSpace (r : ℝ → Xs univ) (χ : Xs univ) (F : ℝ → E → E) (v : ℝ → Xs univ) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, ∀ ψ, IsTestField univ ψ →
    IntervalIntegrable (fun s => ∫ x, inner ℝ (F s x) (lap (heat (t - s) ψ) x)) volume 0 t ∧
    ∫ x, inner ℝ ((v t : L2G) x) (grad ψ x) = (∫ x, inner ℝ ((r t : L2G) x) (grad ψ x))
      + (∫ x, inner ℝ ((χ : L2G) x) (grad (heat t ψ) x))
      - ∫ s in (0 : ℝ)..t, ∫ x, inner ℝ (F s x) (lap (heat (t - s) ψ) x)

/-- **Alpöge and Buckmaster, Proposition 4.1 and Lemma 4.2 (4.4).** For viscosity one, the field of a profile is
a continuous path in the energy space, a mild solution on `[0,1)`, and its gradient norm is
comparable to `(1-t)^(-1/4)`. -/
def AlpogeBuckmaster_4_1_and_4_2 : Prop :=
  ∀ (P : Profile) (vel : L2G →L[ℝ] L6), IsVelocityMap vel → ∃ 𝒰 : ℝ → Xs univ,
    IsProfilePath P vel 𝒰 ∧
    IsMildOnSpace 0 (𝒰 0) (fun s => pathSource vel (𝒰 s) (𝒰 s)) 𝒰 ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ t ∈ Ico (0 : ℝ) 1,
      c * (1 - t) ^ (-(1 / 4) : ℝ) ≤ ‖𝒰 t‖ ∧ ‖𝒰 t‖ ≤ C * (1 - t) ^ (-(1 / 4) : ℝ)

/-- **Alpöge and Buckmaster, Proposition 4.3.** The equation linearized about the field of a
profile has a bounded linear right inverse `g ↦ (γ, z)` in the space of paths with the norm
`sup (1 - t)^(1/4 - κ) ‖v(t)‖` over `0 ≤ t < 1`, for some exponent `0 < κ < 1/4`, where
the datum `γ` ranges over a finite-dimensional space of solenoidal test fields:
`z - 2 B(U, z) - e^{tΔ} γ = g`. -/
def AlpogeBuckmaster_4_3 : Prop :=
  ∀ (P : Profile) (vel : L2G →L[ℝ] L6) (𝒰 : ℝ → Xs univ), IsVelocityMap vel →
    IsProfilePath P vel 𝒰 →
    ∃ (κ : ℝ) (Es : Submodule ℝ (E → E)) (C : ℝ)
      (R : (Ico (0 : ℝ) 1 →ᵇ Xs univ) →ₗ[ℝ] Es × (Ico (0 : ℝ) 1 →ᵇ Xs univ)),
      0 < κ ∧ κ < 1 / 4 ∧ FiniteDimensional ℝ Es ∧ (∀ e ∈ Es, IsTestField univ e) ∧
      ∀ g : Ico (0 : ℝ) 1 →ᵇ Xs univ, ∃ χ : Xs univ,
        ⇑(χ : L2G) =ᵐ[volume] grad ((R g).1 : E → E) ∧
        IsMildOnSpace (fun t => ev κ g t) χ
          (fun s x => (2 : ℝ) • pathSource vel (𝒰 s) ((ev κ (R g).2 s : Xs univ) : L2G) x)
          (fun t => ev κ (R g).2 t) ∧
        ‖χ‖ ≤ C * ‖g‖ ∧ ‖(R g).2‖ ≤ C * ‖g‖

/-! ### Pineau and Vicol, *On rotated backwards self-similar solutions* -/

/-- **Pineau and Vicol, arXiv:2607.09619, Lemma 9.1.** Let `(u, p)` be a smooth solution of the
Navier-Stokes equations with viscosity one in the backward cylinder
`Q_r = B_r(x₀) × (t₀ - r², t₀]`, with `|u| ≤ A / r` there, `r > 0` and `A > 0`. For every
`0 < ε < 1` and every order `k` the derivatives of order `k` in space are at most
`C(k, ε, A) r^(-k-1)` in the cylinder `Q_{(1-ε) r}`. The time derivative at the final time is the one-sided one. -/
def PineauVicol_9_1 : Prop :=
  ∀ (k : ℕ) (ε A : ℝ), 0 < ε → ε < 1 → 0 < A → ∃ C : ℝ, ∀ (r t₀ : ℝ) (x₀ : E)
    (u : ℝ → E → E) (p : ℝ → E → ℝ), 0 < r →
    ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioc (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r) →
    ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioc (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r) →
    (∀ t ∈ Ioc (t₀ - r ^ 2) t₀, ∀ x ∈ ball x₀ r,
      derivWithin (fun s => u s x) (Ioc (t₀ - r ^ 2) t₀) t + adv (u t) (u t) x - lap (u t) x
        + gradient (p t) x = 0) →
    (∀ t ∈ Ioc (t₀ - r ^ 2) t₀, ∀ x ∈ ball x₀ r, divg (u t) x = 0) →
    (∀ t ∈ Ioc (t₀ - r ^ 2) t₀, ∀ x ∈ ball x₀ r, ‖u t x‖ ≤ A / r) →
    ∀ t ∈ Ioc (t₀ - ((1 - ε) * r) ^ 2) t₀, ∀ x ∈ ball x₀ ((1 - ε) * r),
      ‖iteratedFDeriv ℝ k (u t) x‖ ≤ C * r⁻¹ ^ (k + 1)

end ClosedNS.Flat

end FlatSpace

/-! # The manifold -/

open MeasureTheory Set Filter Topology Metric Bundle Module Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

namespace ClosedNS

section Manifold

/-- Three-dimensional Euclidean space, the model of the manifold. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

variable (M) in
/-- Vector fields on `M`: a tangent vector at every point. -/
abbrev VF := ∀ x : M, TangentSpace (𝓡 3) x

/-- A vector field is smooth, as a section of the tangent bundle. -/
def IsSmooth (u : VF M) : Prop :=
  ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)

section Calculus

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]

instance metric_of_class_one :
    IsContMDiffRiemannianBundle (𝓡 3) 1 E (fun x : M => TangentSpace (𝓡 3) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The covariant derivative `v ↦ ∇_v u` of a vector field at a point, for the Levi-Civita
connection of the metric. -/
def nabla (u : VF M) (x : M) : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x :=
  CovariantDerivative.leviCivitaConnection (𝓡 3) M u x

/-- An orthonormal basis of the tangent space at `x`. The definitions below do not depend on
its choice. -/
def frame (x : M) : OrthonormalBasis (Fin (finrank ℝ (TangentSpace (𝓡 3) x))) ℝ
    (TangentSpace (𝓡 3) x) := stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) x)

/-- A vector field, smooth near `x`, that has the given value at `x`. -/
def ext {x : M} (v : TangentSpace (𝓡 3) x) : VF M := FiberBundle.extend E v

/-- The divergence, the trace of the covariant derivative. -/
def divg (u : VF M) (x : M) : ℝ := ∑ i, ⟪nabla u x (frame x i), frame x i⟫_ℝ

/-- The gradient of a function, the vector dual to its differential. -/
def grad (f : M → ℝ) (x : M) : TangentSpace (𝓡 3) x :=
  ∑ i, mvfderiv (𝓡 3) f x (frame x i) • frame x i

/-- The exterior derivative of the one-form dual to `u`, as a skew endomorphism:
`⟪rot u X, Y⟫ = ⟪∇_X u, Y⟫ - ⟪∇_Y u, X⟫`. -/
def rot (u : VF M) (x : M) : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x :=
  nabla u x - ContinuousLinearMap.adjoint (nabla u x)

/-- The codifferential of a two-form, given as a field `B` of skew endomorphisms:
`d* β = - ∑ᵢ (∇_{eᵢ} β)(eᵢ, ·)`, where `(∇_v B)(w) = ∇_v (B w) - B (∇_v w)`. -/
def codiff (B : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (x : M) :
    TangentSpace (𝓡 3) x :=
  - ∑ i, (nabla (fun y => B y (ext (frame x i) y)) x (frame x i)
      - B x (nabla (ext (frame x i)) x (frame x i)))

/-- The nonnegative Hodge Laplacian `d* d + d d*` on vector fields, identified with one-forms by
the metric. On the one-form dual to `u` the operator `d*` is minus the divergence. -/
def hodgeLap (u : VF M) (x : M) : TangentSpace (𝓡 3) x :=
  codiff (rot u) x - grad (divg u) x

/-- The Riemann curvature `R(X,Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X,Y]} Z`. -/
def riem (X Y Z : VF M) (x : M) : TangentSpace (𝓡 3) x :=
  nabla (fun y => nabla Z y (Y y)) x (X x) - nabla (fun y => nabla Z y (X y)) x (Y x)
    - nabla Z x (VectorField.mlieBracket (𝓡 3) X Y x)

/-- The Ricci curvature as an endomorphism: `⟪Ric v, w⟫ = ∑ᵢ ⟪R(eᵢ, v) w, eᵢ⟫`. -/
def ricci (x : M) (v : TangentSpace (𝓡 3) x) : TangentSpace (𝓡 3) x :=
  ∑ j, (∑ i, ⟪riem (ext (frame x i)) (ext v) (ext (frame x j)) x, frame x i⟫_ℝ) • frame x j

/-- The two choices of viscosity in equation (1.1) of the paper. -/
inductive Viscosity
  /-- the Hodge Laplacian -/
  | hodge
  /-- the operator `A - 2 Ric`, which is `2 Def* Def` on solenoidal fields, `Def` the deformation tensor -/
  | deformation

/-- The operator `A - C` of equation (1.1), with the nonnegative Hodge Laplacian `A` and `C = 0`
or `C = 2 Ric`. -/
def Viscosity.op : Viscosity → VF M → VF M
  | hodge => hodgeLap
  | deformation => fun u x => hodgeLap u x - (2 : ℝ) • ricci x (u x)

/-- `(u, p)` is a solution on `[0, T)` of the unforced incompressible Navier-Stokes equations
(1.1) with viscosity `ν` and initial velocity `u₀`, smooth on `[0, T) × M`, time zero
included. At time zero the time derivative is the one-sided one. -/
structure IsSolution (ν : ℝ) (𝒱 : Viscosity) (T : ℝ) (u₀ : VF M) (u : ℝ → VF M)
    (p : ℝ → M → ℝ) : Prop where
  smooth_u : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
    (fun z : ℝ × M => (⟨z.2, u z.1 z.2⟩ : TangentBundle (𝓡 3) M)) (Ico 0 T ×ˢ univ)
  smooth_p : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => p z.1 z.2)
    (Ico 0 T ×ˢ univ)
  momentum : ∀ t ∈ Ico 0 T, ∀ x, derivWithin (fun s => u s x) (Ico 0 T) t
    + nabla (u t) x (u t x) + ν • 𝒱.op (u t) x + grad (p t) x = 0
  div_free : ∀ t ∈ Ico 0 T, ∀ x, divg (u t) x = 0
  initial : u 0 = u₀

/-- A smooth harmonic vector field, dual to a harmonic one-form. -/
structure IsHarmonic (h : VF M) : Prop where
  smooth : IsSmooth h
  laplace : ∀ x, hodgeLap h x = 0

/-- The geodesic ball of radius `r` about `p`, for the Riemannian distance. -/
def geoBall (p : M) (r : ℝ) : Set M := {x | riemannianEDist (𝓡 3) p x < ENNReal.ofReal r}

/-- A point is singular at time `T` if the velocity is unbounded in every backward cylinder
`(T - r², T) × B(p, r)` with `0 < r < √T`. -/
def IsSingularAt (T : ℝ) (u : ℝ → VF M) (p : M) : Prop :=
  ∀ r, 0 < r → r < √T → ¬ ∃ B : ℝ, ∀ t ∈ Ioo (T - r ^ 2) T, ∀ x ∈ geoBall p r, ‖u t x‖ ≤ B

/-! ## The Riemannian volume and the norms -/

/-- The volume density `√(det g_ij)` of the metric in the preferred chart at `x₀`. -/
def chartDensity (x₀ : M) (y : E) : ℝ :=
  √(Matrix.det (Matrix.of fun i j : Fin 3 =>
    (⟪mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm y (EuclideanSpace.single i (1 : ℝ)),
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm y (EuclideanSpace.single j (1 : ℝ))⟫_ℝ)))

variable [MeasurableSpace M] [BorelSpace M]

/-- The volume of the metric in one chart, `√(det g_ij) dy` on the target, moved to `M`. -/
def chartVol (x₀ : M) : Measure M :=
  (((volume : Measure E).withDensity fun y => ENNReal.ofReal (chartDensity x₀ y)).restrict
    (extChartAt (𝓡 3) x₀).target).map (extChartAt (𝓡 3) x₀).symm

variable (M) in
/-- The Riemannian volume: the least measure that is at least the volume in every preferred chart. On the
domain of each of these charts it is equal to the volume in that chart. -/
def vol : Measure M := ⨆ x₀ : M, chartVol x₀

/-- The square of the pointwise norm of the covariant derivative, `|∇u|² = ∑ᵢ |∇_{eᵢ} u|²`. -/
def nablaSq (u : VF M) (x : M) : ℝ≥0∞ := ∑ i, ‖nabla u x (frame x i)‖ₑ ^ 2

/-- The square integral of the covariant derivative. -/
def gradSq (u : VF M) : ℝ≥0∞ := ∫⁻ x, nablaSq u x ∂(vol M)

/-- The square integral of a vector field. -/
def l2Sq (u : VF M) : ℝ≥0∞ := ∫⁻ x, ‖u x‖ₑ ^ 2 ∂(vol M)

/-- The norm of `L^q` for `1 ≤ q < ∞`. -/
def lqNorm (q : ℝ) (u : VF M) : ℝ≥0∞ := (∫⁻ x, ‖u x‖ₑ ^ q ∂(vol M)) ^ (1 / q)

/-- The square of the K-functional of `L²` and `H¹`: the infimum of
`‖u - v‖² + r² (‖v‖² + ‖∇v‖²)` over smooth fields `v`. -/
def kSq (r : ℝ) (u : VF M) : ℝ≥0∞ :=
  ⨅ v : {v : VF M // IsSmooth v},
    l2Sq (u - v.1) + ENNReal.ofReal (r ^ 2) * (l2Sq v.1 + gradSq v.1)

/-- The norm of `H^s` for `0 ≤ s < 1`, as the interpolation space between `L²` and `H¹`:
`‖u‖² = c_s ∫₀^∞ r^(-1-2s) K(r,u)² dr` with `c_s = 2 sin(π s) / π`, and the norm of `L²` for
`s = 0`. This is the norm of `(1 + ∇*∇)^(s/2) u` in `L²`. -/
def sobolevNorm (s : ℝ) (u : VF M) : ℝ≥0∞ :=
  (if s = 0 then l2Sq u else ENNReal.ofReal (2 * Real.sin (Real.pi * s) / Real.pi) *
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-1 - 2 * s)) * kSq r u) ^ (1 / 2 : ℝ)

end Calculus

end Manifold

/-! ## The theorem -/

/-- **Theorem 1.2.** Given a profile `P` as in Hypothesis 1.1 and the three cited results `hAB1`, `hAB3`
and `hPV`, let `M` be a compact Hausdorff smooth three-manifold without boundary with a smooth
Riemannian metric and its Borel sets, `ν > 0`, `N ≥ 1`, and `b` a smooth solenoidal vector field on `M`.
There are `K, T₀ > 0`, `0 < c ≤ C`, `C_p` and `C_s` such that the following holds for both viscous
operators, for all `0 < T < T₀` and all points `p₁, …, p_N` with pairwise Riemannian distance at least `K √(ν T)`.
There is a smooth solenoidal initial velocity `u₀` with a solution `(u, q)` of the unforced equations,
smooth on `[0, T) × M`, whose velocity is unique among such solutions. Its singular points at time `T`
are exactly `p₁, …, p_N`. The support of `u₀ - b` lies in the geodesic balls of radius `K √(ν T) / 4` about
them. With `ℓ = √(ν T)` its norm is at most `C_p ν ℓ^(3/p - 1)` in `L^p` for `1 ≤ p < 3` and at most
`C_s ν ℓ^(1/2 - s)` in `H^s` for `0 ≤ s < 1/2`, and it is orthogonal to all harmonic fields. For `0 ≤ t < T` the `L²` norm of the covariant derivative of the velocity
lies between `c ν^(3/4) (T - t)^(-1/4)` and `C ν^(3/4) (T - t)^(-1/4)`. -/
theorem theorem_1_2 (hAB1 : Flat.AlpogeBuckmaster_4_1_and_4_2)
    (hAB3 : Flat.AlpogeBuckmaster_4_3) (hPV : Flat.PineauVicol_9_1) (P : Flat.Profile)
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
    [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
    (ν : ℝ) (hν : 0 < ν) (N : ℕ) (hN : 1 ≤ N) (b : VF M) (hb : IsSmooth b)
    (hb' : ∀ x, divg b x = 0) :
    ∃ (K T₀ c C : ℝ) (Cp Cs : ℝ → ℝ), 0 < K ∧ 0 < T₀ ∧ 0 < c ∧ c ≤ C ∧
      ∀ (𝒱 : Viscosity) (T : ℝ) (p : Fin N → M), 0 < T → T < T₀ →
      (∀ i j, i ≠ j → ENNReal.ofReal (K * √(ν * T)) ≤ riemannianEDist (𝓡 3) (p i) (p j)) →
      ∃ (u₀ : VF M) (u : ℝ → VF M) (q : ℝ → M → ℝ),
        IsSmooth u₀ ∧ (∀ x, divg u₀ x = 0) ∧ IsSolution ν 𝒱 T u₀ u q ∧
        (∀ u' q', IsSolution ν 𝒱 T u₀ u' q' → ∀ t ∈ Ico 0 T, u' t = u t) ∧
        {x | IsSingularAt T u x} = range p ∧
        closure {x | u₀ x ≠ b x} ⊆ ⋃ i, geoBall (p i) (K * √(ν * T) / 4) ∧
        (∀ q, 1 ≤ q → q < 3 →
          lqNorm q (u₀ - b) ≤ ENNReal.ofReal (Cp q * ν * √(ν * T) ^ (3 / q - 1))) ∧
        (∀ s, 0 ≤ s → s < 1 / 2 →
          sobolevNorm s (u₀ - b) ≤ ENNReal.ofReal (Cs s * ν * √(ν * T) ^ (1 / 2 - s))) ∧
        (∀ h : VF M, IsHarmonic h → ∫ x, ⟪u₀ x - b x, h x⟫_ℝ ∂(vol M) = 0) ∧
        ∀ t ∈ Ico 0 T,
          ENNReal.ofReal (c * ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ))
              ≤ gradSq (u t) ^ (1 / 2 : ℝ) ∧
            gradSq (u t) ^ (1 / 2 : ℝ)
              ≤ ENNReal.ofReal (C * ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ)) := by
  sorry

end ClosedNS
