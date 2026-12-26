-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Pulse.FlatField
public import ClosedNS.Flat.Glue.Whole

/-!
# Bounds of the localized flat field for smooth data

The data range over a space of solenoidal test fields of finite dimension. Every seminorm of the
data, and every family of seminorms that is bounded for each field, is bounded by the norm of the
gradient. This gives bounds of the localized field and its derivatives down to time zero.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- On a space of finite dimension a family of seminorms that is bounded at each vector is bounded
by the norm of the image under an injective linear map. -/
theorem dataPulse_uniform {V X ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (T : V →ₗ[ℝ] X) (hT : Function.Injective T)
    (N : ι → V → ℝ) (hadd : ∀ i v w, N i (v + w) ≤ N i v + N i w)
    (hsmul : ∀ i (c : ℝ) v, N i (c • v) ≤ |c| * N i v) (hb : ∀ v, ∃ B, ∀ i, N i v ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ i v, N i v ≤ C * ‖T v‖ := by
  let b := Module.finBasis ℝ V
  choose B hB using hb
  let F : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] X := T ∘ₗ b.equivFun.symm.toLinearMap
  obtain ⟨K, -, hF⟩ := F.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (hT.comp b.equivFun.symm.injective))
  have hsum : 0 ≤ ∑ j, |B (b j)| := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨K * ∑ j, |B (b j)| + 1, by positivity, fun i v => ?_⟩
  have h1 : ‖b.equivFun v‖ ≤ K * ‖T v‖ := by
    have h2 := hF.le_mul_norm (map_zero F) (b.equivFun v)
    have h3 : F (b.equivFun v) = T v := by simp [F]
    rwa [h3] at h2
  have h0 : N i 0 = 0 := by
    have e1 := hsmul i 0 0
    have e2 := hadd i 0 0
    simp only [smul_zero, abs_zero, zero_mul, add_zero] at e1 e2
    linarith
  have h2 : N i v ≤ ∑ j, N i (b.equivFun v j • b j) := by
    conv_lhs => rw [← b.sum_equivFun v]
    exact Finset.le_sum_of_subadditive (N i) h0.le (hadd i) _ _
  calc N i v ≤ ∑ j, ‖b.equivFun v‖ * |B (b j)| := by
        refine h2.trans (Finset.sum_le_sum fun j _ => ?_)
        have e1 : |b.equivFun v j| ≤ ‖b.equivFun v‖ := norm_le_pi_norm (b.equivFun v) j
        calc _ ≤ |b.equivFun v j| * N i (b j) := hsmul i _ _
          _ ≤ |b.equivFun v j| * |B (b j)| :=
            mul_le_mul_of_nonneg_left ((hB (b j) i).trans (le_abs_self _)) (abs_nonneg _)
          _ ≤ _ := by gcongr
    _ = ‖b.equivFun v‖ * ∑ j, |B (b j)| := by rw [Finset.mul_sum]
    _ ≤ (K * ‖T v‖) * ∑ j, |B (b j)| := by gcongr
    _ ≤ _ := by
        have := norm_nonneg (T v)
        nlinarith

/-- The square integral norm over a ball of a bounded field. -/
theorem dataPulse_n_sup {F : Type*} [NormedAddCommGroup F] {r K : ℝ} {f : E → F}
    (hf : ContinuousOn f (closedBall 0 r)) (hK : 0 ≤ K) (h : ∀ y ∈ ball (0 : E) r, ‖f y‖ ≤ K) :
    pulse_n r f ≤ K * pulse_n r fun _ : E => (1 : ℝ) :=
  pulse_n_mono hf continuousOn_const hK fun y hy => by simpa using h y hy

namespace Flat

variable {Es : Submodule ℝ (E → E)} {r : ℝ}

/-- The gradient map is injective on test fields. -/
theorem dataPulse_injective (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e) (𝒥 : Es →ₗ[ℝ] Xs univ)
    (h𝒥 : ∀ e : Es, ⇑(𝒥 e : L2G) =ᵐ[volume] grad (e : E → E)) : Function.Injective 𝒥 := by
  refine (injective_iff_map_eq_zero 𝒥).2 fun e he => Subtype.ext ?_
  refine glueWhole_eq_zero_of_grad (hEs e e.2) ((h𝒥 e).symm.trans ?_)
  rw [he]
  exact Lp.coeFn_zero G 2 volume

/-- The potentials depend linearly on the data. -/
theorem dataPulse_B_linear (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e)
    (hlin : ∀ (c : ℝ) (f g : E → E), ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ g →
      HasCompactSupport g → ∀ t, 0 ≤ t →
        pulse_pot (c • f + g) t = c • pulse_pot f t + pulse_pot g t) (c : ℝ) (e e' : Es) (s : ℝ) :
    pulse_B (pulse_pot (c • e + e' : Es)) s
      = c • pulse_B (pulse_pot e) s + pulse_B (pulse_pot e') s :=
  hlin c e e' (hEs e e.2).smooth (hEs e e.2).compact (hEs e' e'.2).smooth (hEs e' e'.2).compact _
    (le_max_right _ _)

/-- A family of fields that is linear in the data and jointly continuous is bounded, for times in
the unit interval and on a ball, by the norm of the gradient of the data. -/
theorem dataPulse_family [FiniteDimensional ℝ Es] {𝒥 : Es →ₗ[ℝ] Xs univ}
    (hinj : Function.Injective 𝒥) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : Es → ℝ → E → H} (hc : ∀ e, Continuous fun z : ℝ × E => F e z.1 z.2)
    (hl : ∀ (c : ℝ) e e' s x, F (c • e + e') s x = c • F e s x + F e' s x) (ρ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, pulse_n ρ (F e s) ≤ C * ‖𝒥 e‖ := by
  have h0 : ∀ s x, F 0 s x = 0 := fun s x => by
    have := hl 1 0 0 s x
    simpa using this
  obtain ⟨C, hC, h⟩ := dataPulse_uniform 𝒥 hinj
    (fun (z : ↥(Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) ρ)) e => ‖F e z.1.1 z.1.2‖)
    (fun z e e' => by
      have := hl 1 e e' z.1.1 z.1.2
      rw [one_smul, one_smul] at this
      rw [this]
      exact norm_add_le _ _)
    (fun z c e => by
      have := hl c e 0 z.1.1 z.1.2
      rw [add_zero, h0, add_zero] at this
      rw [this, norm_smul, Real.norm_eq_abs])
    (fun e => by
      have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : E) ρ)
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc e).continuousOn
      exact ⟨B, fun z => hB z.1 z.2⟩)
  have hn := pulse_n_nonneg (r := ρ) fun _ : E => (1 : ℝ)
  refine ⟨C * (pulse_n ρ fun _ : E => (1 : ℝ)) + 1, by positivity, fun e s hs => ?_⟩
  have h1 := dataPulse_n_sup (r := ρ) (f := F e s)
    ((hc e).comp (continuous_const.prodMk continuous_id)).continuousOn
    (K := C * ‖𝒥 e‖) (by positivity) fun y hy => h ⟨(s, y), hs, ball_subset_closedBall hy⟩ e
  have := norm_nonneg (𝒥 e)
  linarith

/-- The integral of the data. -/
theorem dataPulse_integral [FiniteDimensional ℝ Es] (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e)
    {𝒥 : Es →ₗ[ℝ] Xs univ} (hinj : Function.Injective 𝒥) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : Es, ∫ z, ‖(e : E → E) z‖ ≤ C * ‖𝒥 e‖ := by
  have hi : ∀ e : Es, Integrable (fun z => ‖(e : E → E) z‖) (volume : Measure E) := fun e =>
    ((hEs e e.2).smooth.continuous.integrable_of_hasCompactSupport (hEs e e.2).compact).norm
  obtain ⟨C, hC, h⟩ := dataPulse_uniform 𝒥 hinj
    (fun (_ : Unit) (e : Es) => ∫ z, ‖(e : E → E) z‖)
    (fun _ e e' => by
      rw [← integral_add (hi e) (hi e')]
      exact integral_mono (hi (e + e')) ((hi e).add (hi e')) fun z => norm_add_le _ _)
    (fun _ c e => by
      rw [← integral_const_mul]
      refine le_of_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
      exact (norm_smul c ((e : E → E) z)).trans (by rw [Real.norm_eq_abs]))
    (fun e => ⟨_, fun _ => le_rfl⟩)
  exact ⟨C, hC, h ()⟩

/-- The bounds of the localized field of smooth data `e`, where `N` is the norm of the gradient of
the data. The constant `C` belongs to the bounds that decay with the radius. -/
structure dataPulse_IsFlat (C CR R : ℝ) (e : E → E) (N : ℝ) : Prop where
  b_zero : ∀ s ∈ Icc (0 : ℝ) 1, pulse_n (3 * R) (pulse_V (pulse_pot e s) 0 R) ≤ CR * N
  b_grad : ∀ s ∈ Icc (0 : ℝ) 1, pulse_n (3 * R) (grad (pulse_V (pulse_pot e s) 0 R)) ≤ CR * N
  b_two : ∀ s ∈ Icc (0 : ℝ) 1,
    pulse_n (3 * R) (iteratedFDeriv ℝ 2 (pulse_V (pulse_pot e s) 0 R)) ≤ CR * N
  b_res : ∀ s ∈ Icc (0 : ℝ) 1, pulse_n (3 * R) (fun x => pulse_Vt (pulse_pot e) 0 R s x
    - lap (pulse_V (pulse_pot e s) 0 R) x) ≤ C * R ^ (-(5 / 2) : ℝ) * N
  b_init : pulse_n (3 * R) (fun x => pulse_V (pulse_pot e 0) 0 R x - e x) ≤ CR * N
  b_init_grad : pulse_n (3 * R) (grad fun x => pulse_V (pulse_pot e 0) 0 R x - e x)
    ≤ C * R ^ (-(5 / 2) : ℝ) * N

/-- The derivative of a linear combination of two smooth fields. -/
theorem dataPulse_fderiv_linear {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {u v : E → H}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (c : ℝ) :
    fderiv ℝ (fun x => c • u x + v x) = fun x => c • fderiv ℝ u x + fderiv ℝ v x := by
  funext x
  exact (((hu.differentiable (by simp) x).hasFDerivAt.const_smul c).add
    (hv.differentiable (by simp) x).hasFDerivAt).fderiv

/-- The localized field of the data `e` at the time `s`, frozen for negative times. -/
def dataPulse_F (R : ℝ) (e : E → E) (s : ℝ) : E → E := pulse_V (pulse_B (pulse_pot e) s) 0 R

theorem dataPulse_F_eq (R : ℝ) (e : E → E) {s : ℝ} (hs : 0 ≤ s) :
    dataPulse_F R e s = pulse_V (pulse_pot e s) 0 R := by
  rw [dataPulse_F, pulse_B_eq _ hs]

section Upper

variable {CA : ℝ}
  (hP : ∀ f : E → E, ContDiff ℝ ∞ f → HasCompactSupport f → IsHeatPotential CA f (pulse_pot f))

include hP

theorem dataPulse_pot (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e) (e : Es) :
    IsHeatPotential CA e (pulse_pot e) := hP e (hEs e e.2).smooth (hEs e e.2).compact

theorem dataPulse_F_smooth (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e) (R : ℝ) (e : Es) (s : ℝ) :
    ContDiff ℝ ∞ (dataPulse_F R e s) :=
  pulse_V_smooth (pulse_B_smooth (dataPulse_pot hP hEs e) s) 0 R

theorem dataPulse_F_JC (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e) (R : ℝ) (e : Es) :
    pulse_JC 2 (dataPulse_F R e) := pulse_V_JC (dataPulse_pot hP hEs e) 0 R 2

variable (hlin : ∀ (c : ℝ) (f g : E → E), ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ g →
      HasCompactSupport g → ∀ t, 0 ≤ t →
        pulse_pot (c • f + g) t = c • pulse_pot f t + pulse_pot g t)

include hlin

theorem dataPulse_F_linear (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e) (R : ℝ) (c : ℝ) (e e' : Es)
    (s : ℝ) : dataPulse_F R (c • e + e' : Es) s
      = fun x => c • dataPulse_F R e s x + dataPulse_F R e' s x := by
  rw [dataPulse_F, dataPulse_B_linear hEs hlin,
    pulse_V_linear (pulse_B_smooth (dataPulse_pot hP hEs e) s)
      (pulse_B_smooth (dataPulse_pot hP hEs e') s)]
  rfl

theorem dataPulse_F_linear_one (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e) (R : ℝ) (c : ℝ)
    (e e' : Es) (s : ℝ) : fderiv ℝ (dataPulse_F R (c • e + e' : Es) s)
      = fun x => c • fderiv ℝ (dataPulse_F R e s) x + fderiv ℝ (dataPulse_F R e' s) x := by
  rw [dataPulse_F_linear hP hlin hEs, dataPulse_fderiv_linear (dataPulse_F_smooth hP hEs R e s)
    (dataPulse_F_smooth hP hEs R e' s)]

theorem dataPulse_F_linear_two (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e) (R : ℝ) (c : ℝ)
    (e e' : Es) (s : ℝ) : fderiv ℝ (fderiv ℝ (dataPulse_F R (c • e + e' : Es) s))
      = fun x => c • fderiv ℝ (fderiv ℝ (dataPulse_F R e s)) x
        + fderiv ℝ (fderiv ℝ (dataPulse_F R e' s)) x := by
  rw [dataPulse_F_linear_one hP hlin hEs, dataPulse_fderiv_linear
    ((dataPulse_F_smooth hP hEs R e s).fderiv_right (m := ∞) (by simp))
    ((dataPulse_F_smooth hP hEs R e' s).fderiv_right (m := ∞) (by simp))]

theorem dataPulse_upper_zero [FiniteDimensional ℝ Es]
    (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e)
    {𝒥 : Es →ₗ[ℝ] Xs univ} (hinj : Function.Injective 𝒥) (R ρ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : Es, ∀ s ∈ Icc (0 : ℝ) 1,
      pulse_n ρ (dataPulse_F R e s) ≤ C * ‖𝒥 e‖ := by
  have hc : ∀ e : Es, Continuous fun z : ℝ × E => dataPulse_F R e z.1 z.2 := fun e =>
    pulse_JC_cont (dataPulse_F_JC hP hEs R e)
  have hl : ∀ (c : ℝ) (e e' : Es) (s : ℝ) (x : E), dataPulse_F R (c • e + e' : Es) s x
      = c • dataPulse_F R e s x + dataPulse_F R e' s x := fun c e e' s x =>
    congrFun (dataPulse_F_linear hP hlin hEs R c e e' s) x
  exact dataPulse_family (H := E) hinj (F := fun e : Es => dataPulse_F R e) hc hl ρ

theorem dataPulse_upper_one [FiniteDimensional ℝ Es]
    (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e)
    {𝒥 : Es →ₗ[ℝ] Xs univ} (hinj : Function.Injective 𝒥) (R ρ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : Es, ∀ s ∈ Icc (0 : ℝ) 1,
      pulse_n ρ (grad (dataPulse_F R e s)) ≤ C * ‖𝒥 e‖ := by
  have hc : ∀ e : Es, Continuous fun z : ℝ × E => grad (dataPulse_F R e z.1) z.2 := fun e =>
    pulse_JC_cont (pulse_JC_grad (dataPulse_F_JC hP hEs R e))
  have hl : ∀ (c : ℝ) (e e' : Es) (s : ℝ) (x : E), grad (dataPulse_F R (c • e + e' : Es) s) x
      = c • grad (dataPulse_F R e s) x + grad (dataPulse_F R e' s) x := fun c e e' s x => by
    rw [pulse_grad_eq, dataPulse_F_linear_one hP hlin hEs R c e e' s, map_add, map_smul,
      ← pulse_grad_eq, ← pulse_grad_eq]
  exact dataPulse_family (H := G) hinj (F := fun (e : Es) s => grad (dataPulse_F R e s)) hc hl ρ

theorem dataPulse_upper_two [FiniteDimensional ℝ Es]
    (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e)
    {𝒥 : Es →ₗ[ℝ] Xs univ} (hinj : Function.Injective 𝒥) (R ρ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : Es, ∀ s ∈ Icc (0 : ℝ) 1,
      pulse_n ρ (iteratedFDeriv ℝ 2 (dataPulse_F R e s)) ≤ C * ‖𝒥 e‖ := by
  have hc : ∀ e : Es, Continuous fun z : ℝ × E =>
      fderiv ℝ (fderiv ℝ (dataPulse_F R e z.1)) z.2 := fun e =>
    (dataPulse_F_JC hP hEs R e).2.2.2.2
  have hl : ∀ (c : ℝ) (e e' : Es) (s : ℝ) (x : E),
      fderiv ℝ (fderiv ℝ (dataPulse_F R (c • e + e' : Es) s)) x
      = c • fderiv ℝ (fderiv ℝ (dataPulse_F R e s)) x
        + fderiv ℝ (fderiv ℝ (dataPulse_F R e' s)) x := fun c e e' s x =>
    congrFun (dataPulse_F_linear_two hP hlin hEs R c e e' s) x
  obtain ⟨C, hC, h⟩ := dataPulse_family (H := E →L[ℝ] E →L[ℝ] E) hinj
    (F := fun (e : Es) s => fderiv ℝ (fderiv ℝ (dataPulse_F R e s))) hc hl ρ
  refine ⟨C, hC, fun e s hs => (le_of_eq ?_).trans (h e s hs)⟩
  rw [pulse_n, pulse_n]
  refine congrArg Real.sqrt (integral_congr_ae (Eventually.of_forall fun x => ?_))
  exact congrArg (· ^ 2) (bridge_norm_fderiv2 (dataPulse_F R e s) x).symm

/-- The localized field and its first two derivatives, for all times in the unit interval. -/
theorem dataPulse_upper [FiniteDimensional ℝ Es] (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e)
    {𝒥 : Es →ₗ[ℝ] Xs univ} (hinj : Function.Injective 𝒥) (R ρ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : Es, ∀ s ∈ Icc (0 : ℝ) 1,
      pulse_n ρ (pulse_V (pulse_pot e s) 0 R) ≤ C * ‖𝒥 e‖ ∧
      pulse_n ρ (grad (pulse_V (pulse_pot e s) 0 R)) ≤ C * ‖𝒥 e‖ ∧
      pulse_n ρ (iteratedFDeriv ℝ 2 (pulse_V (pulse_pot e s) 0 R)) ≤ C * ‖𝒥 e‖ := by
  obtain ⟨C₀, hC₀, b₀⟩ := dataPulse_upper_zero hP hlin hEs hinj R ρ
  obtain ⟨C₁, hC₁, b₁⟩ := dataPulse_upper_one hP hlin hEs hinj R ρ
  obtain ⟨C₂, hC₂, b₂⟩ := dataPulse_upper_two hP hlin hEs hinj R ρ
  refine ⟨C₀ + C₁ + C₂, by positivity, fun e s hs => ?_⟩
  have hN := norm_nonneg (𝒥 e)
  rw [← dataPulse_F_eq R _ hs.1]
  exact ⟨(b₀ e s hs).trans (mul_le_mul_of_nonneg_right (by linarith) hN),
    (b₁ e s hs).trans (mul_le_mul_of_nonneg_right (by linarith) hN),
    (b₂ e s hs).trans (mul_le_mul_of_nonneg_right (by linarith) hN)⟩

end Upper

/-- All bounds hold for data in a space of finite dimension. -/
theorem dataPulse_flat [FiniteDimensional ℝ Es] (hEs : ∀ e ∈ Es, IsTestField (ball 0 r) e)
    {𝒥 : Es →ₗ[ℝ] Xs univ} (hinj : Function.Injective 𝒥) {CA : ℝ} (hCA : 0 < CA)
    (hP : ∀ f : E → E, ContDiff ℝ ∞ f → HasCompactSupport f → IsHeatPotential CA f (pulse_pot f))
    (hlin : ∀ (c : ℝ) (f g : E → E), ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ g →
      HasCompactSupport g → ∀ t, 0 ≤ t →
        pulse_pot (c • f + g) t = c • pulse_pot f t + pulse_pot g t) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → r ≤ R → ∃ CR : ℝ, 0 < CR ∧
      ∀ e : Es, dataPulse_IsFlat C CR R e ‖𝒥 e‖ := by
  obtain ⟨C₁, hC₁, herr⟩ := pulse_errors
  obtain ⟨CI, hCI, hI⟩ := dataPulse_integral hEs hinj
  refine ⟨C₁ * (CA * CI), by positivity, fun R hR hr => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨C₂, hC₂, hup⟩ := dataPulse_upper hP hlin hEs hinj R (3 * R)
  refine ⟨C₂ + C₁ * (CA * CI), by positivity, fun e => ?_⟩
  have he := hEs e e.2
  have hA := hP e he.smooth he.compact
  have hN := norm_nonneg (𝒥 e)
  have hsupp : tsupport (e : E → E) ⊆ closedBall 0 R :=
    he.support.trans ((ball_subset_ball hr).trans ball_subset_closedBall)
  have hI0 : 0 ≤ ∫ z, ‖(e : E → E) z‖ := integral_nonneg fun _ => norm_nonneg _
  have hpw : ∀ p : ℝ, 0 ≤ R ^ p := fun p => Real.rpow_nonneg hR0.le p
  have hE := fun s (hs : (0 : ℝ) ≤ s) => herr (pulse_pot e s) 0 R (CA * ∫ z, ‖(e : E → E) z‖)
    (hA.smooth s hs) hR0 (by positivity) fun x hx => pulse_pot_dec hA hR0 hsupp hs hx
  have hle : ∀ p : ℝ, C₁ * R ^ p * (CA * ∫ z, ‖(e : E → E) z‖)
      ≤ C₁ * (CA * CI) * R ^ p * ‖𝒥 e‖ := fun p => by
    have := hpw p
    calc _ ≤ C₁ * R ^ p * (CA * (CI * ‖𝒥 e‖)) := by gcongr; exact hI e
      _ = _ := by ring
  have hc0 : curl (pulse_pot e 0) = e := by
    funext x
    rw [hA.solenoidal he.div_free 0 le_rfl x, heat]
    simp
  have hA0 := hA.smooth 0 le_rfl
  have hV0 := pulse_V_smooth hA0 0 R
  have hmono : ∀ {a b : ℝ}, a ≤ b → a * ‖𝒥 e‖ ≤ b * ‖𝒥 e‖ := fun h =>
    mul_le_mul_of_nonneg_right h hN
  have hCC : 0 ≤ C₁ * (CA * CI) := by positivity
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_, ?_⟩
  · exact (hup e s hs).1.trans (hmono (by linarith))
  · exact (hup e s hs).2.1.trans (hmono (by linarith))
  · exact (hup e s hs).2.2.trans (hmono (by linarith))
  · have hAs := hA.smooth s hs.1
    have e2 := pulse_n_of_eLpNorm (r := 3 * R) (((pulse_contDiff_curl (pulse_contDiff_smul
      (pulse_chi_smooth 0 R) (pulse_contDiff_lap hAs))).sub (pulse_contDiff_lap
        (pulse_V_smooth hAs 0 R))).continuous.aestronglyMeasurable)
      (by have := hpw (-(7 / 2)); positivity) (hE s hs.1).2.2
    rw [show pulse_Vt (pulse_pot e) 0 R s = curl fun x => pulse_chi 0 R x • lap (pulse_pot e s) x
      by rw [pulse_Vt, pulse_B_eq _ hs.1]]
    refine (e2.trans (hle _)).trans (hmono ?_)
    have : R ^ (-(7 / 2) : ℝ) ≤ R ^ (-(5 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
    gcongr
  · have e1 := (hE 0 le_rfl).1
    rw [hc0] at e1
    refine ((pulse_n_of_eLpNorm (r := 3 * R) (hV0.sub he.smooth).continuous.aestronglyMeasurable
      (by have := hpw (-(3 / 2)); positivity) e1).trans (hle _)).trans (hmono ?_)
    have : R ^ (-(3 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
    calc _ ≤ C₁ * (CA * CI) * 1 := by gcongr
      _ ≤ _ := by linarith
  · have e1 := (hE 0 le_rfl).2.1
    rw [hc0] at e1
    have e3 : grad (fun x => pulse_V (pulse_pot e 0) 0 R x - (e : E → E) x)
        = fun x => grad (pulse_V (pulse_pot e 0) 0 R) x - grad e x := by
      funext x
      rw [pulse_grad_eq, pulse_grad_eq, pulse_grad_eq,
        fderiv_fun_sub (hV0.differentiable (by simp) x) (he.smooth.differentiable (by simp) x),
        map_sub]
    rw [e3]
    exact (pulse_n_of_eLpNorm (r := 3 * R) ((pulse_contDiff_grad hV0).sub
      (pulse_contDiff_grad he.smooth)).continuous.aestronglyMeasurable
      (by have := hpw (-(5 / 2)); positivity) e1).trans (hle _)

end Flat

end ClosedNS
