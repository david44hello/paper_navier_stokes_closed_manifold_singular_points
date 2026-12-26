-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.Defect
public import ClosedNS.Flat.Flow
public import ClosedNS.Flat.Glue.Whole

/-!
# The flat data of the gluing

The flow of three-space, the right inverse at the center zero, and the flat source linearized
about the profile and about its cutoff.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace ClosedNS

/-- The velocity map and the heat flow of three-space. -/
theorem scaled_exists_flat_flow :
    ∃ (vel : Flat.L2G →L[ℝ] Flat.L6) (CS : ℝ)
      (S' : ℝ → Flat.Xs univ →L[ℝ] Flat.Xs univ)
      (N' : ℝ → Flat.L2 →L[ℝ] Flat.Xs univ)
      (K' : ℝ → Flat.L32 →L[ℝ] Flat.Xs univ),
      Flat.IsVelocityMap vel ∧ Flat.IsStokesFlow CS univ vel S' N' K' := by
  obtain ⟨vel, hvel⟩ := Flat.exists_velocityMap
  obtain ⟨CS, _, hCS⟩ := Flat.exists_stokesFlow vel hvel
  obtain ⟨S', N', K', h'⟩ := hCS univ isOpen_univ
  exact ⟨vel, CS, S', N', K', hvel, h'⟩

/-- The translation by zero. -/
theorem scaled_glue_shift_zero (f : Flat.L2G) : Flat.glue_shift 0 f = f := by
  refine Lp.ext ?_
  filter_upwards [Flat.glue_shift_coe 0 f] with x hx
  simpa using hx

/-- The translation by zero in the energy space. -/
theorem scaled_glue_shiftX_zero (g : Flat.Xs univ) : Flat.glue_shiftX 0 g = g :=
  Subtype.ext (scaled_glue_shift_zero (g : Flat.L2G))

/-- The gradient norm of a field is the norm of the class of its gradient. -/
theorem scaled_gradNorm_eq_norm {φ : E → E} {g : Flat.L2G}
    (hg : ⇑g =ᵐ[volume] Flat.grad φ) : (Flat.gradNorm φ).toReal = ‖g‖ := by
  rw [Flat.glue_gradNorm_eq hg, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- A test field of a set is a test field of every larger set. -/
theorem scaled_testField_mono {D₁ D₂ : Set E} (hD : D₁ ⊆ D₂) {φ : E → E}
    (hφ : Flat.IsTestField D₁ φ) : Flat.IsTestField D₂ φ :=
  ⟨hφ.smooth, hφ.compact, hφ.support.trans hD, hφ.div_free⟩

/-- The class of the gradient of a difference. -/
theorem scaled_grad_sub_ae {φ₁ φ₂ : E → E} (h₁ : ContDiff ℝ ∞ φ₁) (h₂ : ContDiff ℝ ∞ φ₂)
    {g₁ g₂ : Flat.L2G} (hg₁ : ⇑g₁ =ᵐ[volume] Flat.grad φ₁)
    (hg₂ : ⇑g₂ =ᵐ[volume] Flat.grad φ₂) :
    ⇑(g₁ - g₂) =ᵐ[volume] Flat.grad (φ₁ - φ₂) := by
  filter_upwards [Lp.coeFn_sub g₁ g₂, hg₁, hg₂] with x hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2]
  have hd₁ : DifferentiableAt ℝ φ₁ x := h₁.differentiable (by simp) x
  have hd₂ : DifferentiableAt ℝ φ₂ x := h₂.differentiable (by simp) x
  ext i
  simp [Flat.grad, fderiv_sub hd₁ hd₂]

/-- The source vanishes where one of the two fields vanishes. -/
theorem scaled_vanishesOff_source {vel : Flat.L2G →L[ℝ] Flat.L6}
    {Qf : Flat.L2G →L[ℝ] Flat.L2G →L[ℝ] Flat.L32}
    (hQf : ∀ g h, ⇑(Qf g h) =ᵐ[volume] Flat.pathSource vel g h)
    {A : Set E} {g h : Flat.L2G} (hg : Flat.VanishesOff A g) (hvg : Flat.VanishesOff A (vel g)) :
    Flat.VanishesOff A ((2 : ℝ) • Qf g h) := by
  filter_upwards [Lp.coeFn_smul (2 : ℝ) (Qf g h), hQf g h, hg, hvg] with x hsmul hq hxg hxvg hx
  rw [hsmul, Pi.smul_apply, hq]
  simp [Flat.pathSource, Flat.source, hxg hx, hxvg hx]

/-- The cited right inverse at the center zero. The corrections, with the gradient norm, form a
complete normed space `Γ`, and `dX` is the isometric map to the energy space. -/
theorem scaled_inv_props
    {Qf : Flat.L2G →L[ℝ] Flat.L2G →L[ℝ] Flat.L32}
    {Cz κ R₀ : ℝ} {S' : ℝ → Flat.Xs univ →L[ℝ] Flat.Xs univ}
    {K' : ℝ → Flat.L32 →L[ℝ] Flat.Xs univ} {𝒰 : ℝ → Flat.Xs univ}
    {Es : Submodule ℝ (E → E)} [FiniteDimensional ℝ Es] {𝒥 : Es →ₗ[ℝ] Flat.Xs univ}
    (h𝒥_inj : Function.Injective 𝒥)
    (hinv : Flat.glue_Inverse Qf Cz κ R₀ S' K' 𝒰 Es 𝒥) :
    ∃ (Γ : Type) (_ : NormedAddCommGroup Γ) (_ : NormedSpace ℝ Γ) (_ : CompleteSpace Γ)
      (dX : Γ →L[ℝ] Flat.Xs univ) (e : Es ≃ₗ[ℝ] Γ)
      (inv : (Ico (0 : ℝ) 1 →ᵇ Flat.Xs univ) →ₗ[ℝ] Γ × (Ico (0 : ℝ) 1 →ᵇ Flat.Xs univ)),
      (∀ γ, ‖dX γ‖ = ‖γ‖) ∧ (∀ γ, 𝒥 (e.symm γ) = dX γ) ∧ (∀ g, ‖inv g‖ ≤ Cz * ‖g‖) ∧
      ∀ g, ∀ t ∈ Ico (0 : ℝ) 1,
        Flat.ev κ (inv g).2 t = Flat.ev κ g t + S' t (dX (inv g).1)
          + ∫ s in (0 : ℝ)..t, K' (t - s)
              ((2 : ℝ) • ((Qf (𝒰 s : Flat.L2G)).comp (Flat.Xs univ).subtypeL)
                (Flat.ev κ (inv g).2 s)) := by
  let Γ : Submodule ℝ (Flat.Xs univ) := LinearMap.range 𝒥
  have hfd : FiniteDimensional ℝ Γ := Module.Finite.range 𝒥
  have hcomp : CompleteSpace Γ := (Submodule.isClosed_of_finiteDimensional Γ).completeSpace_coe
  let e : Es ≃ₗ[ℝ] Γ := LinearEquiv.ofInjective 𝒥 h𝒥_inj
  obtain ⟨Z₀, hZ₀⟩ := hinv.inv 0
  refine ⟨Γ, inferInstance, inferInstance, hcomp, Γ.subtypeL, e,
    (e.toLinearMap.prodMap LinearMap.id).comp Z₀, fun _ => rfl, fun γ => ?_, fun g => ?_,
    fun g t ht => ?_⟩
  · exact congrArg Subtype.val (e.apply_symm_apply γ)
  · rw [Prod.norm_def]
    exact max_le (hZ₀ g).1 (hZ₀ g).2.1
  · have h := (hZ₀ g).2.2 t ht
    rw [scaled_glue_shiftX_zero] at h
    simp only [scaled_glue_shift_zero] at h
    exact h

/-- The norm of the flat source linearized about a field. -/
theorem scaled_source_opNorm {Qf : Flat.L2G →L[ℝ] Flat.L2G →L[ℝ] Flat.L32} {f : Flat.L2G}
    {Cf w C : ℝ} (hf : ‖f‖ ≤ Cf * w) (hw : 0 ≤ w) (hC : 2 * ‖Qf‖ * Cf ≤ C) :
    ‖(2 : ℝ) • ((Qf f).comp (Flat.Xs univ).subtypeL)‖ ≤ C * w := by
  have h1 : 2 * ‖Qf‖ * ‖f‖ ≤ C * w := by
    calc _ ≤ 2 * ‖Qf‖ * (Cf * w) := by gcongr
      _ = 2 * ‖Qf‖ * Cf * w := by ring
      _ ≤ _ := by gcongr
  refine ContinuousLinearMap.opNorm_le_bound _
    ((by positivity : 0 ≤ 2 * ‖Qf‖ * ‖f‖).trans h1) fun x => ?_
  change ‖(2 : ℝ) • Qf f (x : Flat.L2G)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc 2 * ‖Qf f (x : Flat.L2G)‖ ≤ 2 * (‖Qf‖ * ‖f‖ * ‖(x : Flat.L2G)‖) := by
        gcongr
        exact Qf.le_opNorm₂ f x
    _ = 2 * ‖Qf‖ * ‖f‖ * ‖x‖ := by
        change _ = 2 * ‖Qf‖ * ‖f‖ * ‖(x : Flat.L2G)‖
        ring
    _ ≤ _ := by gcongr

/-- The flat source linearized about the profile and about its cutoff, with bounds and closeness. -/
theorem scaled_flat_theta
    {vel : Flat.L2G →L[ℝ] Flat.L6} (hvel : Flat.IsVelocityMap vel)
    {Qf : Flat.L2G →L[ℝ] Flat.L2G →L[ℝ] Flat.L32}
    (hQf : ∀ g h, ⇑(Qf g h) =ᵐ[volume] Flat.pathSource vel g h)
    {P : Flat.Profile} {𝒰 : ℝ → Flat.Xs univ} (hU : Flat.IsProfilePath P vel 𝒰)
    {Cu : ℝ} (hU_bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖𝒰 t‖ ≤ Cu * (1 - t) ^ (-(1 / 4) : ℝ))
    {Cc R : ℝ} (hCc : 0 < Cc) (hR1 : 1 ≤ R)
    {a : ℝ → E → E} (ha : Flat.IsCutoff P Cc R a)
    {C err₀ : ℝ} (hQfC : 2 * ‖Qf‖ * (√Cc + Cu) ≤ C)
    (hR_err_close : 2 * ‖Qf‖ * √Cc * R ^ (-(1 / 2) : ℝ) ≤ err₀) :
    ∃ (αf : ℝ → Flat.Xs univ) (ΘU ΘX : ℝ → Flat.Xs univ →L[ℝ] Flat.L32),
      (∀ s x, ΘU s x = (2 : ℝ) • ((Qf (𝒰 s : Flat.L2G)).comp (Flat.Xs univ).subtypeL) x) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, ⇑(αf s : Flat.L2G) =ᵐ[volume] Flat.grad (a s)) ∧
      ContinuousOn αf (Ico 0 1) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, ‖αf s‖ ≤ (√Cc + Cu) * (1 - s) ^ (-(1 / 4) : ℝ)) ∧
      (∀ s x, Flat.VanishesOff (ball 0 R) (ΘX s x)) ∧
      (∀ x, ContinuousOn (fun s => ΘU s x) (Ico 0 1)) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, ‖ΘU s‖ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ)) ∧
      (∀ x, ContinuousOn (fun s => ΘX s x) (Ico 0 1)) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, ‖ΘX s‖ ≤ C * (1 - s) ^ (-(1 / 4) : ℝ)) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, ‖ΘX s - ΘU s‖ ≤ err₀) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, ∀ x : Flat.Xs univ,
        ΘX s x = (2 : ℝ) • Qf (αf s : Flat.L2G) (x : Flat.L2G)) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let Kα : ℝ := √Cc + Cu
  obtain ⟨αf, hαf⟩ := Flat.glue_exists_path ha (subset_univ (ball (0 : E) R))
  have hαf0 : ∀ s ∈ Ico (0 : ℝ) 1, ⇑(αf s : Flat.L2G) =ᵐ[volume] Flat.grad (a s) := fun s hs => by
    simpa [sub_zero] using hαf s hs
  have hαf_cont : ContinuousOn αf (Ico 0 1) := Flat.glue_path_continuousOn ha hαf
  have hαf_close : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖(αf s : Flat.L2G) - (𝒰 s : Flat.L2G)‖ ≤ √Cc * R ^ (-(1 / 2) : ℝ) := fun s hs => by
    simpa [scaled_glue_shift_zero] using
      Flat.glue_path_close ha hR_pos hCc.le hU hαf s hs
  have hαf_van : ∀ s ∈ Ico (0 : ℝ) 1,
      Flat.VanishesOff (ball 0 R) (αf s : Flat.L2G) ∧ Flat.VanishesOff (ball 0 R) (vel (αf s)) :=
    Flat.glue_path_vanishes ha hvel hαf
  have hαf_bound : ∀ s ∈ Ico (0 : ℝ) 1, ‖αf s‖ ≤ Kα * (1 - s) ^ (-(1 / 4) : ℝ) := by
    intro s hs
    have htri : ‖(αf s : Flat.L2G)‖
        ≤ ‖(αf s : Flat.L2G) - (𝒰 s : Flat.L2G)‖ + ‖(𝒰 s : Flat.L2G)‖ := by
      simpa using norm_add_le ((αf s : Flat.L2G) - (𝒰 s : Flat.L2G)) (𝒰 s : Flat.L2G)
    have hRpow : R ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
    have hW : (1 : ℝ) ≤ (1 - s) ^ (-(1 / 4) : ℝ) := Flat.glue_one_le_weight hs (by norm_num)
    have h1 : ‖(αf s : Flat.L2G) - (𝒰 s : Flat.L2G)‖ ≤ √Cc * (1 - s) ^ (-(1 / 4) : ℝ) := by
      calc ‖(αf s : Flat.L2G) - (𝒰 s : Flat.L2G)‖
          ≤ √Cc * R ^ (-(1 / 2) : ℝ) := hαf_close s hs
        _ ≤ √Cc * 1 := mul_le_mul_of_nonneg_left hRpow (Real.sqrt_nonneg _)
        _ = √Cc := mul_one _
        _ ≤ √Cc * (1 - s) ^ (-(1 / 4) : ℝ) := le_mul_of_one_le_right (Real.sqrt_nonneg _) hW
    have h2 : ‖(𝒰 s : Flat.L2G)‖ ≤ Cu * (1 - s) ^ (-(1 / 4) : ℝ) := hU_bound s hs
    calc ‖αf s‖ = ‖(αf s : Flat.L2G)‖ := rfl
      _ ≤ √Cc * (1 - s) ^ (-(1 / 4) : ℝ) + Cu * (1 - s) ^ (-(1 / 4) : ℝ) :=
          htri.trans (add_le_add h1 h2)
      _ = Kα * (1 - s) ^ (-(1 / 4) : ℝ) := by simp only [Kα]; ring
  have hw : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ (1 - s) ^ (-(1 / 4) : ℝ) := fun s hs =>
    Real.rpow_nonneg (sub_pos.mpr hs.2).le _
  let ΘU : ℝ → Flat.Xs univ →L[ℝ] Flat.L32 := fun s =>
    (2 : ℝ) • ((Qf (𝒰 s : Flat.L2G)).comp (Flat.Xs univ).subtypeL)
  let ΘX : ℝ → Flat.Xs univ →L[ℝ] Flat.L32 := fun s =>
    if s ∈ Ico (0 : ℝ) 1 then (2 : ℝ) • ((Qf (αf s : Flat.L2G)).comp (Flat.Xs univ).subtypeL) else 0
  refine ⟨αf, ΘU, ΘX, fun _ _ => rfl, hαf0, hαf_cont, hαf_bound, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s x
    by_cases hs : s ∈ Ico (0 : ℝ) 1
    · simp only [ΘX, ite_eq_left hs]
      exact scaled_vanishesOff_source hQf (hαf_van s hs).1 (hαf_van s hs).2
    · simp only [ΘX, ite_eq_right hs]
      change Flat.VanishesOff (ball 0 R) (0 : Flat.L32)
      filter_upwards [Lp.coeFn_zero E (3 / 2) (volume : Measure E)] with y hy _
      exact hy
  · intro x
    exact (Flat.glue_Q_continuousOn' Qf (continuous_subtypeVal.comp_continuousOn hU.cont)
      continuousOn_const).const_smul (2 : ℝ)
  · intro s hs
    exact scaled_source_opNorm (hU_bound s hs) (hw s hs)
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _))
        (by positivity)).trans hQfC)
  · intro x
    refine ((Flat.glue_Q_continuousOn' Qf (continuous_subtypeVal.comp_continuousOn hαf_cont)
      (continuousOn_const (c := (x : Flat.L2G)))).const_smul (2 : ℝ)).congr fun s hs => ?_
    simp only [ΘX, ite_eq_left hs]
    rfl
  · intro s hs
    simp only [ΘX, ite_eq_left hs]
    exact scaled_source_opNorm (hαf_bound s hs) (hw s hs) hQfC
  · intro s hs
    have hsub : ΘX s - ΘU s = (2 : ℝ) •
        ((Qf ((αf s : Flat.L2G) - (𝒰 s : Flat.L2G))).comp (Flat.Xs univ).subtypeL) := by
      simp only [ΘX, ΘU, ite_eq_left hs]
      rw [map_sub, ContinuousLinearMap.sub_comp]
      exact (smul_sub (2 : ℝ) ((Qf (αf s : Flat.L2G)).comp (Flat.Xs univ).subtypeL)
        ((Qf (𝒰 s : Flat.L2G)).comp (Flat.Xs univ).subtypeL)).symm
    rw [hsub]
    exact (scaled_source_opNorm (hαf_close s hs) (Real.rpow_nonneg hR_pos.le _) le_rfl).trans
      hR_err_close
  · intro s hs x
    simp only [ΘX, ite_eq_left hs]
    rfl

end ClosedNS
