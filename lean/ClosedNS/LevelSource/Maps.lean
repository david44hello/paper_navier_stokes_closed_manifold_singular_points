-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ClosedNS.LevelSource.Upper

/-!
# The source and the term of order zero between the levels, on smooth fields

For smooth solenoidal fields the projections of the source and of a term of order zero are in the
range of the powers of `J`, with preimages bounded by the norms of the preimages of the fields.
Also the extension of bilinear maps from dense sets.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace ClosedNS

open Flat (sobE)

universe u

/-! ### Extension from dense sets -/

section Extension

variable {S S₁ S₂ H : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup S₁] [Module ℝ S₁]
  [AddCommGroup S₂] [Module ℝ S₂] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem levelSource_extend_linear {e : S →ₗ[ℝ] H} (he : DenseRange e) (f : S →ₗ[ℝ] H) {C : ℝ}
    (h : ∀ s, ‖f s‖ ≤ C * ‖e s‖) : ∃ B : H →L[ℝ] H, ∀ s, B (e s) = f s :=
  ⟨f.extendOfNorm e, fun s => LinearMap.extendOfNorm_eq he ⟨C, h⟩ s⟩

theorem levelSource_extend_bilinear {e₁ : S₁ →ₗ[ℝ] H} {e₂ : S₂ →ₗ[ℝ] H} (h₁ : DenseRange e₁)
    (h₂ : DenseRange e₂) (β : S₁ →ₗ[ℝ] S₂ →ₗ[ℝ] H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s t, ‖β s t‖ ≤ C * ‖e₁ s‖ * ‖e₂ t‖) :
    ∃ B : H →L[ℝ] H →L[ℝ] H, ∀ s t, B (e₁ s) (e₂ t) = β s t := by
  have hb : ∀ s t, (β s).extendOfNorm e₂ (e₂ t) = β s t := fun s t =>
    LinearMap.extendOfNorm_eq h₂ ⟨C * ‖e₁ s‖, h s⟩ t
  have hu : ∀ {f g : H →L[ℝ] H}, (∀ t, f (e₂ t) = g (e₂ t)) → f = g := by
    intro f g hfg
    refine ContinuousLinearMap.ext fun x => ?_
    exact congrFun (h₂.equalizer f.continuous g.continuous (funext hfg)) x
  let b : S₁ →ₗ[ℝ] H →L[ℝ] H :=
    { toFun := fun s => (β s).extendOfNorm e₂
      map_add' := fun s s' => hu fun t => by
        rw [_root_.add_apply, hb, hb, hb, map_add, LinearMap.add_apply]
      map_smul' := fun r s => hu fun t => by
        rw [RingHom.id_apply, _root_.smul_apply, hb, hb, map_smul, LinearMap.smul_apply] }
  have hbn : ∀ s, ‖b s‖ ≤ C * ‖e₁ s‖ := fun s =>
    LinearMap.opNorm_extendOfNorm_le h₂ (by positivity) (h s)
  refine ⟨b.extendOfNorm e₁, fun s t => ?_⟩
  rw [LinearMap.extendOfNorm_eq h₁ ⟨C, hbn⟩ s]
  exact hb s t

end Extension

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ E (fun x : M => TangentSpace (𝓡 3) x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-! ### Projections depend linearly on the field -/

variable {𝓜 : EnergyModel M}

theorem levelSource_Rep.add {F K : VF M} (hF : IsSmooth F) (hK : IsSmooth K) {z z' : 𝓜.H}
    (h : levelSource_Rep 𝓜 F z) (h' : levelSource_Rep 𝓜 K z') :
    levelSource_Rep 𝓜 (fun x => F x + K x) (z + z') := fun φ => by
  rw [inner_add_left, h φ, h' φ, levelSource_l2_form.comm (fun x => F x + K x) φ.1,
    levelSource_l2_form.add _ F K φ.2.1 hF hK, levelSource_l2_form.comm F φ.1,
    levelSource_l2_form.comm K φ.1]

theorem levelSource_Rep.smul (r : ℝ) {F : VF M} (hF : IsSmooth F) {z : 𝓜.H}
    (h : levelSource_Rep 𝓜 F z) : levelSource_Rep 𝓜 (fun x => r • F x) (r • z) := fun φ => by
  rw [real_inner_smul_left, h φ, levelSource_l2_form.comm (fun x => r • F x) φ.1,
    levelSource_l2_form.smul r _ F φ.2.1 hF, levelSource_l2_form.comm F φ.1]

/-- The source of two fields. -/
def levelSource_src (u w : VF M) : VF M := fun x => rot w x (u x)

theorem levelSource_src_smooth (u w : Sol M) : IsSmooth (levelSource_src u.1 w.1) :=
  rot_smooth w.2.1 u.1 u.2.1

/-- The preimages of the projections of the source form a bilinear map. -/
theorem levelSource_mk_bilinear {P : 𝓜.H →L[ℝ] 𝓜.H} (hP : Function.Injective P)
    (h : ∀ u w : Sol M, ∃ z, levelSource_Rep 𝓜 (levelSource_src u.1 w.1) (P z)) :
    ∃ β : Sol M →ₗ[ℝ] Sol M →ₗ[ℝ] 𝓜.H, ∀ u w : Sol M,
      levelSource_Rep 𝓜 (levelSource_src u.1 w.1) (P (β u w)) := by
  choose f hf using h
  have hs := levelSource_src_smooth (M := M)
  refine ⟨LinearMap.mk₂ ℝ f (fun u u' w => hP ?_) (fun r u w => hP ?_) (fun u w w' => hP ?_)
    (fun r u w => hP ?_), hf⟩
  · refine (hf (u + u') w).unique ?_
    rw [map_add]
    convert (hf u w).add (hs u w) (hs u' w) (hf u' w) using 1
    funext x
    exact map_add (rot w.1 x) (u.1 x) (u'.1 x)
  · refine (hf (r • u) w).unique ?_
    rw [map_smul]
    convert (hf u w).smul r (hs u w) using 1
    funext x
    exact map_smul (rot w.1 x) r (u.1 x)
  · refine (hf u (w + w')).unique ?_
    rw [map_add]
    convert (hf u w).add (hs u w) (hs u w') (hf u w') using 1
    funext x
    exact congrArg (fun B => B (u.1 x)) (levelSource_rot_add w.2.1 w'.2.1 x)
  · refine (hf u (r • w)).unique ?_
    rw [map_smul]
    convert (hf u w).smul r (hs u w) using 1
    funext x
    exact congrArg (fun B => B (u.1 x)) (levelSource_rot_smul r w.2.1 x)

/-- The preimages of the projections of a term of order zero form a linear map. -/
theorem levelSource_mk_linear {P : 𝓜.H →L[ℝ] 𝓜.H} (hP : Function.Injective P)
    {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hc : SmoothEndo c)
    (h : ∀ u : Sol M, ∃ z, levelSource_Rep 𝓜 (fun x => c x (u.1 x)) (P z)) :
    ∃ ζ : Sol M →ₗ[ℝ] 𝓜.H, ∀ u : Sol M,
      levelSource_Rep 𝓜 (fun x => c x (u.1 x)) (P (ζ u)) := by
  choose f hf using h
  have hs : ∀ u : Sol M, IsSmooth fun x => c x (u.1 x) := fun u => hc u.1 u.2.1
  refine ⟨{ toFun := f, map_add' := fun u u' => hP ?_, map_smul' := fun r u => hP ?_ }, hf⟩
  · refine (hf (u + u')).unique ?_
    rw [map_add]
    convert (hf u).add (hs u) (hs u') (hf u') using 1
    funext x
    exact map_add (c x) (u.1 x) (u'.1 x)
  · refine (hf (r • u)).unique ?_
    rw [RingHom.id_apply, map_smul]
    convert (hf u).smul r (hs u) using 1
    funext x
    exact map_smul (c x) r (u.1 x)

/-! ### Bounds on smooth fields -/

/-- Finitely many charts whose unit balls cover the manifold, with cutoff functions. -/
structure levelSource_IsAtlas {n : ℕ} (p : Fin n → M) (ℓ A : ℝ) (Φ : Fin n → E → M)
    (G : Fin n → E → E →L[ℝ] E) (χ : Fin n → M → ℝ) : Prop where
  chart : ∀ i, IsScaledChart (p i) ℓ 8 A (Φ i) (G i)
  small : A * ℓ * 8 ≤ 1 / 100
  cover : ⋃ i, Φ i '' ball 0 1 = univ
  cut : ∀ i, levelSource_IsCut (Φ i) (χ i)

theorem levelSource_exists_atlas : ∃ (n : ℕ) (p : Fin n → M) (ℓ A : ℝ) (Φ : Fin n → E → M)
    (G : Fin n → E → E →L[ℝ] E) (χ : Fin n → M → ℝ), levelSource_IsAtlas p ℓ A Φ G χ := by
  obtain ⟨n, p, ℓ, A, Φ, G, h1, h2, h3⟩ := exists_atlas (M := M) (θ := 1 / 100) (by norm_num)
  choose χ hχ using fun i => levelSource_exists_cut (h2 i)
  exact ⟨n, p, ℓ, A, Φ, G, χ, h2, h1, h3, hχ⟩

variable {S D : ℝ → 𝓜.V →L[ℝ] 𝓜.V} {J : 𝓜.H →L[ℝ] 𝓜.H} {T N D' : ℝ → 𝓜.H →L[ℝ] 𝓜.H}
  {U : 𝓜.V ≃ₗᵢ[ℝ] 𝓜.H} {n : ℕ} {p : Fin n → M} {ℓ A : ℝ} {Φ : Fin n → E → M}
  {G : Fin n → E → E →L[ℝ] E} {χ : Fin n → M → ℝ}

/-- Bounds in all charts give the preimage of the projection with a bound. -/
theorem levelSource_combine (hF : IsRootFlow J T N D') (hU : ∀ v, 𝓜.j v = J (U v))
    (ha : levelSource_IsAtlas p ℓ A Φ G χ) (m : ℕ) {K : Fin n → ℝ} (hK : ∀ i, 0 ≤ K i) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : VF M, IsSmooth F → ∀ t : ℝ, 0 ≤ t →
      (∀ i, levelSource_loc m (hat ℓ (Φ i) (G i) F) ≤ ENNReal.ofReal (K i * t)) →
      ∃ z : 𝓜.H, levelSource_Rep 𝓜 F ((J ^ m) z) ∧ ‖z‖ ≤ C * t := by
  obtain ⟨C, hC, H⟩ := levelSource_reverse hF hU ha.chart ha.cover m
  have hs : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => hK i
  refine ⟨C * (∑ i, K i + 1), by positivity, fun F hFs t ht h => ?_⟩
  obtain ⟨z, h1, h2⟩ := H F hFs
  refine ⟨z, h1, ?_⟩
  have h3 : ENNReal.ofReal ‖z‖ ≤ ENNReal.ofReal (C * (∑ i, K i * t)) := by
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hK i) ht]
    exact h2.trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => h i))
  have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le
    (Finset.sum_nonneg fun i _ => mul_nonneg (hK i) ht))).1 h3
  rw [← Finset.sum_mul] at h4
  refine h4.trans ?_
  rw [mul_assoc]
  gcongr
  linarith

/-- The bound of a smooth field in the charts by its preimage. -/
theorem levelSource_cut_bound (hS : IsHeat 𝓜 S D) (hF : IsRootFlow J T N D')
    (hU : ∀ v, 𝓜.j v = J (U v)) (ha : levelSource_IsAtlas p ℓ A Φ G χ) (m : ℕ) :
    ∃ K : Fin n → ℝ, (∀ i, 0 < K i) ∧ ∀ (i : Fin n) (u : Sol M) (x : 𝓜.H),
      𝓜.toH u = (J ^ m) x →
      sobE m (levelSource_cut ℓ (Φ i) (G i) (χ i) u.1) ≤ ENNReal.ofReal (K i * ‖x‖) := by
  choose K h1 h2 using fun i => level_chart hS hF hU m (ha.chart i) ha.small (ha.cut i).smooth
    ((ha.cut i).support.trans (image_mono (ball_subset_ball (by norm_num))))
  exact ⟨K, h1, h2⟩

/-- The source between the levels `m` and `m + 1`. -/
theorem levelSource_high (hS : IsHeat 𝓜 S D) (hF : IsRootFlow J T N D')
    (hU : ∀ v, 𝓜.j v = J (U v)) (ha : levelSource_IsAtlas p ℓ A Φ G χ) {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u w : Sol M) (x y : 𝓜.H), 𝓜.toH u = (J ^ m) x →
      𝓜.toH w = (J ^ (m + 1)) y → ∃ z : 𝓜.H,
        levelSource_Rep 𝓜 (levelSource_src u.1 w.1) ((J ^ m) z) ∧ ‖z‖ ≤ C * (‖x‖ * ‖y‖) := by
  obtain ⟨K₁, h1, H1⟩ := levelSource_cut_bound hS hF hU ha m
  obtain ⟨K₂, h2, H2⟩ := levelSource_cut_bound hS hF hU ha (m + 1)
  choose K₃ h3 H3 using fun i => levelSource_source_high (ha.chart i) (ha.cut i) hm
  obtain ⟨C, hC, H⟩ := levelSource_combine hF hU ha m (K := fun i => K₃ i * (K₁ i * K₂ i))
    fun i => (mul_pos (h3 i) (mul_pos (h1 i) (h2 i))).le
  refine ⟨C, hC, fun u w x y hx hy => ?_⟩
  refine H _ (levelSource_src_smooth u w) _ (by positivity) fun i => ?_
  refine (H3 i u.1 w.1 u.2.1 w.2.1).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' (H1 i u x hx) (H2 i w y hy))).trans (le_of_eq ?_)
  have := h1 i
  have := h3 i
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The source in `H`. -/
theorem levelSource_low (hS : IsHeat 𝓜 S D) (hF : IsRootFlow J T N D')
    (hU : ∀ v, 𝓜.j v = J (U v)) (ha : levelSource_IsAtlas p ℓ A Φ G χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u w : Sol M) (x y : 𝓜.H), 𝓜.toH u = (J ^ 1) x →
      𝓜.toH w = (J ^ 2) y → ∃ z : 𝓜.H, levelSource_Rep 𝓜 (levelSource_src u.1 w.1) ((J ^ 0) z) ∧
        ‖z‖ ≤ C * (‖x‖ * (‖J y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ))) := by
  obtain ⟨K₁, h1, H1⟩ := levelSource_cut_bound hS hF hU ha 1
  obtain ⟨K₂, h2, H2⟩ := levelSource_cut_bound hS hF hU ha 2
  choose K₃ h3 H3 using fun i => levelSource_source_low (ha.chart i) (ha.cut i)
  obtain ⟨C, hC, H⟩ := levelSource_combine hF hU ha 0
    (K := fun i => K₃ i * (K₁ i * (K₁ i ^ (1 / 2 : ℝ) * K₂ i ^ (1 / 2 : ℝ))))
    fun i => by have := h1 i; have := h2 i; have := h3 i; positivity
  refine ⟨C, hC, fun u w x y hx hy => ?_⟩
  refine H _ (levelSource_src_smooth u w) _ (by positivity) fun i => ?_
  have := h1 i
  have := h2 i
  have := h3 i
  have e1 : 𝓜.toH w = (J ^ 1) (J y) := by rw [hy, pow_two, pow_one]; rfl
  have r1 := ENNReal.rpow_le_rpow (H1 i w (J y) e1) (z := 1 / 2) (by norm_num)
  have r2 := ENNReal.rpow_le_rpow (H2 i w y hy) (z := 1 / 2) (by norm_num)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.mul_rpow (by positivity) (by positivity)] at r1 r2
  refine (H3 i u.1 w.1 u.2.1 w.2.1).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' (H1 i u x hx) (mul_le_mul' r1 r2))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- A term of order zero at the level `m`. -/
theorem levelSource_zero (hS : IsHeat 𝓜 S D) (hF : IsRootFlow J T N D')
    (hU : ∀ v, 𝓜.j v = J (U v)) (ha : levelSource_IsAtlas p ℓ A Φ G χ)
    {c : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hc : SmoothEndo c) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Sol M) (x : 𝓜.H), 𝓜.toH u = (J ^ m) x → ∃ z : 𝓜.H,
      levelSource_Rep 𝓜 (fun a => c a (u.1 a)) ((J ^ m) z) ∧ ‖z‖ ≤ C * ‖x‖ := by
  obtain ⟨K₁, h1, H1⟩ := levelSource_cut_bound hS hF hU ha m
  choose K₂ h2 H2 using fun i => levelSource_endo_loc (ha.chart i) (ha.cut i) hc m
  obtain ⟨C, hC, H⟩ := levelSource_combine hF hU ha m (K := fun i => K₂ i * K₁ i)
    fun i => (mul_pos (h2 i) (h1 i)).le
  refine ⟨C, hC, fun u x hx => ?_⟩
  refine H _ (hc u.1 u.2.1) _ (norm_nonneg _) fun i => ?_
  refine (H2 i u.1 u.2.1).trans ((mul_le_mul' le_rfl (H1 i u x hx)).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul (h2 i).le, mul_assoc]

/-! ### The preimages of the smooth fields -/

theorem levelSource_pow_add (J : 𝓜.H →L[ℝ] 𝓜.H) (k l : ℕ) (x : 𝓜.H) :
    (J ^ (k + l)) x = (J ^ k) ((J ^ l) x) := by
  rw [pow_add]
  rfl

theorem levelSource_pow_injective (hF : IsRootFlow J T N D') (m : ℕ) :
    Function.Injective (J ^ m : 𝓜.H →L[ℝ] 𝓜.H) := by
  induction m with
  | zero => intro x y h; simpa using h
  | succ m ih =>
    intro x y h
    rw [pow_succ] at h
    exact hF.J_injective (ih h)

/-- The preimage under `J^m` as a linear map on the smooth fields, with dense range. -/
theorem levelSource_exists_preimage (hS : IsHeat 𝓜 S D) (hF : IsRootFlow J T N D')
    (hU : ∀ v, 𝓜.j v = J (U v)) (m : ℕ) : ∃ e : Sol M →ₗ[ℝ] 𝓜.H,
      (∀ u, 𝓜.toH u = (J ^ m) (e u)) ∧ DenseRange e := by
  choose f hf using fun u => sol_mem_range hS hF hU u m
  have hi := levelSource_pow_injective hF m
  refine ⟨{ toFun := f
            map_add' := fun u v => hi (by rw [← hf, map_add, map_add, ← hf, ← hf])
            map_smul' := fun r u => hi (by
              rw [← hf, map_smul, RingHom.id_apply, map_smul, ← hf]) }, hf, ?_⟩
  refine (level_dense hS hF hU m).mono ?_
  rintro x ⟨u, hu⟩
  exact ⟨u, hi ((hf u).symm.trans hu)⟩

end ClosedNS
