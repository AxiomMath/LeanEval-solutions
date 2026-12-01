module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.StarIdem
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.FixedPieceData
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.AlgIso

/-!
# O2a: hyperbolic pairs of the same type are isometric

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 (pieces "paired totally isotropic": the tag `0`
case of `formInv`).

If `e ≠ f = e*` are primitive idempotents of `C`, then `V_e`, `V_f` are totally isotropic and
perfectly paired by `B`; `F_f ≅ F_e` via `*`.  The pair `(V_e ⊕ V_f)` is determined up to
isometry intertwining the `C`-actions by `(d, m)` alone (choose an `F_e`-basis of `V_e`; the
pairing then determines `V_f` up to `C_GL(C)`): `exists_pieceIso_pair`.  General linear algebra
used: over a finite field a pairing with trivial right kernel between equal-dimensional spaces
realises every functional (`exists_eq_of_dual`) and a linear iso `φ : W₁ ≃ W₁'` has a transposed
map on the partner space (`exists_transpose_map`).

## References

* Hyperbolic planes / Witt decomposition: Witt's extension theorem (E. Witt, 1937);
  P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups*, Chapter 2.
* M. Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984).
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]
  {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

section Dual

variable {σ : K →+* K}

/-- Over a finite field, a perfect-on-one-side pairing of equal-dimensional spaces realises every
functional. -/
theorem exists_eq_of_dual {W₁ W₂ : Type*} [AddCommGroup W₁] [Module K W₁] [Module.Finite K W₁]
    [AddCommGroup W₂] [Module K W₂] [Module.Finite K W₂]
    (Q : W₁ →ₗ[K] W₂ →ₛₗ[σ] K) (hinj : ∀ w, (∀ x, Q x w = 0) → w = 0)
    (hdim : Module.finrank K W₁ = Module.finrank K W₂) (ℓ : W₁ →ₗ[K] K) :
    ∃ w, ∀ x, Q x w = ℓ x := by
  have hT : Function.Injective (Q.flip) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    exact hinj w fun x => by simpa using LinearMap.congr_fun hw x
  have : Finite W₁ := Module.finite_of_finite K
  have : Finite W₂ := Module.finite_of_finite K
  have : Finite (W₁ →ₗ[K] K) := Module.finite_of_finite K
  have := Fintype.ofFinite W₁
  have := Fintype.ofFinite W₂
  have := Fintype.ofFinite (W₁ →ₗ[K] K)
  have hcard : Nat.card (W₁ →ₗ[K] K) = Nat.card W₂ := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := K) (V := W₁ →ₗ[K] K),
      Module.card_eq_pow_finrank (K := K) (V := W₂)]
    have := Subspace.dual_finrank_eq (K := K) (V := W₁)
    rw [← hdim]; exact congrArg _ this
  obtain ⟨w, hw⟩ := (Function.Injective.bijective_of_nat_card_le hT (le_of_eq hcard)).2 ℓ
  exact ⟨w, fun x => by rw [← hw]; rfl⟩

/-- **Transposed maps.**  If `Q` is a pairing realising all functionals and `P` is any pairing,
then each `φ : W₁ ≃ W₁'` has a transpose `γ : W₂ → W₂'` with `Q (φ x) (γ y) = P x y`. -/
theorem exists_transpose_map {W₁ W₂ W₁' W₂' : Type*} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] [AddCommGroup W₁'] [Module K W₁'] [AddCommGroup W₂']
    [Module K W₂'] (hσ : Function.Bijective σ)
    (Q : W₁' →ₗ[K] W₂' →ₛₗ[σ] K) (hinj : ∀ w, (∀ x, Q x w = 0) → w = 0)
    (hsurj : ∀ ℓ : W₁' →ₗ[K] K, ∃ w, ∀ x, Q x w = ℓ x)
    (P : W₁ →ₗ[K] W₂ →ₛₗ[σ] K) (φ : W₁ ≃ₗ[K] W₁') :
    ∃ γ : W₂ →ₗ[K] W₂', ∀ x y, Q (φ x) (γ y) = P x y := by
  choose w hw using fun y : W₂ => hsurj ((P.flip y) ∘ₗ φ.symm.toLinearMap)
  have hw' : ∀ y x, Q (φ x) (w y) = P x y := fun y x => by
    simpa using hw y (φ x)
  refine ⟨{ toFun := w, map_add' := ?_, map_smul' := ?_ }, fun x y => hw' y x⟩
  · intro y y'
    apply sub_eq_zero.1 (hinj _ fun x => ?_)
    obtain ⟨x, rfl⟩ := φ.surjective x
    simp [hw', map_sub, map_add]
  · intro a y
    apply sub_eq_zero.1 (hinj _ fun x => ?_)
    obtain ⟨x, rfl⟩ := φ.surjective x
    simp [hw', map_sub, map_smulₛₗ]

end Dual

section Adj

variable {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-- If `X'` is the adjoint of `X` and `X' * Y = 0`, then `B (X u) (Y v) = 0` for all `u, v`. -/
theorem IsAdj.apply_eq_zero {X X' Y : Matrix ι ι K} (h : IsAdj B X X') (hXY : X' * Y = 0)
    (u v : ι → K) : B (X *ᵥ u) (Y *ᵥ v) = 0 := by
  rw [h, Matrix.mulVec_mulVec, hXY, Matrix.zero_mulVec, map_zero]

/-- Adjoints add: `X' + Y'` is an adjoint of `X + Y`. -/
theorem IsAdj.add' {X X' Y Y' : Matrix ι ι K} (h : IsAdj B X X') (h' : IsAdj B Y Y') :
    IsAdj B (X + Y) (X' + Y') := by
  intro u v
  simp only [Matrix.add_mulVec, map_add, LinearMap.add_apply, h u v, h' u v]

/-- Adjoints multiply in reverse order: `Y' * X'` is an adjoint of `X * Y`. -/
theorem IsAdj.mul' {X X' Y Y' : Matrix ι ι K} (h : IsAdj B X X') (h' : IsAdj B Y Y') :
    IsAdj B (X * Y) (Y' * X') := by
  intro u v
  rw [← Matrix.mulVec_mulVec, h, h', Matrix.mulVec_mulVec]

variable {C : Subalgebra K (Matrix ι ι K)}

/-- A vector of `fV` orthogonal to all of `eV` vanishes (`f = e*`). -/
theorem eq_zero_of_pair_perp (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    (hC : IsRedComm C) (s : IsStarStable B C) {e f : Matrix ι ι K} (he : IsPrimIdem C e)
    (hf : IsPrimIdem C f) (a : IsAdj B e f) {w : ι → K} (hw : f *ᵥ w = w)
    (h : ∀ x, B (e *ᵥ x) w = 0) : w = 0 := by
  obtain ⟨ε, hs⟩ := id hB
  have hσ : Function.Bijective σ := Function.Involutive.bijective hs.invol
  refine right_nondeg hnd hσ.1 fun u => ?_
  have hsum : u = ∑ g ∈ primIdems C, g *ᵥ u := by
    rw [← Matrix.sum_mulVec, sum_primIdems hC, Matrix.one_mulVec]
  rw [hsum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun g hg => ?_
  have hg' := mem_primIdems.1 hg
  by_cases hge : g = e
  · subst hge; exact h u
  · obtain ⟨g', hg'p, hga⟩ := exists_adj_primIdem hB hnd hC s hg'
    have hne : g' ≠ f := by
      rintro rfl
      exact hge (IsAdj.unique hB hnd (IsAdj.symm hs hga) (IsAdj.symm hs a))
    have hmul : g' * f = 0 := IsPrimIdem.mul_eq_zero hC hg'p hf hne
    calc B (g *ᵥ u) w = B (g *ᵥ u) (f *ᵥ w) := by rw [hw]
      _ = 0 := hga.apply_eq_zero hmul u w

/-- Extending an `e`-part `a₀` of an element of `C` (with `e`-part `ĉ₀` of its adjoint) to an element
`x` of `C` with adjoint `ĉ`, acting as prescribed on `eV`. -/
theorem exists_extend {ε : K} (hs : SymmData B ε) (hC : IsRedComm C) (s : IsStarStable B C)
    {e f : Matrix ι ι K} (he : IsPrimIdem C e) (hf : IsPrimIdem C f) (a : IsAdj B e f)
    (hfe : f * e = 0) {a₀ ĉ₀ : Matrix ι ι K} (ha₀ : a₀ ∈ C) (hĉ₀ : ĉ₀ ∈ C) :
    ∃ x ĉ, x ∈ C ∧ ĉ ∈ C ∧ IsAdj B x ĉ ∧ (∀ w, e *ᵥ w = w → x *ᵥ w = a₀ *ᵥ w) ∧
      (∀ w, e *ᵥ w = w → ĉ *ᵥ w = ĉ₀ *ᵥ w) := by
  obtain ⟨k, hkC, hk⟩ := s a₀ ha₀
  obtain ⟨d, hdC, hd⟩ := s ĉ₀ hĉ₀
  have hk' : IsAdj B a₀ k := hk
  have hd' : IsAdj B ĉ₀ d := hd
  have hfw : ∀ w, e *ᵥ w = w → f *ᵥ w = 0 := fun w hw => by
    calc f *ᵥ w = f *ᵥ (e *ᵥ w) := by rw [hw]
      _ = 0 := by rw [Matrix.mulVec_mulVec, hfe, Matrix.zero_mulVec]
  refine ⟨e * a₀ + f * d, k * f + ĉ₀ * e, C.add_mem (C.mul_mem he.1 ha₀) (C.mul_mem hf.1 hdC),
    C.add_mem (C.mul_mem hkC hf.1) (C.mul_mem hĉ₀ he.1),
    IsAdj.add' (IsAdj.mul' a hk') (IsAdj.mul' (IsAdj.symm hs a) (IsAdj.symm hs hd')),
    fun w hw => ?_, fun w hw => ?_⟩
  · rw [Matrix.add_mulVec, hC.1 e he.1 a₀ ha₀, hC.1 f hf.1 d hdC, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hfw w hw, hw]
    simp
  · rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfw w hw, hw]
    simp

end Adj

/-- **Hyperbolic pieces**, with the extra information that `g` intertwines `e₁` and `e₂`. -/
theorem exists_pieceIso_pair' (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {C₁ C₂ : Subalgebra K (Matrix ι ι K)} (h₁ : IsRedComm C₁) (h₂ : IsRedComm C₂)
    (s₁ : IsStarStable B C₁) (s₂ : IsStarStable B C₂) {e₁ f₁ e₂ f₂ : Matrix ι ι K}
    (he₁ : IsPrimIdem C₁ e₁) (hf₁ : IsPrimIdem C₁ f₁) (he₂ : IsPrimIdem C₂ e₂)
    (hf₂ : IsPrimIdem C₂ f₂) (a₁ : IsAdj B e₁ f₁) (a₂ : IsAdj B e₂ f₂) (n₁ : f₁ ≠ e₁) (n₂ : f₂ ≠ e₂)
    (hd : idemFieldDim C₁ e₁ = idemFieldDim C₂ e₂) (hm : idemMult e₁ = idemMult e₂) :
    ∃ g, PieceIso B C₁ C₂ (e₁ + f₁) (e₂ + f₂) g ∧ ∀ u, g (e₁ *ᵥ u) = e₂ *ᵥ g u := by
  obtain ⟨ε, hs⟩ := id hB
  have hσ : Function.Bijective σ := Function.Involutive.bijective hs.invol
  have hef₁ : e₁ * f₁ = 0 := IsPrimIdem.mul_eq_zero h₁ he₁ hf₁ n₁.symm
  have hfe₁ : f₁ * e₁ = 0 := IsPrimIdem.mul_eq_zero h₁ hf₁ he₁ n₁
  have hef₂ : e₂ * f₂ = 0 := IsPrimIdem.mul_eq_zero h₂ he₂ hf₂ n₂.symm
  have hfe₂ : f₂ * e₂ = 0 := IsPrimIdem.mul_eq_zero h₂ hf₂ he₂ n₂
  have hee₁ : e₁ * e₁ = e₁ := he₁.2.2.1
  have hff₁ : f₁ * f₁ = f₁ := hf₁.2.2.1
  have hee₂ : e₂ * e₂ = e₂ := he₂.2.2.1
  have hff₂ : f₂ * f₂ = f₂ := hf₂.2.2.1
  have hmv : ∀ (a b : Matrix ι ι K) w, a *ᵥ (b *ᵥ w) = (a * b) *ᵥ w := fun a b w =>
    Matrix.mulVec_mulVec w a b
  -- field data
  obtain ⟨F₁, _, _, _, ρ₁, hd₁, hρ₁, hρ₁'⟩ := exists_fieldData h₁ he₁
  obtain ⟨F₂, _, _, _, ρ₂, hd₂, hρ₂, hρ₂'⟩ := exists_fieldData h₂ he₂
  let ψ : F₁ ≃ₐ[K] F₂ := finiteFieldAlgEquiv K F₁ F₂ (hd₁.trans (hd.trans hd₂.symm))
  obtain ⟨φ, hφ⟩ := exists_semilinear_equiv ρ₁ ρ₂ ψ
    (by rw [← idemMult_eq_finrank, ← idemMult_eq_finrank]; exact hm)
  let pr : ∀ e : Matrix ι ι K, (ι → K) →ₗ[K] idemRange e := fun e =>
    (Matrix.mulVecLin e).codRestrict (idemRange e) fun u => ⟨u, rfl⟩
  have hpr : ∀ e u, ((pr e u : idemRange e) : ι → K) = e *ᵥ u := fun e u => rfl
  have hidem : ∀ (e : Matrix ι ι K), e * e = e → ∀ w : idemRange e,
      e *ᵥ (w : ι → K) = w := by
    intro e hee w
    obtain ⟨v, hv⟩ := w.2
    rw [← hv]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hee]
  have hprid : ∀ e : Matrix ι ι K, e * e = e → ∀ w : idemRange e, pr e (w : ι → K) = w :=
    fun e hee w => Subtype.ext (by rw [hpr]; exact hidem e hee w)
  -- the transpose map
  have hdimf : Module.finrank K (idemRange e₂) = Module.finrank K (idemRange f₂) := by
    rw [← idemMult_eq_finrank, ← idemMult_eq_finrank]
    exact (idemInv_adj hB hnd h₂ s₂ he₂ hf₂ a₂).2
  let Q : idemRange e₂ →ₗ[K] idemRange f₂ →ₛₗ[σ] K := B.domRestrict₁₂ _ _
  let P : idemRange e₁ →ₗ[K] idemRange f₁ →ₛₗ[σ] K := B.domRestrict₁₂ _ _
  have hinjQ : ∀ w, (∀ x, Q x w = 0) → w = 0 := by
    intro w hw
    apply Subtype.ext
    refine eq_zero_of_pair_perp hB hnd h₂ s₂ he₂ hf₂ a₂ (hidem f₂ hff₂ w) fun x => ?_
    have := hw (pr e₂ x)
    exact this
  obtain ⟨γ, hγ⟩ := exists_transpose_map hσ Q hinjQ
    (exists_eq_of_dual Q hinjQ hdimf) P φ
  have hγ' : ∀ (x : idemRange e₁) (y : idemRange f₁),
      B (φ x : ι → K) (γ y : ι → K) = B (x : ι → K) (y : ι → K) := fun x y => hγ x y
  let ge : (ι → K) →ₗ[K] (ι → K) := (idemRange e₂).subtype ∘ₗ φ.toLinearMap ∘ₗ pr e₁
  let gf : (ι → K) →ₗ[K] (ι → K) := (idemRange f₂).subtype ∘ₗ γ ∘ₗ pr f₁
  have hge : ∀ u, ge u = (φ (pr e₁ u) : ι → K) := fun _ => rfl
  have hgf : ∀ u, gf u = (γ (pr f₁ u) : ι → K) := fun _ => rfl
  -- basic facts
  have ge_e : ∀ u, e₂ *ᵥ ge u = ge u := fun u => hidem e₂ hee₂ _
  have ge_f : ∀ u, f₂ *ᵥ ge u = 0 := fun u => by
    rw [← ge_e u, hmv, hfe₂, Matrix.zero_mulVec]
  have gf_f : ∀ u, f₂ *ᵥ gf u = gf u := fun u => hidem f₂ hff₂ _
  have gf_e : ∀ u, e₂ *ᵥ gf u = 0 := fun u => by
    rw [← gf_f u, hmv, hef₂, Matrix.zero_mulVec]
  have pr_s : ∀ (e : Matrix ι ι K), e * e = e → ∀ u, pr e (e *ᵥ u) = pr e u := fun e hee u =>
    Subtype.ext (by rw [hpr, hpr, hmv, hee])
  have pr_z : ∀ (e f : Matrix ι ι K), e * f = 0 → ∀ u, pr e (f *ᵥ u) = 0 := fun e f h u =>
    Subtype.ext (by rw [hpr, hmv, h, Matrix.zero_mulVec]; rfl)
  have ge_s : ∀ u, ge (e₁ *ᵥ u) = ge u := fun u => by rw [hge, hge, pr_s e₁ hee₁]
  have ge_z : ∀ u, ge (f₁ *ᵥ u) = 0 := fun u => by rw [hge, pr_z e₁ f₁ hef₁, φ.map_zero]; rfl
  have gf_s : ∀ u, gf (f₁ *ᵥ u) = gf u := fun u => by rw [hgf, hgf, pr_s f₁ hff₁]
  have gf_z : ∀ u, gf (e₁ *ᵥ u) = 0 := fun u => by rw [hgf, pr_z f₁ e₁ hfe₁, γ.map_zero]; rfl
  have hBeg : ∀ u v, B (ge u) (gf v) = B (e₁ *ᵥ u) (f₁ *ᵥ v) := fun u v => by
    rw [hge, hgf, hγ']; rfl
  have iso_e₁ : ∀ u v, B (e₁ *ᵥ u) (e₁ *ᵥ v) = 0 := fun u v => a₁.apply_eq_zero hfe₁ u v
  have iso_f₁ : ∀ u v, B (f₁ *ᵥ u) (f₁ *ᵥ v) = 0 := fun u v =>
    (IsAdj.symm hs a₁).apply_eq_zero hef₁ u v
  have iso_e₂ : ∀ u v, B (e₂ *ᵥ u) (e₂ *ᵥ v) = 0 := fun u v => a₂.apply_eq_zero hfe₂ u v
  have iso_f₂ : ∀ u v, B (f₂ *ᵥ u) (f₂ *ᵥ v) = 0 := fun u v =>
    (IsAdj.symm hs a₂).apply_eq_zero hef₂ u v
  have iso_ge : ∀ u v, B (ge u) (ge v) = 0 := fun u v => by
    have := iso_e₂ (ge u) (ge v); rwa [ge_e, ge_e] at this
  have iso_gf : ∀ u v, B (gf u) (gf v) = 0 := fun u v => by
    have := iso_f₂ (gf u) (gf v); rwa [gf_f, gf_f] at this
  have ge_surj : ∀ x, ∃ y, ge y = e₂ *ᵥ x := fun x => by
    obtain ⟨z, hz⟩ : ∃ z : idemRange e₁, φ z = ⟨e₂ *ᵥ x, x, rfl⟩ := φ.surjective _
    refine ⟨(z : ι → K), ?_⟩
    rw [hge, hprid e₁ hee₁, hz]
  have M1 : ∀ a ∈ C₁, ∃ a' ∈ C₂, ∀ u, ge (a *ᵥ u) = a' *ᵥ ge u := by
    intro a ha
    obtain ⟨cb, hcb⟩ := hρ₁ a ha
    obtain ⟨a', ha', hh⟩ := hρ₂' (ψ cb)
    refine ⟨a', ha', fun u => ?_⟩
    have hl : pr e₁ (a *ᵥ u) = ρ₁ cb (pr e₁ u) := Subtype.ext (by
      rw [hpr, hcb, hpr, hmv, hmv, h₁.1 e₁ he₁.1 a ha])
    rw [hge, hge, hl, hφ, hh]
  have M2 : ∀ a' ∈ C₂, ∃ a ∈ C₁, ∀ u, ge (a *ᵥ u) = a' *ᵥ ge u := by
    intro a' ha'
    obtain ⟨cb, hcb⟩ := hρ₂ a' ha'
    obtain ⟨a, ha, hh⟩ := hρ₁' (ψ.symm cb)
    refine ⟨a, ha, fun u => ?_⟩
    have hl : pr e₁ (a *ᵥ u) = ρ₁ (ψ.symm cb) (pr e₁ u) := Subtype.ext (by
      rw [hpr, hh, hpr, hmv, hmv, h₁.1 e₁ he₁.1 a ha])
    rw [hge, hge, hl, hφ, AlgEquiv.apply_symm_apply, hcb]
  have hmext : ∀ a a₀ a', a ∈ C₁ → (∀ w, e₁ *ᵥ w = w → a *ᵥ w = a₀ *ᵥ w) →
      (∀ u, ge (a₀ *ᵥ u) = a' *ᵥ ge u) → ∀ u, ge (a *ᵥ u) = a' *ᵥ ge u := by
    intro a a₀ a' ha h1 h2 u
    have hc : e₁ *ᵥ (a *ᵥ u) = a *ᵥ (e₁ *ᵥ u) := by
      rw [hmv, hmv, h₁.1 e₁ he₁.1 a ha]
    calc ge (a *ᵥ u) = ge (e₁ *ᵥ (a *ᵥ u)) := (ge_s _).symm
      _ = ge (a *ᵥ (e₁ *ᵥ u)) := by rw [hc]
      _ = ge (a₀ *ᵥ (e₁ *ᵥ u)) := by rw [h1 _ (by rw [hmv, hee₁])]
      _ = a' *ᵥ ge (e₁ *ᵥ u) := h2 _
      _ = a' *ᵥ ge u := by rw [ge_s]
  have hL : ∀ c ĉ c' ĉ', c ∈ C₁ → ĉ ∈ C₁ → c' ∈ C₂ → ĉ' ∈ C₂ → IsAdj B c ĉ → IsAdj B c' ĉ' →
      (∀ u, ge (ĉ *ᵥ u) = ĉ' *ᵥ ge u) → ∀ u, gf (c *ᵥ u) = c' *ᵥ gf u := by
    intro c ĉ c' ĉ' hc hĉ hc' hĉ' hcĉ hc'ĉ' hm u
    have hfc' : f₂ *ᵥ (gf (c *ᵥ u) - c' *ᵥ gf u) = gf (c *ᵥ u) - c' *ᵥ gf u := by
      rw [Matrix.mulVec_sub, gf_f, hmv, h₂.1 f₂ hf₂.1 c' hc', ← hmv, gf_f]
    refine sub_eq_zero.1 (eq_zero_of_pair_perp hB hnd h₂ s₂ he₂ hf₂ a₂ hfc' fun x => ?_)
    obtain ⟨y, hy⟩ := ge_surj x
    have k1 : f₁ *ᵥ (c *ᵥ u) = c *ᵥ (f₁ *ᵥ u) := by
      rw [hmv, hmv, h₁.1 f₁ hf₁.1 c hc]
    have k2 : ĉ *ᵥ (e₁ *ᵥ y) = e₁ *ᵥ (ĉ *ᵥ y) := by
      rw [hmv, hmv, h₁.1 e₁ he₁.1 ĉ hĉ]
    have t1 := IsAdj.symm hs hc'ĉ' (ge y) (gf u)
    have t2 := IsAdj.symm hs hcĉ (e₁ *ᵥ y) (f₁ *ᵥ u)
    rw [← hy, map_sub, hBeg, ← t1, ← hm y, hBeg, k1, ← t2, k2, sub_self]
  refine ⟨ge + gf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u
    simp only [LinearMap.add_apply, Matrix.add_mulVec, map_add, ge_s, ge_z, gf_s, gf_z,
      add_zero, zero_add]
  · intro u
    simp only [LinearMap.add_apply, Matrix.add_mulVec, Matrix.mulVec_add, ge_e, ge_f, gf_f, gf_e,
      add_zero, zero_add]
  · intro u v
    have h1 : B (ge u) (gf v) = B (e₁ *ᵥ u) (f₁ *ᵥ v) := hBeg u v
    have h2 : B (gf u) (ge v) = B (f₁ *ᵥ u) (e₁ *ᵥ v) := by
      rw [hs.symm (ge v) (gf u), hBeg v u, hs.symm (e₁ *ᵥ v) (f₁ *ᵥ u)]
    simp only [LinearMap.add_apply, map_add, Matrix.add_mulVec, iso_ge, iso_gf, iso_e₁, iso_f₁,
      h1, h2, zero_add, add_zero]
  · intro x hx h0
    rw [LinearMap.add_apply] at h0
    have hge0 : ge x = 0 := by
      have := congrArg (fun z => e₂ *ᵥ z) h0
      simpa [Matrix.mulVec_add, ge_e, gf_e] using this
    have hgf0 : gf x = 0 := by
      have := congrArg (fun z => f₂ *ᵥ z) h0
      simpa [Matrix.mulVec_add, ge_f, gf_f] using this
    have h1 : e₁ *ᵥ x = 0 := by
      have h3 : φ (pr e₁ x) = 0 := Subtype.ext (by rw [← hge]; exact hge0)
      have h4 : pr e₁ x = 0 := φ.injective (by rw [h3, φ.map_zero])
      have := congrArg Subtype.val h4
      rwa [hpr] at this
    have h2 : f₁ *ᵥ x = 0 := by
      refine eq_zero_of_pair_perp hB hnd h₁ s₁ he₁ hf₁ a₁ (by rw [hmv, hff₁]) fun y => ?_
      rw [← hBeg, hgf0, map_zero]
    rw [← hx, Matrix.add_mulVec, h1, h2, add_zero]
  · intro c hc
    obtain ⟨ĉ, hĉ, hadj⟩ := s₁ c hc
    obtain ⟨c₀, hc₀, hm₀⟩ := M1 c hc
    obtain ⟨ĉ₀, hĉ₀, hm₀'⟩ := M1 ĉ hĉ
    obtain ⟨x, ĉ', hx, hĉ', hadj', h1, h2⟩ := exists_extend hs h₂ s₂ he₂ hf₂ a₂ hfe₂ hc₀ hĉ₀
    have hmL : ∀ u, ge (ĉ *ᵥ u) = ĉ' *ᵥ ge u := fun u => by rw [hm₀', h2 _ (ge_e u)]
    have hmE : ∀ u, ge (c *ᵥ u) = x *ᵥ ge u := fun u => by rw [hm₀, h1 _ (ge_e u)]
    refine ⟨x, hx, fun u => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, Matrix.mulVec_add, hmE,
      hL c ĉ x ĉ' hc hĉ hx hĉ' hadj hadj' hmL]
  · intro c' hc'
    obtain ⟨ĉ', hĉ', hadj'⟩ := s₂ c' hc'
    obtain ⟨c₀, hc₀, hm₀⟩ := M2 c' hc'
    obtain ⟨ĉ₀, hĉ₀, hm₀'⟩ := M2 ĉ' hĉ'
    obtain ⟨x, ĉ, hx, hĉ, hadj, h1, h2⟩ := exists_extend hs h₁ s₁ he₁ hf₁ a₁ hfe₁ hc₀ hĉ₀
    have hmL := hmext ĉ ĉ₀ ĉ' hĉ h2 hm₀'
    have hmE := hmext x c₀ c' hx h1 hm₀
    refine ⟨x, hx, fun u => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, Matrix.mulVec_add, hmE,
      hL x ĉ c' ĉ' hx hĉ hc' hĉ' hadj hadj' hmL]
  · intro u
    simp only [LinearMap.add_apply, Matrix.add_mulVec, Matrix.mulVec_add, ge_s, gf_z, ge_e, gf_e,
      add_zero, zero_add]

/-- **Hyperbolic pieces.** -/
theorem exists_pieceIso_pair (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {C₁ C₂ : Subalgebra K (Matrix ι ι K)} (h₁ : IsRedComm C₁) (h₂ : IsRedComm C₂)
    (s₁ : IsStarStable B C₁) (s₂ : IsStarStable B C₂) {e₁ f₁ e₂ f₂ : Matrix ι ι K}
    (he₁ : IsPrimIdem C₁ e₁) (hf₁ : IsPrimIdem C₁ f₁) (he₂ : IsPrimIdem C₂ e₂)
    (hf₂ : IsPrimIdem C₂ f₂) (a₁ : IsAdj B e₁ f₁) (a₂ : IsAdj B e₂ f₂) (n₁ : f₁ ≠ e₁) (n₂ : f₂ ≠ e₂)
    (hd : idemFieldDim C₁ e₁ = idemFieldDim C₂ e₂) (hm : idemMult e₁ = idemMult e₂) :
    ∃ g, PieceIso B C₁ C₂ (e₁ + f₁) (e₂ + f₂) g :=
  (exists_pieceIso_pair' hB hnd h₁ h₂ s₁ s₂ he₁ hf₁ he₂ hf₂ a₁ a₂ n₁ n₂ hd hm).imp
    fun _ h => h.1

end NikolovSegal.MS.Forms
