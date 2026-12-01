module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.StarIdem
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.FixedPieceData

/-!
# O2a: self-adjoint (fixed) pieces of the same type are isometric

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 (pieces `V_e` with `e = e*`, the tag `1`/`2` cases of
`formInv`; main result `exists_pieceIso_fixed`).

If `e` is a primitive idempotent of `C` with `e* = e` then `B|V_e = Tr_{F_e/K} ∘ h_e` for a
nondegenerate `F_e`-form `h_e` (alternating if `*` is trivial on `F_e`; `τ`-hermitian, or
skew-hermitian, if `*` is the involution `τ` of `F_e`).  Over finite fields these have a single
isometry class for fixed `(F_e, τ, dim)` (`FormsWitt.hermitian_equiv`, `alternating_equiv`), so
the data `(d, m, tag)` determine the piece up to an isometry intertwining the field actions.

## Source

The classification of forms over finite fields is taken from team 27's `FormsWitt.lean`
(`Submission/NSExtra/ClassicalForms/FormsWitt.lean`); the abstract part is in `FixedPieceAbs`, the field
data in `FixedPieceData`.

## References

* C. T. C. Wall, *On the conjugacy classes in the unitary, symplectic and orthogonal groups*,
  J. Austral. Math. Soc. 3 (1963) (classification of forms over finite fields).
* M. Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984);
  P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups*, Chapter 4.
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]
  {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-- **Fixed pieces.**  Two self-adjoint primitive idempotents with the same `(d, m, tag)` have
a `PieceIso` between them. -/
theorem exists_pieceIso_fixed (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {C₁ C₂ : Subalgebra K (Matrix ι ι K)} (h₁ : IsRedComm C₁) (h₂ : IsRedComm C₂)
    (s₁ : IsStarStable B C₁) (s₂ : IsStarStable B C₂) {e₁ e₂ : Matrix ι ι K}
    (he₁ : IsPrimIdem C₁ e₁) (he₂ : IsPrimIdem C₂ e₂) (a₁ : IsAdj B e₁ e₁) (a₂ : IsAdj B e₂ e₂)
    (hd : idemFieldDim C₁ e₁ = idemFieldDim C₂ e₂) (hm : idemMult e₁ = idemMult e₂)
    (ht : idemTag B C₁ e₁ = idemTag B C₂ e₂) :
    ∃ g, PieceIso B C₁ C₂ e₁ e₂ g := by
  obtain ⟨F₁, _, _, _, ρ₁, hd₁, hρ₁, hρ₁'⟩ := exists_fieldData h₁ he₁
  obtain ⟨F₂, _, _, _, ρ₂, hd₂, hρ₂, hρ₂'⟩ := exists_fieldData h₂ he₂
  obtain ⟨τ₁, hτ₁, hτK₁, ad₁, ht₁⟩ := exists_adjInvol hB.isSymmForm hnd h₁ s₁ he₁ a₁ ρ₁ hρ₁ hρ₁'
  obtain ⟨τ₂, hτ₂, hτK₂, ad₂, ht₂⟩ := exists_adjInvol hB.isSymmForm hnd h₂ s₂ he₂ a₂ ρ₂ hρ₂ hρ₂'
  have hn₁ := formOn_nondeg hB hnd he₁.2.2.1 a₁
  have hn₂ := formOn_nondeg hB hnd he₂.2.2.1 a₂
  have t₁ := idemTag_ne_zero_of_adj hnd he₁ a₁
  have t₂ := idemTag_ne_zero_of_adj hnd he₂ a₂
  have hτiff : τ₁ = RingHom.id F₁ ↔ τ₂ = RingHom.id F₂ := by
    have key : ∀ (C : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K), idemTag B C e ≠ 0 →
        (idemTag B C e = 1 ↔ ∀ x ∈ C, ∀ u v,
          B (x *ᵥ (e *ᵥ u)) (e *ᵥ v) = B (e *ᵥ u) (x *ᵥ (e *ᵥ v))) := by
      intro C e h0
      classical
      unfold idemTag at h0 ⊢
      by_cases hi : ∀ u v, B (e *ᵥ u) (e *ᵥ v) = 0
      · simp [hi] at h0
      · by_cases hc : ∀ x ∈ C, ∀ u v, B (x *ᵥ (e *ᵥ u)) (e *ᵥ v) = B (e *ᵥ u) (x *ᵥ (e *ᵥ v))
        · simp [hi, hc]
        · simp [hi, hc]
    rw [ht₁, ht₂, ← key C₁ e₁ t₁, ← key C₂ e₂ t₂, ht]
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_comm_invol τ₁ τ₂ hτ₁ hτ₂ (hd₁.trans (hd.trans hd₂.symm)) hτiff
  obtain ⟨g₀, hg₀, hiso⟩ := exists_isom_semilinear ρ₁ ρ₂ τ₁ τ₂ hτ₁ hτ₂ hτK₁ (formOn B e₁)
    (formOn B e₂) hn₁.2 hn₂.2 hn₁.1 hn₂.1 ad₁ ad₂ ψ hψ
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
  let g : (ι → K) →ₗ[K] (ι → K) := (idemRange e₂).subtype ∘ₗ (g₀ : _ →ₗ[K] _) ∘ₗ pr e₁
  have hg : ∀ u, g u = ((g₀ (pr e₁ u) : idemRange e₂) : ι → K) := fun u => rfl
  have hlink : ∀ (C : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K) (hC : IsRedComm C) (he : e ∈ C)
      {F : Type} [Field F] [Algebra K F] (ρ : F →ₐ[K] Module.End K (idemRange e)) (c : F)
      (x : Matrix ι ι K), x ∈ C → (∀ w, (ρ c w : ι → K) = x *ᵥ (w : ι → K)) →
      ∀ u, pr e (x *ᵥ u) = ρ c (pr e u) := by
    intro C e hC he F _ _ ρ c x hx hρ u
    apply Subtype.ext
    rw [hpr, hρ, hpr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hC.1 e he x hx]
  have hsm : ∀ (e : Matrix ι ι K), ∀ u, ((pr e u : idemRange e) : ι → K) = e *ᵥ u := hpr
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have : pr e₁ (e₁ *ᵥ u) = pr e₁ u := Subtype.ext (by
      rw [hpr, hpr, Matrix.mulVec_mulVec, he₁.2.2.1])
    rw [hg, hg, this]
  · intro u
    rw [hg]
    exact (hidem e₂ he₂.2.2.1 _).symm
  · intro u v
    rw [hg, hg, ← formOn_apply, hiso, formOn_apply, hpr, hpr]
  · intro x hx h0
    rw [hg] at h0
    have h1 : g₀ (pr e₁ x) = 0 := Subtype.ext h0
    have h2 : pr e₁ x = 0 := g₀.injective (by rw [h1, g₀.map_zero])
    have h3 := congrArg Subtype.val h2
    rw [hpr] at h3
    rw [← hx]; exact h3
  · intro c hc
    obtain ⟨cb, hcb⟩ := hρ₁ c hc
    obtain ⟨c', hc'C, hc'⟩ := hρ₂' (ψ cb)
    refine ⟨c', hc'C, fun u => ?_⟩
    rw [hg, hg, hlink C₁ e₁ h₁ he₁.1 ρ₁ cb c hc hcb u, hg₀, hc']
  · intro c' hc'
    obtain ⟨cb', hcb'⟩ := hρ₂ c' hc'
    obtain ⟨c, hcC, hc⟩ := hρ₁' (ψ.symm cb')
    refine ⟨c, hcC, fun u => ?_⟩
    rw [hg, hg, hlink C₁ e₁ h₁ he₁.1 ρ₁ _ c hcC hc u, hg₀, AlgEquiv.apply_symm_apply, hcb']

/-! ### Tag `2` pieces for an arbitrary symmetric `σ`-form -/

/-- **Fixed pieces of tag `2`**, for a `σ`-symmetric (`B v u = σ (B u v)`, e.g. symmetric) form:
two self-adjoint primitive idempotents of tag `2` with the same `(d, m)` have a `PieceIso`. -/
theorem exists_pieceIso_fixed_ne (hB : IsSymmForm B) (hh : ∀ u v, B v u = σ (B u v))
    (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {C₁ C₂ : Subalgebra K (Matrix ι ι K)} (h₁ : IsRedComm C₁) (h₂ : IsRedComm C₂)
    (s₁ : IsStarStable B C₁) (s₂ : IsStarStable B C₂) {e₁ e₂ : Matrix ι ι K}
    (he₁ : IsPrimIdem C₁ e₁) (he₂ : IsPrimIdem C₂ e₂) (a₁ : IsAdj B e₁ e₁) (a₂ : IsAdj B e₂ e₂)
    (hd : idemFieldDim C₁ e₁ = idemFieldDim C₂ e₂) (hm : idemMult e₁ = idemMult e₂)
    (t₁' : idemTag B C₁ e₁ = 2) (t₂' : idemTag B C₂ e₂ = 2) :
    ∃ g, PieceIso B C₁ C₂ e₁ e₂ g := by
  obtain ⟨F₁, _, _, _, ρ₁, hd₁, hρ₁, hρ₁'⟩ := exists_fieldData h₁ he₁
  obtain ⟨F₂, _, _, _, ρ₂, hd₂, hρ₂, hρ₂'⟩ := exists_fieldData h₂ he₂
  obtain ⟨τ₁, hτ₁, hτK₁, ad₁, ht₁⟩ := exists_adjInvol hB hnd h₁ s₁ he₁ a₁ ρ₁ hρ₁ hρ₁'
  obtain ⟨τ₂, hτ₂, hτK₂, ad₂, ht₂⟩ := exists_adjInvol hB hnd h₂ s₂ he₂ a₂ ρ₂ hρ₂ hρ₂'
  have hn₁ := formOn_nondeg_symm hB hnd he₁.2.2.1 a₁
  have hn₂ := formOn_nondeg_symm hB hnd he₂.2.2.1 a₂
  have hnc : ∀ (C : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K), idemTag B C e = 2 →
      ¬ (∀ x ∈ C, ∀ u v, B (x *ᵥ (e *ᵥ u)) (e *ᵥ v) = B (e *ᵥ u) (x *ᵥ (e *ᵥ v))) := by
    intro C e t hc
    classical
    unfold idemTag at t
    split_ifs at t <;> first | omega | simp_all
  have hne₁ : τ₁ ≠ RingHom.id F₁ := fun h => hnc C₁ e₁ t₁' (ht₁.1 h)
  have hne₂ : τ₂ ≠ RingHom.id F₂ := fun h => hnc C₂ e₂ t₂' (ht₂.1 h)
  have hτiff : τ₁ = RingHom.id F₁ ↔ τ₂ = RingHom.id F₂ :=
    ⟨fun h => absurd h hne₁, fun h => absurd h hne₂⟩
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_comm_invol τ₁ τ₂ hτ₁ hτ₂ (hd₁.trans (hd.trans hd₂.symm)) hτiff
  obtain ⟨g₀, hg₀, hiso⟩ := exists_isom_semilinear_ne ρ₁ ρ₂ τ₁ τ₂ hτ₁ hτ₂ hτK₁ (formOn B e₁)
    (formOn B e₂) hne₁ (fun u v => hh _ _) (fun u v => hh _ _) hn₁ hn₂ ad₁ ad₂ ψ hψ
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
  let g : (ι → K) →ₗ[K] (ι → K) := (idemRange e₂).subtype ∘ₗ (g₀ : _ →ₗ[K] _) ∘ₗ pr e₁
  have hg : ∀ u, g u = ((g₀ (pr e₁ u) : idemRange e₂) : ι → K) := fun u => rfl
  have hlink : ∀ (C : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K) (hC : IsRedComm C) (he : e ∈ C)
      {F : Type} [Field F] [Algebra K F] (ρ : F →ₐ[K] Module.End K (idemRange e)) (c : F)
      (x : Matrix ι ι K), x ∈ C → (∀ w, (ρ c w : ι → K) = x *ᵥ (w : ι → K)) →
      ∀ u, pr e (x *ᵥ u) = ρ c (pr e u) := by
    intro C e hC he F _ _ ρ c x hx hρ u
    apply Subtype.ext
    rw [hpr, hρ, hpr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hC.1 e he x hx]
  have hsm : ∀ (e : Matrix ι ι K), ∀ u, ((pr e u : idemRange e) : ι → K) = e *ᵥ u := hpr
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have : pr e₁ (e₁ *ᵥ u) = pr e₁ u := Subtype.ext (by
      rw [hpr, hpr, Matrix.mulVec_mulVec, he₁.2.2.1])
    rw [hg, hg, this]
  · intro u
    rw [hg]
    exact (hidem e₂ he₂.2.2.1 _).symm
  · intro u v
    rw [hg, hg, ← formOn_apply, hiso, formOn_apply, hpr, hpr]
  · intro x hx h0
    rw [hg] at h0
    have h1 : g₀ (pr e₁ x) = 0 := Subtype.ext h0
    have h2 : pr e₁ x = 0 := g₀.injective (by rw [h1, g₀.map_zero])
    have h3 := congrArg Subtype.val h2
    rw [hpr] at h3
    rw [← hx]; exact h3
  · intro c hc
    obtain ⟨cb, hcb⟩ := hρ₁ c hc
    obtain ⟨c', hc'C, hc'⟩ := hρ₂' (ψ cb)
    refine ⟨c', hc'C, fun u => ?_⟩
    rw [hg, hg, hlink C₁ e₁ h₁ he₁.1 ρ₁ cb c hc hcb u, hg₀, hc']
  · intro c' hc'
    obtain ⟨cb', hcb'⟩ := hρ₂ c' hc'
    obtain ⟨c, hcC, hc⟩ := hρ₁' (ψ.symm cb')
    refine ⟨c, hcC, fun u => ?_⟩
    rw [hg, hg, hlink C₁ e₁ h₁ he₁.1 ρ₁ _ c hcC hc u, hg₀, AlgEquiv.apply_symm_apply, hcb']

end NikolovSegal.MS.Forms
