module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.ModIso

/-!
# O2a: isomorphisms of reduced finite algebras from matching types

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3, the "same type implies `GL`-conjugate" step (the
centre `Z = commCenter H` is a commutative reduced algebra `∏ F_i`, determined up to
`GL ι K`-conjugacy by the multiset of pairs `(dim_K F_i, m_i)`; see `Orbit2a/Reduce.lean`).

## Main results

* `finiteFieldAlgEquiv`: two finite extensions of a finite field `K` of the same degree are
  `K`-isomorphic (uniqueness of finite fields via splitting fields of `X ^ q - X`);
* `exists_algEquiv_of_maximalSpectrum_equiv`: two reduced finite commutative `K`-algebras whose
  residue fields at maximal ideals match up (in `K`-dimension) along a bijection `σ` of
  `MaximalSpectrum` are `K`-isomorphic by an isomorphism carrying `𝔪` onto `σ 𝔪` (Chinese
  remainder theorem, `IsArtinianRing.equivPi`).

## References

* Standard finite field theory (e.g. Lidl–Niederreiter, *Finite Fields*, Ch. 2).
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Polynomial

/-- Finite extensions of a finite field of the same degree are isomorphic. -/
noncomputable def finiteFieldAlgEquiv (K F F' : Type*) [Field K] [Finite K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Module.Finite K F] [Module.Finite K F']
    (h : Module.finrank K F = Module.finrank K F') : F ≃ₐ[K] F' := by
  classical
  have := Fintype.ofFinite K
  have : Finite F := Module.finite_of_finite K
  have : Finite F' := Module.finite_of_finite K
  have := Fintype.ofFinite F
  have := Fintype.ofFinite F'
  have hc : Fintype.card F = Fintype.card F' := by
    rw [Module.card_eq_pow_finrank (K := K) (V := F), Module.card_eq_pow_finrank (K := K) (V := F'),
      h]
  have h1 : IsSplittingField K F (X ^ Fintype.card F - X) := FiniteField.isSplittingField_sub F K
  have h2 : IsSplittingField K F' (X ^ Fintype.card F - X) := by
    rw [hc]; exact FiniteField.isSplittingField_sub F' K
  exact (IsSplittingField.algEquiv F (X ^ Fintype.card F - X : K[X])).trans
    (IsSplittingField.algEquiv F' (X ^ Fintype.card F - X : K[X])).symm

section

variable (K : Type*) [Field K] [Finite K] {R R' : Type*} [CommRing R] [CommRing R'] [Algebra K R]
  [Algebra K R'] [Module.Finite K R] [Module.Finite K R'] [IsReduced R] [IsReduced R']

open IsArtinianRing in
/-- A `K`-algebra isomorphism of reduced finite algebras induced by a bijection `σ` of maximal
ideals preserving the dimensions of the residue fields; it maps `𝔪` onto `σ 𝔪`. -/
theorem exists_algEquiv_of_maximalSpectrum_equiv (σ : MaximalSpectrum R ≃ MaximalSpectrum R')
    (h : ∀ 𝔪 : MaximalSpectrum R,
      Module.finrank K (resField R 𝔪) = Module.finrank K (resField R' (σ 𝔪))) :
    ∃ ψ : R ≃ₐ[K] R', ∀ (𝔪 : MaximalSpectrum R) (r : R),
      r ∈ 𝔪.asIdeal ↔ ψ r ∈ (σ 𝔪).asIdeal := by
  have := IsArtinianRing.of_finite K R
  have := IsArtinianRing.of_finite K R'
  let φ : ∀ 𝔪 : MaximalSpectrum R, resField R 𝔪 ≃ₐ[K] resField R' (σ 𝔪) := fun 𝔪 =>
    finiteFieldAlgEquiv K _ _ (h 𝔪)
  let e₁ : R ≃ₐ[K] ∀ 𝔪 : MaximalSpectrum R, R ⧸ 𝔪.asIdeal :=
    (IsArtinianRing.equivPi R).restrictScalars K
  let e₂ := AlgEquiv.piCongrRight (R := K) φ
  let e₃ := AlgEquiv.piCongrLeft K (fun 𝔫 : MaximalSpectrum R' => R' ⧸ 𝔫.asIdeal) σ
  let e₄ : (∀ 𝔫 : MaximalSpectrum R', R' ⧸ 𝔫.asIdeal) ≃ₐ[K] R' :=
    ((IsArtinianRing.equivPi R').restrictScalars K).symm
  refine ⟨e₁.trans (e₂.trans (e₃.trans e₄)), fun 𝔪 r => ?_⟩
  have key : (Ideal.Quotient.mk (σ 𝔪).asIdeal) ((e₁.trans (e₂.trans (e₃.trans e₄))) r) =
      φ 𝔪 (Ideal.Quotient.mk 𝔪.asIdeal r) := by
    have h1 : IsArtinianRing.equivPi R' (e₄ (e₃ (e₂ (e₁ r)))) = e₃ (e₂ (e₁ r)) :=
      (IsArtinianRing.equivPi R').apply_symm_apply _
    have h2 := congrFun h1 (σ 𝔪)
    rw [IsArtinianRing.equivPi_apply] at h2
    refine h2.trans ?_
    simp only [e₃, AlgEquiv.piCongrLeft_apply, Equiv.piCongrLeft_apply_apply]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, key]
  exact (map_eq_zero_iff _ (φ 𝔪).injective).symm

end

end NikolovSegal.MS.Forms
