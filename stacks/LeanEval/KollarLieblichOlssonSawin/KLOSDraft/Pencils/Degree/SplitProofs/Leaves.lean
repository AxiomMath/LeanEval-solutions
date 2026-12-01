module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Field
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.Core
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.SplitOfHoms
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.FinrankFrac
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf6.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.FieldDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.AffineData
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.SplitScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.AffineFiniteEtale

set_option maxSynthPendingDepth 3

/-!
# Leaves for `Split.lean` (book 6.2.1, 6.2.2, 6.2.4)

Proof plan of `dense_completelySplit` / `fieldDeg_eq_iSup_card` (char 0, `dim X ≥ 1`):

1. (`exists_affine_finite_etale`) shrinking `X`, `π⁻¹U → U` is `Spec B → Spec A` finite étale,
   `B` a domain (generic finiteness/étaleness; the closed set `Y ∖ Spec B_1` has non-dense image).
2. (`exists_maximal_split`) algebraic heart: Galois closure `C` of `B` over `A_g` with
   `C^G = A_g` (so `G` is transitive on primes over a prime of `A`), a primitive element `θ` of
   `Frac C / Frac A` that is transcendental over `k` (`dim ≥ 1`), `c ∈ k` with `θ - c` non-unit in
   `C_h` (`k` infinite), a maximal ideal `n ∋ θ - c`: `κ(n) = κ(n ∩ A)`; all primes of `C` over
   `m = n ∩ A` are `G`-conjugate hence have the same residue field; `B ↪ C` gives the splitting.
3. (`split_of_isSplitAlg`) translation of the algebraic splitting to `IsCompletelySplitAt`, and
   fibre cardinality `n`.
4. (`fieldDeg_eq_finrank`) `[K(Y):K(X)] = rank_A B`.
5. (`ncard_fibre_le_fieldDeg`) the bound `#fibre ≤ deg` (Zariski's main theorem + normality).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

namespace Split

/-- **Algebraic heart** (book 6.2.1, in all dimensions ≥ 1).  EXTERNAL-ish: see module docstring. -/
theorem exists_maximal_split {k A B : Type u} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] [Algebra.Etale A B] [FaithfulSMul A B]
    (hA : ¬ Algebra.IsAlgebraic k A) (f : A) (hf : f ≠ 0) :
    ∃ m : Ideal A, m.IsMaximal ∧ f ∉ m ∧ IsSplitAlg (algebraMap A B) m (Module.finrank A B) := by
  letI : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
  haveI : IsScalarTower A (FractionRing A) (FractionRing B) := inferInstance
  haveI : IsScalarTower A B (FractionRing B) := inferInstance
  obtain ⟨m, hm, hfm, hcard⟩ := L1.exists_maximal_homs_aux (k := k) (A := A) (B := B)
    (K := FractionRing A) (L := FractionRing B) hA f hf
  haveI := hm
  rw [← L1.finrank_eq_finrank_fractionRing (A := A) (B := B) (K := FractionRing A)
    (L := FractionRing B)] at hcard
  exact ⟨m, hm, hfm, L1.isSplitAlg_of_card_homs m hcard⟩

variable {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)}
    [LocallyOfFiniteType fX] [LocallyOfFiniteType fY] {π : Y ⟶ X} (hπ : π ≫ fX = fY)
    [LocallyQuasiFinite π] [QuasiCompact π]

include hπ in
/-- Generic structure of a quasi-finite dominant morphism: over a small affine open it is
`Spec B → Spec A` with `B` finite étale over `A`. -/
theorem exists_affine_finite_etale (hdom : π (genericPoint Y) = genericPoint X)
    (V : X.Opens) (hV : (V : Set X).Nonempty) :
    ∃ U : X.Opens, U ≤ V ∧ (U : Set X).Nonempty ∧ IsAffineOpen U ∧ IsAffineOpen (π ⁻¹ᵁ U) ∧
      (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.Finite ∧ (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.Etale :=
  exists_affine_finite_etale_aux π hπ hdom V hV

include hπ in
/-- Translation scheme ↔ algebra: if the fibre algebra over a maximal ideal `m` of the affine
open `U` is `n` copies of `κ(m)`, then the corresponding point `t ∈ U` is closed in `X`,
completely split, with exactly `n` points above it. -/
theorem split_of_isSplitAlg (U : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (π ⁻¹ᵁ U))
    (hfin : (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.Finite) (m : Ideal Γ(X, U)) [m.IsMaximal] (n : ℕ)
    (hs : IsSplitAlg (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom m n) :
    ∃ t : X, t ∈ U ∧ IsClosed ({t} : Set X) ∧ IsCompletelySplitAt π t ∧
      (π ⁻¹' {t}).Finite ∧ (π ⁻¹' {t}).ncard = n :=
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace fX
  Glue.split_main π hU hV m n hs

include hπ in
/-- `[K(Y):K(X)]` is the rank of the finite étale algebra of `exists_affine_finite_etale`. -/
theorem fieldDeg_eq_finrank (hdom : π (genericPoint Y) = genericPoint X)
    (U : X.Opens) (hU : IsAffineOpen U) (hne : (U : Set X).Nonempty) (hV : IsAffineOpen (π ⁻¹ᵁ U))
    (hfin : (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.Finite) :
    letI := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
    fieldDeg π hdom = Module.finrank Γ(X, U) Γ(Y, π ⁻¹ᵁ U) :=
  fieldDeg_eq_finrank_aux π hdom U hU hne hV

include hπ in
/-- `Γ(X,U)` is a f.g. `k`-algebra (via `fX`), not algebraic over `k` when `X` is nontrivial
(`dim X ≥ 1`). -/
theorem affine_data [Nontrivial X] (U : X.Opens) (hU : IsAffineOpen U)
    (hne : (U : Set X).Nonempty) :
    ∃ _ : Algebra k Γ(X, U), Algebra.FiniteType k Γ(X, U) ∧ ¬ Algebra.IsAlgebraic k Γ(X, U) :=
  affine_data_aux (fX := fX) U hU hne

include hπ in
/-- Dominance gives injectivity of `Γ(X,U) → Γ(Y, π⁻¹U)` (for `U` nonempty). -/
theorem appLE_injective (hdom : π (genericPoint Y) = genericPoint X)
    (U : X.Opens) (hne : (U : Set X).Nonempty) :
    Function.Injective (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom := by
  haveI : Nonempty U := hne.to_subtype
  haveI : Nonempty (π ⁻¹ᵁ U) := nonempty_preimage_of_dominant π hdom U hne
  intro a b hab
  apply Scheme.germToFunctionField_injective X U
  apply fieldHom_injective π hdom
  rw [fieldHom_germToFunctionField, fieldHom_germToFunctionField]
  rw [Scheme.Hom.appLE_eq_app] at hab
  exact congrArg (Y.germToFunctionField (π ⁻¹ᵁ U)) hab

/-- **Book 6.2.4, upper bound**: for `X` normal, `π` separated quasi-finite with `Y` integral,
every fibre has at most `[K(Y):K(X)]` points (Zariski's main theorem + normality).
(`LocallyOfFiniteType π` is needed for Zariski's main theorem; Mathlib's `LocallyQuasiFinite` does not include it.) -/
theorem ncard_fibre_le_fieldDeg [IsNormal X] [IsSeparated π] [LocallyOfFiniteType π]
    (hdom : π (genericPoint Y) = genericPoint X) (t : X) :
    (π ⁻¹' {t}).ncard ≤ fieldDeg π hdom :=
  L6.ncard_fibre_le_fieldDeg_main hdom t

end Split

end KLOS

end
