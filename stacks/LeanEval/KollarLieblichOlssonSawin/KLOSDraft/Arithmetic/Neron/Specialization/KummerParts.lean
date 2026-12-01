module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.EtaleHoms
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.FiniteHoms
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.GaloisDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.GaloisSplitting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.KummerDefs

set_option maxSynthPendingDepth 3

/-!
# Building blocks for the Kummer ring (node KR, `Geometry.lean: exists_kummerRing`)

`exists_kummerRing` is assembled from the following independent statements (see
`blueprint/B-neronSpec.md`, "KR sub-steps").  Ring-theoretic ones (`KR-R*`) are about finite étale
algebras over a Dedekind domain; scheme-theoretic ones (`KR-S*`) about points of group schemes.

* `KR-S1` `galois_descent_points`: for a finite étale Galois domain `B/A` (group `G`) the sheaf of
  points of any scheme over `Spec A` satisfies `J(A) = J(B)^G`.
* `KR-R1` `card_homs_le_finrank`: a finite étale `A`-algebra `C` of rank `r` has at most `r`
  homomorphisms to any field over a given `A → L`.
* `KR-R2` `algHom_eq_of_comp_eq`: two `A`-algebra maps from a finite étale `C` to a domain `B`
  that agree modulo a prime of `B` agree.
* `KR-R3` `exists_galois_splitting`: finitely many finite étale algebras over a normal noetherian
  domain `A` are simultaneously split by a finite étale Galois domain `B` (Galois closure of the
  compositum of components).
* `KR-S2` (not yet stated: needs the dictionary `Hom_A(O(J[ℓ]), B) ≃ J[ℓ](B)` from
  StacksDraft `GroupScheme/Torsion.lean: torsionPointsEquiv`, `etale_torsion_hom`,
  `isFiniteLocallyFreeOfRank_torsion_hom`, `ZPowFiniteLocallyFree`, `ZPowEtaleInvertible`):
  `J[ℓ]` and the division schemes `{w | w^ℓ = γ}` are finite étale of constant rank.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec

variable {A : Type u} [CommRing A]

/-- (KR-S1) **Galois descent for points** of a scheme over `Spec A`: `J(A) → J(B)` is injective with
image the `G`-invariants, for `B/A` finite étale Galois domain (`Spec B → Spec A` is a `G`-torsor,
in particular an effective epimorphism with kernel pair `G × Spec B`). -/
theorem galois_descent_points [IsDomain A] (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B]
    (G : Type u) [Group G] [MulSemiringAction G B] (hG : IsGaloisGroup G A B)
    (hsm : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a) :
    Function.Injective (PtsAt.ofSection J (algebraMap A B)) ∧
      ∀ w : PtsAt J (algebraMap A B),
        (∀ g : G, PtsAt.map J (MulSemiringAction.toRingHom G B g) (RingHom.ext (hsm g)) w = w) →
          ∃ s : Sections J, PtsAt.ofSection J _ s = w :=
  Proofs.galois_descent_points J G hG hsm

/-- (KR-R1) A finite étale algebra `C` over a domain `A` has at most `finrank_A C` homomorphisms to a
field `L` extending a given `A → L`. -/
theorem card_homs_le_finrank [IsDomain A] (C : Type u) [CommRing C] [Algebra A C]
    [Module.Finite A C] [Algebra.Etale A C] (L : Type u) [Field L] (ψ : A →+* L) :
    Nat.card {ρ : C →+* L // ρ.comp (algebraMap A C) = ψ} ≤ Module.finrank A C :=
  Proofs.card_homs_le_finrank C L ψ

/-- (KR-R1') A finite étale algebra `C` over a domain `A` has only finitely many homomorphisms to a
field `L` extending a given `A → L` (companion of `card_homs_le_finrank`, which alone does not
exclude `Nat.card = 0` from infiniteness). -/
theorem finite_homs [IsDomain A] (C : Type u) [CommRing C] [Algebra A C]
    [Module.Finite A C] [Algebra.Etale A C] (L : Type u) [Field L] (ψ : A →+* L) :
    Finite {ρ : C →+* L // ρ.comp (algebraMap A C) = ψ} :=
  Proofs.finite_homs C L ψ

/-- (KR-R2) Unique lifting: two `A`-algebra maps `C → B` from a finite étale `C` to a domain `B`
which agree after composing with a ring map `q : B → L` to a field are equal (the equalizer is open
and closed in `Spec B`, which is connected, and nonempty). -/
theorem algHom_eq_of_comp_eq (C : Type u) [CommRing C] [Algebra A C] [Algebra.Etale A C]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra A B] (f g : C →ₐ[A] B) (L : Type u) [Field L]
    (q : B →+* L) (h : q.comp f.toRingHom = q.comp g.toRingHom) : f = g :=
  Proofs.algHom_eq_of_comp_eq C f g L q h

/-- (KR-R3) **Simultaneous Galois splitting** of finitely many finite étale algebras over a normal
noetherian domain: a finite étale Galois domain `B/A` with group `G` such that `|Hom_A(Cᵢ, B)| =
rank Cᵢ` for all `i` (so `Cᵢ ⊗ B ≅ B^{rank}`). -/
theorem exists_galois_splitting [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    {ι : Type} [Finite ι] (C : ι → Type u) [∀ i, CommRing (C i)] [∀ i, Algebra A (C i)]
    [∀ i, Module.Finite A (C i)] [∀ i, Algebra.Etale A (C i)] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : IsDomain B) (_ : Module.Finite A B)
      (_ : Algebra.Etale A B) (G : Type u) (_ : Group G) (_ : MulSemiringAction G B),
      IsGaloisGroup G A B ∧ (∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a) ∧
        ∀ i, Nat.card (C i →ₐ[A] B) = Module.finrank A (C i) :=
  Proofs.exists_galois_splitting C

end KLOS.Neron.Spec

end
