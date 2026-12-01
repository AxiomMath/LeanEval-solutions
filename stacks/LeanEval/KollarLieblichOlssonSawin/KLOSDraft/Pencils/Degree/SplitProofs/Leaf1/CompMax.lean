module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Contraction of maximal ideals under finite-type algebras

Part of the commutative-algebra input (leaf 1) for the splitting criterion for finite étale
algebras. If `T` is a finitely generated algebra over a field `k` and `S → T` is a `k`-algebra
map with `S` a domain, then the contraction of a maximal ideal of `T` is maximal in `S`
(a Nullstellensatz-type statement).

## Main results
* `KLOS.Split.L1.comap_isMaximal_of_finiteType` : the preimage of a maximal ideal of a finite-type
  `k`-algebra `T` under a `k`-algebra map from a domain `S` is maximal.
-/

@[expose] public noncomputable section

namespace KLOS.Split.L1

theorem comap_isMaximal_of_finiteType {k S T : Type*} [Field k] [CommRing S] [CommRing T]
    [Algebra k S] [Algebra k T] [Algebra.FiniteType k T] (f : S →ₐ[k] T) (Q : Ideal T)
    [Q.IsMaximal] [IsDomain S] : (Q.comap f).IsMaximal := by
  classical
  letI : Field (T ⧸ Q) := Ideal.Quotient.field Q
  haveI : Algebra.FiniteType k (T ⧸ Q) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ k Q) Ideal.Quotient.mk_surjective
  haveI : Module.Finite k (T ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (T ⧸ Q)
  let P := Q.comap f
  haveI : P.IsPrime := Ideal.comap_isPrime f Q
  let g : S ⧸ P →ₐ[k] T ⧸ Q := Ideal.quotientMapₐ Q f le_rfl
  have hg : Function.Injective g := by
    exact Ideal.quotientMap_injective (I := Q) (f := (f : S →+* T))
  haveI : Module.Finite k (S ⧸ P) := Module.Finite.of_injective g.toLinearMap hg
  have : IsField (S ⧸ P) := by
    haveI : IsDomain (S ⧸ P) := Ideal.Quotient.isDomain P
    haveI : IsArtinianRing (S ⧸ P) := isArtinian_of_tower k inferInstance
    exact IsArtinianRing.isField_of_isDomain _
  exact Ideal.Quotient.maximal_of_isField P this

end KLOS.Split.L1

end
