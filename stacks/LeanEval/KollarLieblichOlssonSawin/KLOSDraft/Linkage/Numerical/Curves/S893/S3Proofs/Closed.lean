module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# S3: a maximal ideal of an affine open of a finite-type `k`-scheme is a closed point
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.S893.S3

theorem isClosed_fromSpec_maximal {k : Type u} [Field k] {X : Scheme.{u}}
    (fX : X ⟶ Spec (.of k)) [LocallyOfFiniteType fX] (U : X.Opens) (hU : IsAffineOpen U)
    (m : Ideal Γ(X, U)) [hm : m.IsMaximal] :
    IsClosed ({hU.fromSpec ⟨m, hm.isPrime⟩} : Set X) := by
  haveI : JacobsonSpace (Spec (.of k)) := inferInstance
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace fX
  apply isClosed_singleton_of_isLocallyClosed_singleton
  have h1 : IsLocallyClosed ({⟨m, hm.isPrime⟩} : Set (PrimeSpectrum Γ(X, U))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hm |>.isLocallyClosed
  have hr : Set.range (fun x : PrimeSpectrum Γ(X, U) => hU.fromSpec x) = (U : Set X) :=
    hU.range_fromSpec
  have h2 := h1.image (f := fun x : PrimeSpectrum Γ(X, U) => hU.fromSpec x)
    hU.fromSpec.isOpenEmbedding.isInducing (by rw [hr]; exact U.isOpen.isLocallyClosed)
  simpa using h2

end KLOS.S893.S3

end
