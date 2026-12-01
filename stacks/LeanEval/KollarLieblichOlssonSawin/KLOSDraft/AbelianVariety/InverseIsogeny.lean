module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Inverse.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Inverse.Lagrange

set_option maxSynthPendingDepth 3

/-!
# B4: for an isogeny `φ : A ⟶ B` there is `ψ : B ⟶ A` with `φ ≫ ψ = [d]`
(node AV-B, `blueprint/B-AV.md`; proof: `blueprint/B-AV-quotient.md`, "graph argument")

The image `Γ` of `(φ, [n]) : A ⟶ B × A` is an abelian subvariety (B1); the projection `Γ ⟶ B` is a
homomorphism whose kernel is a reduced (Cartier) group scheme with only the trivial point over
`Ω = L̄` (Lagrange: `[d]` kills the finite group `(ker φ)(Ω)`), hence trivial; so it is a
monomorphism, proper, hence a closed immersion, surjective onto the reduced `B`, hence an
isomorphism, and `ψ` is the second projection composed with its inverse.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L] [CharZero L]

/-- **B4.** If the kernel of an isogeny `φ : A ⟶ B` is killed by `n` (`ker φ ⊆ A[n]`), there is a
homomorphism `ψ : B ⟶ A` with `φ ≫ ψ = [n]`. -/
theorem exists_inverse_isogeny_of_ker_killed {A B : Ob L} [GrpObj A] [GrpObj B] [IsCommMonObj A]
    [IsAbelianVariety L A] [IsAbelianVariety L B] (φ : A ⟶ B) [IsIsogeny φ] (n : ℤ)
    (hn : pullback.fst φ.left η[B].left ≫ (mulN A n).left =
      KLOS.Descent.kerHom φ ≫ η[A].left) :
    ∃ (ψ : B ⟶ A) (_ : IsMonHom ψ), φ ≫ ψ = mulN A n := by
  refine exists_inverse_of_points (AlgebraicClosure L) φ n fun a ha1 ha2 => ?_
  have cond : a ≫ φ.left = specΩ (AlgebraicClosure L) ≫ η[B].left := ha2
  let c : Spec (.of (AlgebraicClosure L)) ⟶ pullback φ.left η[B].left :=
    pullback.lift a (specΩ (AlgebraicClosure L)) cond
  have hac : c ≫ pullback.fst φ.left η[B].left = a := pullback.lift_fst _ _ _
  calc a ≫ (mulN A n).left = c ≫ pullback.fst φ.left η[B].left ≫ (mulN A n).left := by
        rw [← Category.assoc, hac]
    _ = c ≫ KLOS.Descent.kerHom φ ≫ η[A].left := by rw [hn]
    _ = (c ≫ pullback.fst φ.left η[B].left) ≫ A.hom ≫ η[A].left := by
        simp only [KLOS.Descent.kerHom, Category.assoc]
    _ = specΩ (AlgebraicClosure L) ≫ unitSec A := by rw [hac, ← Category.assoc, ha1]; rfl

/-- **B4 (degree form).** For every isogeny `φ : A ⟶ B` there are `d ≠ 0` and a homomorphism
`ψ : B ⟶ A` with `ψ ∘ φ = [d]`. -/
theorem exists_inverse_isogeny {A B : Ob L} [GrpObj A] [GrpObj B] [IsCommMonObj A]
    [IsAbelianVariety L A] [IsAbelianVariety L B] (φ : A ⟶ B) [IsIsogeny φ] :
    ∃ (d : ℕ) (_ : d ≠ 0) (ψ : B ⟶ A) (_ : IsMonHom ψ), φ ≫ ψ = mulN A d := by
  haveI := IsIsogeny.finite_ker (φ := φ)
  obtain ⟨d, hd, hpts⟩ := exists_exponent (AlgebraicClosure L) φ
  obtain ⟨ψ, hψ, h⟩ := exists_inverse_of_points (AlgebraicClosure L) φ d hpts
  exact ⟨d, hd.ne', ψ, hψ, h⟩

end KLOS.AV

end
