module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareFactor

set_option maxSynthPendingDepth 3

/-!
# Input from Poincaré reducibility (to be proved by AV-C) used by `CPair.exists_sum`

For a homomorphism `f : B ⟶ J` from an abelian variety to a separated group scheme of finite type
over an algebraically closed field of characteristic `0`: let `K = ker f`; `K⁰` is an abelian
subvariety (Cartier) and Poincaré gives an abelian subvariety `C ⊆ B` with `K⁰ × C → B` an isogeny.
Then `f ∘ i` (`i : C ↪ B`) has finite kernel `K ∩ C`, and if `p : B ⟶ C` is the `C`-component of an
inverse `ψ : B ⟶ K⁰ × C` of that isogeny up to `[d]`, then `i ∘ p = [d] - (K⁰-part)`, so
`f ∘ i ∘ p = d • f`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

/-- **Poincaré reducibility, in the form used by the Chow trace.** -/
theorem exists_poincare_factor {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B J : Over (Spec (.of k))} [GrpObj B] [GrpObj J] [IsAbelianVariety k B]
    [IsSeparated J.hom] [LocallyOfFiniteType J.hom] (f : B ⟶ J) [IsMonHom f] :
    ∃ (C : Over (Spec (.of k))) (_ : GrpObj C) (_ : IsAbelianVariety k C) (i : C ⟶ B)
      (p : B ⟶ C) (_ : IsMonHom i) (_ : IsMonHom p) (d : ℕ),
      0 < d ∧ IsClosedImmersion i.left ∧ p ≫ i ≫ f = f ^ d ∧
        IsFinite (KLOS.Descent.kerHom (i ≫ f)) := by
  haveI : IsProper B.hom := inferInstance
  haveI : GeometricallyIntegral B.hom := inferInstance
  haveI : IsCommMonObj B := isCommMonObj_of_isProper_of_geometricallyIntegral B
  obtain ⟨C, _, hC, i, p, hi, hic, hp, d, hd, hpf, hfin⟩ := exists_poincare_factor_comm B f
  exact ⟨C, ‹_›, hC, i, p, hi, hp, d, hd, hic, hpf, hfin⟩

end KLOS.AV

end
