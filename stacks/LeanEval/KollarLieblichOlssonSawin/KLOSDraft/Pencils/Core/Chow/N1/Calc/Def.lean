module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.NeUniv

set_option maxSynthPendingDepth 3

/-!
# The section calculus attached to `(ι, t)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

/-- The section calculus attached to `(ι, t)`. -/
def calculus [CharZero k] (ι : X ⟶ PS m k) (hι : IsClosedImmersion ι) (hf : f = ι ≫ projModelToSpec k m)
    (hred : ∀ (K : Type u) [Field K] [Algebra k K], IsReduced (XA f K)) (t : ℕ) :
    SectionCalculus f where
  M := Mt ι t
  Bs := fun A _ _ c => Bs ι hf t A c
  isClosed_Bs := fun A _ _ c => isClosed_Bs ι hf t A c
  bs_zero := fun A _ _ => by
    ext w; simp [Bs, formOf_zero]
  bs_add := fun A _ _ c c' w hw => by
    simp only [Set.mem_inter_iff, Bs, Set.mem_setOf_eq] at hw ⊢
    rw [formOf_add]; exact Ideal.add_mem _ hw.1 hw.2
  bs_smul := fun A _ _ a c w hw => by
    simp only [Bs, Set.mem_setOf_eq] at hw ⊢
    rw [formOf_smul]; exact Ideal.mul_mem_left _ _ hw
  bs_map := fun {A B} _ _ _ _ φ c w => by
    simp only [Bs, Set.mem_setOf_eq]
    rw [ptA_map, Ideal.mem_comap, formOf_map]
  bs_ne_univ := fun K _ _ c hc => bs_ne_univ_aux ι hι hf hred t K c hc

end KLOS.Chow.N1.Calc

end
