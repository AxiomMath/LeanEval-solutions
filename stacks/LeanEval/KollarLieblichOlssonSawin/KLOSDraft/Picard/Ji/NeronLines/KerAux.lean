module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Construction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.SpreadPic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrict

set_option maxSynthPendingDepth 3

/-!
# Leaf B: the kernel of `Pic T ⟶ Pic T₁` is torsion (auxiliary statements)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Polynomial
  Stacks.SheafOfModules

universe u

namespace KLOS.Ji

section

variable (k : Type u) [Field k] (n : ℕ) {U T : Scheme.{u}} (j : U ⟶ Pn k (n + 1)) (π : T ⟶ U)

/-- `U₁ ⟶ U`. -/
abbrev gι0 : pullback (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ⟶ U :=
  pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫ (gU0 k n j).ι

/-- `T₀ = T ×_U U₀`. -/
abbrev gT0 : Scheme.{u} := pullback π (gU0 k n j).ι

/-- `T₀ ⟶ Spec k[x₁,…,x_n]`. -/
abbrev gq : gT0 k n j π ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) k)) :=
  pullback.snd π (gU0 k n j).ι ≫ gj0 k n j ≫ specPr (MvPolynomial (Fin n) k)

/-- `T₁ ⟶ T₀`. -/
def gρ0 : gT1 k n j π ⟶ gT0 k n j π :=
  pullback.lift (pullback.fst π (gι0 k n j))
    (pullback.snd π (gι0 k n j) ≫ pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)))
    (by rw [pullback.condition]; simp [gι0])

theorem gρ0_fst : gρ0 k n j π ≫ pullback.fst π (gU0 k n j).ι = pullback.fst π (gι0 k n j) := by
  unfold gρ0; exact pullback.lift_fst _ _ _

end

end KLOS.Ji

end
