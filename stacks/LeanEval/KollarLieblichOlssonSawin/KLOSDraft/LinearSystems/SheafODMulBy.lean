module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODTensor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODMul

set_option maxSynthPendingDepth 3

/-!
# Multiplication by a rational function between sheaves `𝒪(E)`

For a rational function `h` on an integral normal Noetherian scheme `X` and divisors `E`, `E'` such
that multiplication by `h` sends sections of `𝒪(E)` to sections of `𝒪(E')`, we construct the
induced morphism of `𝒪_X`-modules `𝒪(E) ⟶ 𝒪(E')`, first as a morphism of additive groups of
sections, then of presheaves of modules, and finally of sheaves of modules. This is groundwork for
comparing the section ring `⊕ Γ(𝒪(D)^{⊗m})` with `⊕ L(mD)`.

## Main results
* `KLOS.odMulByAdd` : multiplication by `h` as a map of sections `odGroup E U →+ odGroup E' U`.
* `KLOS.odMulByHom` : the induced morphism of presheaves of modules.
* `KLOS.odMulBy` : the induced morphism of sheaves of modules `OD E ⟶ OD E'`.
* `KLOS.odMulBy_val_app` : on sections over `U` it is multiplication by `h`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite TopologicalSpace

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- Multiplication by a rational function `h`, `𝒪(E) → 𝒪(E')`, when it preserves sections (groundwork for
the comparison of the section ring `⊕ Γ(𝒪(D)^{⊗m})` with `⊕ L(mD)`, see `SectionRingFG.lean`). -/
def odMulByAdd (h : X.functionField) (E E' : Div X)
    (hh : ∀ (U : X.Opens) (g : X.functionField), ODCond E U g → ODCond E' U (h * g))
    (U : X.Opens) : odGroup E U →+ odGroup E' U :=
  AddMonoidHom.mk' (fun g => ⟨h * g.1, hh U g.1 g.2⟩) (fun g g' => Subtype.ext (mul_add _ _ _))

theorem odMulByAdd_res (h : X.functionField) (E E' : Div X)
    (hh : ∀ (U : X.Opens) (g : X.functionField), ODCond E U g → ODCond E' U (h * g))
    {U V : X.Opens} (hVU : V ≤ U) (g : odGroup E U) :
    odRes E' hVU (odMulByAdd h E E' hh U g) = odMulByAdd h E E' hh V (odRes E hVU g) := by
  apply Subtype.ext
  by_cases hV : (V : Set X).Nonempty
  · rw [odRes_val_of_nonempty _ hVU hV]
    change h * g.1 = h * (odRes E hVU g).1
    rw [odRes_val_of_nonempty _ hVU hV]
  · rw [odRes_of_empty _ hVU hV]
    change (0 : X.functionField) = h * (odRes E hVU g).1
    rw [odRes_of_empty _ hVU hV]; simp

def odMulByHom (h : X.functionField) (E E' : Div X)
    (hh : ∀ (U : X.Opens) (g : X.functionField), ODCond E U g → ODCond E' U (h * g)) :
    (SheafOfModules.forget _).obj (OD E) ⟶ (SheafOfModules.forget _).obj (OD E') :=
  PresheafOfModules.homMk
      (show (OD E).val.presheaf ⟶ (OD E').val.presheaf from
        { app := fun U => AddCommGrpCat.ofHom (odMulByAdd h E E' hh U.unop)
          naturality := fun U V f => by
            ext g
            exact (odMulByAdd_res h E E' hh (leOfHom f.unop) g).symm })
      (fun U r g => by
        apply Subtype.ext
        change h * (odGerm U.unop r * g.1) = odGerm U.unop r * (h * g.1)
        ring)

def odMulBy (h : X.functionField) (E E' : Div X)
    (hh : ∀ (U : X.Opens) (g : X.functionField), ODCond E U g → ODCond E' U (h * g)) :
    OD E ⟶ OD E' :=
  (SheafOfModules.fullyFaithfulForget _).preimage (odMulByHom h E E' hh)

theorem odMulBy_val_app (h : X.functionField) (E E' : Div X)
    (hh : ∀ (U : X.Opens) (g : X.functionField), ODCond E U g → ODCond E' U (h * g))
    (U : X.Opens) (g : odGroup E U) :
    (((odMulBy h E E' hh).val.app (op U)) g).1 = h * g.1 := by
  have e : (odMulBy h E E' hh).val = (odMulByHom h E E' hh) :=
    ((SheafOfModules.fullyFaithfulForget _).map_preimage (odMulByHom h E E' hh))
  rw [e]
  rfl


end KLOS

end
