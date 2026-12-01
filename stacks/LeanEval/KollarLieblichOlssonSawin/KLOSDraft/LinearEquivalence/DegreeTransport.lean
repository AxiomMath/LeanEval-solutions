module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Assembly

set_option maxSynthPendingDepth 3

/-!
# |X| and a degree function determine linear equivalence (book 6.5.7, 6.5.8, transport form)

Book Cor. 6.5.8: for `X` normal projective geometrically irreducible of dimension `≥ 2` over an
infinite perfect field, `|X|` together with an ample degree function on divisors determines `~`.
Transport form: if a homeomorphism `φ : |X| ≅ |Y|` multiplies `deg_{L_X}` by a positive constant
(`L_X`, `L_Y` ample), then `φ` preserves principal divisors. Recognition of algebraic t-pencils
uses the repaired criterion N-6.3.4' of `book-notes/ch8.md` (bounded degree), Gap G2.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

theorem preservesPrincipal_of_degreeCompatible {X Y : Scheme.{u}} {k l : Type u} [Field k]
    [Field l] {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of l)} (hX : NPVar X k f)
    (hY : NPVar Y l g) [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [IsProper f] [IsProper g] (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y)
    (LX : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 LX]
    (hLX : Scheme.Modules.IsAmple X LX)
    (LY : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 LY]
    (hLY : Scheme.Modules.IsAmple Y LY) (hφ : DegreeCompatible f g d φ LX LY) :
    PreservesPrincipal φ := fun D =>
  ⟨fun h => isPrincipal_map_of_degreeCompatible hX hY hd1 hdX φ hLX hLY hφ h, fun h => by
    have hdY : topologicalKrullDim Y = (d + 1 : ℕ) :=
      (topologicalKrullDim_homeomorph φ).symm.trans hdX
    have := isPrincipal_map_of_degreeCompatible hY hX hd1 hdY φ.symm hLY hLX hφ.symm h
    rwa [Div.map_symm_map] at this⟩

end KLOS

end
