module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cJac

set_option maxSynthPendingDepth 3

/-!
# Families of line bundles over an `M`-scheme (shared by `RelPicL3cG2`, `RelPicL3cG21`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2

theorem spec_id_eq' (M : Type u) [Field M] :
    Spec.map (CommRingCat.ofHom (RingHom.id M)) = 𝟙 (Spec (CommRingCat.of M)) := by
  simp

/-! ### Families of line bundles over an `M`-scheme -/

section Fam

variable {M : Type u} [Field M] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of M))
  (S : Over (Spec (CommRingCat.of M)))

/-- The structure map `X ×_M S ⟶ S`'s partner: the family `X_S = X ×_M S`. -/
abbrev famScheme : Scheme.{u} := pullback s S.hom

/-- The restriction of the family `X ×_M S` along `x : Y ⟶ S.left`: `X ×_M Y ⟶ X ×_M S`, where `Y`
is regarded over `Spec M` via `x ≫ S.hom`. -/
def famPull {Y : Scheme.{u}} (x : Y ⟶ S.left) : pullback s (x ≫ S.hom) ⟶ famScheme s S :=
  pullback.map s (x ≫ S.hom) s S.hom (𝟙 X) x (𝟙 _) (by simp) (by simp)

/-- An `M`-point `b` of `S` gives a section `X ⟶ X ×_M S` of the family. -/
def ptPull (b : (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id M))) :
      Over (Spec (CommRingCat.of M))) ⟶ S) : X ⟶ famScheme s S :=
  pullback.lift (𝟙 X) (s ≫ b.left) (by
    have hb := Over.w b
    simp only [Over.mk_hom, spec_id_eq'] at hb
    simp [hb])

end Fam

end KLOS.Neron.Spec.R2

end
