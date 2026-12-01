module

public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

set_option maxSynthPendingDepth 3

/-!
# Conjugating endomorphisms by an isomorphism
-/

@[expose] public section

namespace RamanujanPetersson.PB

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

variable {κ : Type*} [Field κ] {W V : WeierstrassCurve κ} [W.IsElliptic] [V.IsElliptic]

/-- Conjugation of endomorphisms by a pair of mutually inverse morphisms. -/
noncomputable def conjHom (a : Hom W V) (b : Hom V W) (hba : b.comp a = Hom.id W)
    (hab : a.comp b = Hom.id V) : Hom W W →+* Hom V V where
  toFun x := a.comp (x.comp b)
  map_one' := by rw [Hom.one_def, Hom.id_comp, hab, Hom.one_def]
  map_mul' x y := by
    show a.comp ((x.comp y).comp b) = (a.comp (x.comp b)).comp (a.comp (y.comp b))
    rw [Hom.comp_assoc x y b, Hom.comp_assoc a (x.comp b) (a.comp (y.comp b)),
      Hom.comp_assoc x b (a.comp (y.comp b)), ← Hom.comp_assoc b a (y.comp b), hba, Hom.id_comp]
  map_zero' := by simp [Hom.zero_comp, Hom.comp_zero]
  map_add' x y := by simp [Hom.add_comp, Hom.comp_add]

theorem conj_rel (θ : Isogeny W V) (θ' : Isogeny V W) (h1 : θ'.comp θ = Isogeny.id W)
    (h2 : θ.comp θ' = Isogeny.id V) (φ : Isogeny W W) (t : ℤ) (q : ℤ)
    (hrel : Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ + q • (1 : Hom W W) = 0) :
    Hom.ofIsogeny (θ.comp (φ.comp θ')) * Hom.ofIsogeny (θ.comp (φ.comp θ')) -
      t • Hom.ofIsogeny (θ.comp (φ.comp θ')) + q • (1 : Hom V V) = 0 := by
  have hba : (Hom.ofIsogeny θ').comp (Hom.ofIsogeny θ) = Hom.id W := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, h1, Hom.id_def]
  have hab : (Hom.ofIsogeny θ).comp (Hom.ofIsogeny θ') = Hom.id V := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, h2, Hom.id_def]
  have := congrArg (conjHom _ _ hba hab) hrel
  rw [map_add, map_sub, map_mul, map_zsmul, map_zsmul, map_one, map_zero] at this
  have e : conjHom _ _ hba hab (Hom.ofIsogeny φ) = Hom.ofIsogeny (θ.comp (φ.comp θ')) := by
    show (Hom.ofIsogeny θ).comp ((Hom.ofIsogeny φ).comp (Hom.ofIsogeny θ')) = _
    rw [Hom.ofIsogeny_comp_ofIsogeny, Hom.ofIsogeny_comp_ofIsogeny]
  rw [e] at this
  exact this

end RamanujanPetersson.PB
