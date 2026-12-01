module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue

set_option maxSynthPendingDepth 3

/-!
# A function regular in codimension one on a proper normal variety is algebraic over `k`

(Hartogs + finiteness of `Γ(X, 𝒪)`.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Rat.Pole

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem exists_pole_codimOne_aux [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]
    (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ g : X.functionField, Transcendental k g →
      ∃ y : CodimOne X, g ∉ Set.range (algebraMap (X.presheaf.stalk y.1) X.functionField) := by
  letI := functionFieldAlgebra f
  intro g hg
  by_contra hno
  push Not at hno
  haveI := hX.irreducible
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hg isAlgebraic_zero
  obtain ⟨a, ha⟩ := Scheme.exists_germ_eq_of_forall_zero_le_ord (⊤ : X.Opens) hg0
    (fun y hy _ => (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hg0).1
      (by obtain ⟨c, hc⟩ := hno ⟨y, hy⟩; exact ⟨c, hc⟩))
  letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  haveI : Module.Finite k Γ(X, ⊤) := finite_constantField f
  let φ : Γ(X, ⊤) →ₐ[k] X.functionField :=
    { (X.germToFunctionField ⊤).hom with
      commutes' := fun r => rfl }
  have hint : IsIntegral k a := Algebra.IsIntegral.isIntegral a
  apply hg
  have : IsAlgebraic k (φ a) := (hint.map φ).isAlgebraic
  convert this using 1
  exact ha.symm

end KLOS.Rat.Pole

end
