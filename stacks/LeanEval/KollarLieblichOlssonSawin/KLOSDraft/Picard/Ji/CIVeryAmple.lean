module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Base
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreImmersion

set_option maxSynthPendingDepth 3

/-!
# An ample invertible sheaf on a projective `k`-scheme has a very ample positive power

`Ji.IsVeryAmpleModule f (tpow X A a)` for some `a > 0`, from
`Stacks.AmpleFibreNeighbourhood.exists_generatesStalks_isImmersion_toProjectiveSpaceOver_of_isAmple`
(Tag 01VS in the form of generating sections), transported along `tpow ≅ tensorPowModule`,
and upgraded from immersion to closed immersion by properness.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Ji.CIA

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem isClosedImmersion_of_immersion_of_isProper {P : Scheme.{u}} (g : X ⟶ P)
    [IsImmersion g] (p : P ⟶ Spec (.of k)) [IsSeparated p] (hf : g ≫ p = f) [IsProper f] :
    IsClosedImmersion g := by
  subst hf
  haveI : IsProper g := IsProper.of_comp g p
  exact (IsClosedImmersion.iff_isProper_and_mono g).mpr ⟨inferInstance, inferInstance⟩

theorem exists_pow_veryAmple' (hX : NPVar X k f) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) :
    ∃ a : ℕ, 0 < a ∧ IsVeryAmpleModule f (tpow X A a) := by
  haveI := hX.isProper
  have hA' : Stacks.Ample.IsAmple X A := (Stacks.AmpleBridge.isAmple_iff_isAmple X A).2 hA
  haveI : LocallyOfFiniteType f := inferInstance
  obtain ⟨d₀, hd₀, hall⟩ :=
    Stacks.AmpleFibreNeighbourhood.exists_generatesStalks_isImmersion_toProjectiveSpaceOver_of_isAmple
      f A hA'
  obtain ⟨r, t, ht, himm⟩ := hall d₀ le_rfl
  have ht' := Stacks.ProductFamilyTwist.generatesStalks_congr (KLOS.Gen.tpowIso A d₀).symm ht
  have heq := Stacks.AmpleFibreNeighbourhood.toProjectiveSpaceOver_congr f
    (KLOS.Gen.tpowIso A d₀).symm t ht ht'
  refine ⟨d₀, hd₀, r, _, ht', ?_⟩
  rw [heq]
  haveI := himm
  exact isClosedImmersion_of_immersion_of_isProper _ _ 
    (Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst t ht f)

end KLOS.Ji.CIA

end
