module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.ResidueSep

set_option maxSynthPendingDepth 3

/-!
# `k` is separably closed in the residue field of a geometrically integral prime divisor
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.IsPairProof

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem separableClosure_residue_of_geomIntegral {Y : CodimOne X} (hY : IsGeomIntegralDiv f Y) :
    @separableClosure k (X.residueField Y.1) _ _ (FreshPair.resAlg f Y.1) = ⊥ := by
  have hint := (primeDivisorOf Y).integral
  haveI : IsIntegral (primeDivisorOf Y).idealSheaf.subscheme := hint
  haveI : GeometricallyIntegral ((primeDivisorOf Y).idealSheaf.subschemeι ≫ f) := hY
  haveI : GeometricallyIrreducible ((primeDivisorOf Y).idealSheaf.subschemeι ≫ f) := inferInstance
  have tfae := geometricallyIrreducible_tfae_functionField k (primeDivisorOf Y).idealSheaf.subscheme
    ((primeDivisorOf Y).idealSheaf.subschemeι ≫ f)
    (genericPoint (primeDivisorOf Y).idealSheaf.subscheme) (genericPoint_spec _)
  have h1 := (tfae.out 1 3).1 this
  exact FreshPair.separableClosure_residue_down f (primeDivisorOf Y).idealSheaf.subschemeι _ Y.1
    (Stacks.Divisors.PrimeDivisor.genericPoint_ofCoheightOne Y.1 Y.2) h1

end KLOS.NicePencil.IsPairProof

end
