module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S2Proofs.Morphism
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S2Proofs.Integral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S2Proofs.Finiteness
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S2Proofs.QuasiFinite

set_option maxSynthPendingDepth 3


/-!
# S2: the maps D_c ∩ U ⟶ 𝔸¹ are integral dominant quasi-finite of finite type
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

/-- The structure morphism of `D_c ∩ U` is the composite through `g` (this is a bookkeeping
fact: `g` is a morphism over `Spec k`, because `f` is a section of `𝒪` defined over `k`). -/
theorem Pencil.Yg_comp_toSpec (P : Pencil L m₁) (c : C) :
    P.Yg fC c ≫ AffLine.toSpec k = P.Yf fC c :=
  Pencil.Yg_comp_toSpec' P c

/-- **S2a.** `D_c ∩ U` is integral: it is a non-empty (as `c ∈ U`) open subscheme of the integral
scheme `D_c = closure {c}` (reduced induced structure, `Stacks.Chow.isIntegral_integralComponentAt`). -/
theorem Pencil.Good.isIntegral_Y {P : Pencil L m₁} (hP : P.Good fC) (c : C) (hc : coheight c = 0) :
    IsIntegral (P.Y c) :=
  Pencil.isIntegral_Y_aux hP c hc

/-- **S2b.** `D_c ∩ U` is of finite type over `k` (open in a closed subscheme of the proper
`C`) and `g_c` is quasi-compact (noetherian source). -/
theorem Pencil.Good.locallyOfFiniteType_and_quasiCompact [IsProper fC]
    {P : Pencil L m₁} (hP : P.Good fC) (c : C) (hc : coheight c = 0) :
    LocallyOfFiniteType (P.Yf fC c) ∧ QuasiCompact (P.Yg fC c) :=
  ⟨P.locallyOfFiniteType_Yf c, P.quasiCompact_Yg c⟩

/-- **S2c.** `g_c` is locally quasi-finite: its fibres are closed in `D_c ∩ U`, hence in the
curve `D_c` (as `D_c` is a curve, `height c = 1`, and the fibre does not contain the generic point
because `g_c` is dominant onto the one-dimensional `𝔸¹` and has fibre over a closed point a proper
closed subset of an irreducible curve, so finite). -/
theorem Pencil.Good.locallyQuasiFinite [IsProper fC]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1)
    {P : Pencil L m₁} (hP : P.Good fC) (c : C) (hc : coheight c = 0) :
    LocallyQuasiFinite (P.Yg fC c) :=
  Pencil.locallyQuasiFinite_aux hcurve hP c hc

/-- **S2d.** `g_c` sends the generic point of the integral scheme `D_c ∩ U` to the generic point
of `𝔸¹` (this is `IsDominant` for integral schemes). -/
theorem Pencil.Good.generic [IsProper fC]
    {P : Pencil L m₁} (hP : P.Good fC) (c : C) (hc : coheight c = 0) :
    haveI := hP.isIntegral_Y c hc
    P.Yg fC c (genericPoint (P.Y c)) = genericPoint (AffLine k) :=
  Pencil.generic_aux hP c hc

end KLOS.S893

end
