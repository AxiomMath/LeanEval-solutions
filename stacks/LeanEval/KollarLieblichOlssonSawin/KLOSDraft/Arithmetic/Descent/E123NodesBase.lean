module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Tower
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Conc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123PtsBC

set_option maxSynthPendingDepth 3

/-!
# Base-change plumbing for the descent from `F̄` to `F` (split off `E123Nodes.lean`)

These two lemmas used to sit in `E123Nodes.lean`; they live here so that the model files
(`E123Model`, `E123ModelProof`, `E123Sections`, ...) do not import `E123Nodes`, which now depends on
them (the proof of `lang_neron_bar_weak` uses `exists_abelianScheme_model`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- An abelian variety stays an abelian variety after a field extension `K'/K`
(Stacks: geometric integrality / properness are stable). -/
theorem isAbelianVariety_baseChange (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
    [IsCommMonObj A] [IsAbelianVariety K A] (K' : Type u) [Field K'] [Algebra K K'] :
    IsAbelianVariety K' ((baseChangeFun K K').obj A) :=
  AlgebraicGeometry.isAbelianVariety_pullbackObj (K := K') A

theorem isCommMonObj_baseChange (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
    [IsCommMonObj A] (K' : Type u) [Field K'] [Algebra K K'] :
    IsCommMonObj ((baseChangeFun K K').obj A) :=
  Functor.isCommMonObj_obj (F := Over.pullback (specStruct K K')) (M := A)

end KLOS.Descent.E123

end
