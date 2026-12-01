module

public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3z
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3a

set_option maxSynthPendingDepth 3

/-!
# Spreading out invertible sheaves along a field extension (generic statement)

For `X₀` quasi-compact and quasi-separated over a field `k₁` and a field extension `K/k₁`:
`Pic(X₀ ×_{k₁} K) = colim_{k₂ ⊆ K f.g. over k₁} Pic(X₀ ×_{k₁} k₂)`; the statement is split in
surjectivity (`exists_stage_pic`) and injectivity (`exists_stage_pic_eq`) parts.  Everything here is
for a general `X₀` (e.g. a proper finitely presented `k`-scheme `T` over `k₁ = k`), not only for
the family schemes of the G3 glue.  Sorried leaves: see `blueprint/B-LNT-G3-glueB4.md`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules

universe u

namespace KLOS.Descent.Glue

section Generic

variable {k₁ : Type u} [Field k₁]

-- `exists_stage_pic` is in `GlueB4P3z.lean`; `exists_stage_pic_eq` in `GlueB4P3a.lean`.

end Generic

end KLOS.Descent.Glue

end
