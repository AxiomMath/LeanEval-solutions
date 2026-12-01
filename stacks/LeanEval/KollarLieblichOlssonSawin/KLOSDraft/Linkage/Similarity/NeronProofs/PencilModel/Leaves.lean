module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.LeafA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.LeafF
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.LeafB

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaves of `exists_pencilModel`  (book 8.4.7 steps (a)–(d), `blueprint/B-descent.md` §1.2)

The geometry of the graph closure is split into three proved leaves (assembled in `Main.lean`):

* `exists_kModel` (A): spreading out to a field `k` finitely generated over `ℚ`, the open
  `U₀ ⊆ 𝔸¹_K` (all bad closed points, the members containing a `B_j`, `∞` and the finitely many
  rational points outside `G` removed), `T = Γ|_U` smooth projective over `U` with geometrically
  connected fibres.
* `kModel_graphModel` (F): the fibres `C_u ≅ Γ_u` over `k`-rational points, injectivity of `par`.
* `graphModel_pencilModel` (B): `Pic(W)` for `W = Γ|_{U₀}`: the classes `E_i`, `M`, and relations.

Each leaf has the hypotheses of `exists_pencilModel` (shared via `variable`/`include`).
-/
