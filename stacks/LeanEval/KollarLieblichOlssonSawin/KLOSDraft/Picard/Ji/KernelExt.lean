module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExt.NoHk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExt.BC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExt.BCFacts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExt.BCFacts2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExt.Final

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Ji, field-extension step: the assembly of `Kernel.lean` run over an arbitrary extension `K ⊇ k`

Goal: `KLOS.Ji.lefschetz_cl_hypersurface_dense_fg_ext'`, the leaf of `DescentNTD.lean` (same
statement as `lefschetz_cl_hypersurface_dense_fg_ext`): for `k` f.g. over `ℚ` and any `K ⊇ k` the
sections `s ∈ V` with `Z(s)` an `NPVar` and `Z(s)_K ⊆ X_K` `LefschetzGood` are Zariski dense.

Structure.
* `lefschetzGood_of_goodFibre_nohk`: `lefschetzGood_of_goodFibre` without `EssFiniteType ℚ k` (that
  hypothesis is unused; the torsion input enters only through `hu`).  Applied over `K`.
* Base change layer (`bcMapEq`, `qBC`, `jBC`, `uBC`, proved compatibilities `bc_hcomm`,
  `exists_fibre_lift_bc`, open/closed immersions) and proved base-change facts (`npvar_bc`, ...,
  `isRegPt_bcMap_codimOne`); `lefschetzGood_of_goodFibre_ext` derives `GeomGood f K ι` from them.
* `neron_specialization_Pn_ext'`, `exists_dense_forms_ext`, `BertiniGoodExt` + generic,
  `AdmissibleExt`, `exists_admissible_family_ext`, `dense_good_of_admissible_ext`,
  `exists_good_subspaces_ext`, and the final theorem.

Two hypotheses of `lefschetzGood_of_goodFibre` do NOT survive base change and are replaced by
geometric ones: `hCart` (UFD-ness of local rings) by regularity `hRegZ` of the points of `X` under
the codimension-one points of `Z`; `hirr` (irreducibility of `q⁻¹(Δ)` for prime divisors `Δ` of
`ℙᵐ_k`) by the same statement for prime divisors of `ℙᵐ_K` (`hirrK`), which needs a separate
genericity statement (`exists_generic_irreducible_fibres_bc`).

`DescentNTD.lean` cannot be imported here (it will import this file), so the Néron input is


The file is split into the modules `KernelExt/{NoHk,BC,BCFacts,BCFacts2,Final}.lean`.
-/
