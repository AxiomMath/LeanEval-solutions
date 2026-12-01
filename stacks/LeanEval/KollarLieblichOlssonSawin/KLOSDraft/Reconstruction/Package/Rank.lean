module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Sweep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.RankCore

set_option maxSynthPendingDepth 3

/-!
# `h⁰ ≥ 3` for very ample divisors in dimension `≥ 2`

The statement `KLOS.VeryAmpleModel.three_le_finrank` lives in `RankCore.lean` (so that it can be
used by `BertiniApply.lean`, which `Sweep.lean` imports).
-/
