module

public import LeanEval.Ore.Sporadic.Fi22b.LabelDefs
public import LeanEval.Ore.Sporadic.Fi22b.Adj

/-!
# `Fi22`: definitions for the adjacency-row certificate

Boolean checks `adjRowOK` / `adjShard` asserting that the stored adjacency table `ADJrow` of the
3510-point action of `Fi22` agrees with the adjacency computed from the level-1 point labels and
the Schreier transversals.  Route: kernel-checked certificate (see `Fi22b/AdjAll.lean`).
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb CFSG.KC.Enum CertificateChecks.KernelSpor

/-- Row `p` of `ADJrow` is the set of points `q` whose `G^(1)`-label seen from `p` is the
neighbour class: `q` is adjacent to `p` iff the level-0 transversal inverse sending `p` to `0`
sends `q` into the neighbour class. -/
@[expose] noncomputable def adjRowOK (p : ℕ) : Bool :=
  let R := Fi22PC.LR 0
  let k := rpos 12 (mask 12) (3510 * 12) R p
  decide (k < rcnt R) && (rpt 12 (mask 12) R k == p) &&
    (List.range 3510).all fun q =>
      adjb ADJrow p q == (tlab LTf 1 (dg (Fi22PC.TRI (roff 3510 (3510 * 12) R + k)) q) == cNb)

/-- Rows `lo, …, lo + n - 1` all satisfy `adjRowOK`. -/
@[expose] noncomputable def adjShard (lo n : ℕ) : Bool :=
  (List.range n).all fun d => adjRowOK (lo + d)

end CFSG.LeanEval.Ore.Fi22S
