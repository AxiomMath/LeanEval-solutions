module

public import Certificates.Kernel.Sporadic.Fi22.X2069Final
public import LeanEval.Ore.Sporadic.Fi22b.Search
public import LeanEval.Ore.Sporadic.Fi22b.Labels

/-!
# `Fi22`: definitions for the point-label invariance check

Boolean checks `fixB`, `tB`, `tOK` that every strong generator of the Schreier–Sims chain of
`Fi22` fixing the first `j` base points preserves the level-`j` point labels `tlab`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb CFSG.KC.Enum CertificateChecks.KernelSpor

/-- Does the strong generator `k` fix the first `j` base points? -/
@[expose] noncomputable def fixB (k j : ℕ) : Bool :=
  (List.range j).all fun m => dg (Fi22PC.S k) ([0, 1, 2, 3, 6, 4].getD m 0) ==
    [0, 1, 2, 3, 6, 4].getD m 0

/-- Does the strong generator `k` preserve the level-`j` label of every point? -/
@[expose] noncomputable def tB (k j : ℕ) : Bool :=
  (List.range 3510).all fun p => tlab LTf j (dg (Fi22PC.S k) p) == tlab LTf j p

/-- Point labels are invariant under every strong generator fixing the first `j` base points. -/
@[expose] noncomputable def tOK : Bool :=
  (List.range 19).all fun k => (List.range 7).all fun j => j == 0 || !fixB k j || tB k j

end CFSG.LeanEval.Ore.Fi22S
