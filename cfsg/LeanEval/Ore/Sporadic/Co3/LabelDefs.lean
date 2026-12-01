module

public import LeanEval.Ore.Sporadic.Co3.GensCodes
public import LeanEval.Ore.Sporadic.Co3.Labels

/-! # Co₃: boolean label-invariance checks

Defines the boolean checks `fixB`, `tB`, `pB`, `tOK`, `pOK` that the labels are preserved by the strong generators, and proves `tOK` by `decide +kernel`.
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

open CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb CFSG.KC.Enum CertificateChecks.KernelSpor.Co3C

@[expose] noncomputable def fixB (k j : ℕ) : Bool := (List.range j).all fun m => dg (S k) m == m

@[expose] noncomputable def tB (k j : ℕ) : Bool :=
  (List.range 276).all fun p => tlab LTf j (dg (S k) p) == tlab LTf j p

@[expose] noncomputable def pB (k j : ℕ) : Bool :=
  (List.range 276).all fun p => (List.range 276).all fun q =>
    plab LPf j (dg (S k) p) (dg (S k) q) == plab LPf j p q

/-- Point labels are invariant under every strong generator fixing the first `j` base points. -/
@[expose] noncomputable def tOK : Bool :=
  (List.range 14).all fun k => (List.range 8).all fun j => !fixB k j || tB k j

/-- Pair labels (level `j`) likewise. -/
@[expose] noncomputable def pOK (j : ℕ) : Bool :=
  (List.range 14).all fun k => !fixB k j || pB k j

theorem tOK_true : tOK = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

end CFSG.LeanEval.Ore.Co3S
