module

public import LeanEval.Ore.Sporadic.B.P7K.OrbData
public import LeanEval.Ore.Sporadic.B.P7K.OrbDefs
public import LeanEval.Ore.Sporadic.B.P7K.Defs

/-!
# P7K: the pointwise checks of the orbit data

`cg k` is the coordinate vector (101 bits) of the point `k` in the basis `BWR` of the submodule `W`;
`chkB` is the equivariance `c_k · R_i = c_{LtN (i+5) k}`, `chkS` the sorted-table injectivity test.
-/

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.LeanEval.Ore.CertKitBig

/-- the `i`-th action matrix on `W` (rows are 101-bit numbers) -/
@[expose] def RRn (i : ℕ) : List ℕ :=
  if i = 0 then RR0 else if i = 1 then RR1 else if i = 2 then RR2 else if i = 3 then RR3 else RR4

/-- coordinates of the point `k` -/
@[expose] def cg (k : ℕ) : ℕ := tg 101 CT k

@[expose] def chkB (k : ℕ) : Bool :=
  (List.range 5).all fun i => XL 101 (RRn i) (cg k) == cg (LtN (i + 5) k)

@[expose] def chkS (k : ℕ) : Bool :=
  decide (tg 17 SINVt k < 80640) && decide (tg 17 SORTt k < 80640) &&
    (tg 17 SORTt (tg 17 SINVt k) == k) &&
    (!decide (k + 1 < 80640) || decide (cg (tg 17 SORTt k) < cg (tg 17 SORTt (k + 1))))

@[expose] def chkAll (k : ℕ) : Bool := chkB k && chkS k

end CFSG.LeanEval.Ore.P7K
