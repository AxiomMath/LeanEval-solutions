module

public import LeanEval.Ore.Sporadic.Fi24Big.Data
public import CFSG.Certificates.Kernel.Enum.Defs

/-!
# Fi24' compact tables: pointwise lookups in kernel style

All hot definitions use `Nat.rec` / `nIf` / `fld` on small leaves (512 bytes), so the kernel
evaluates a lookup in microseconds.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.KC.Enum

/-- the letter table `l` (corpus coordinates), at `x < 307200`: one 1216-byte leaf holds the 19
bit-planes of the block of `x` -/
@[expose] noncomputable def Lc (l x : Nat) : Nat :=
  strictN (D.PLN (Nat.add (Nat.mul l (nat_lit 600)) (Nat.shiftRight x (nat_lit 9)))) (fun lf =>
    Nat.rec (motive := fun _ => Nat) (nat_lit 0)
      (fun k ih => Nat.lor ih (Nat.shiftLeft
        (Nat.land (Nat.shiftRight lf (Nat.add (Nat.mul k (nat_lit 512)) (Nat.land x (nat_lit 511))))
          (nat_lit 1)) k)) (nat_lit 19))

/-- the relabelling swaps `(i, chainBase i)`, `i = 1..5` (an involution) -/
@[expose] noncomputable def piF (y : Nat) : Nat :=
  nIf(Nat.beq y (nat_lit 1), nat_lit 305530, nIf(Nat.beq y (nat_lit 305530), nat_lit 1,
  nIf(Nat.beq y (nat_lit 2), nat_lit 5604, nIf(Nat.beq y (nat_lit 5604), nat_lit 2,
  nIf(Nat.beq y (nat_lit 3), nat_lit 221549, nIf(Nat.beq y (nat_lit 221549), nat_lit 3,
  nIf(Nat.beq y (nat_lit 4), nat_lit 266275, nIf(Nat.beq y (nat_lit 266275), nat_lit 4,
  nIf(Nat.beq y (nat_lit 5), nat_lit 186844, nIf(Nat.beq y (nat_lit 186844), nat_lit 5, y))))))))))

/-- the letter `l` in relabelled coordinates -/
@[expose] noncomputable def Ltf (l y : Nat) : Nat := piF (Lc l (piF y))

/-- 4-byte word `e` of a tree -/
@[expose] noncomputable def w4 (T : Nat → Nat) (e : Nat) : Nat :=
  fld(T (Nat.shiftRight e (nat_lit 7)), Nat.mul (nat_lit 32) (Nat.land e (nat_lit 127)),
    nat_lit 4294967295)

/-- node offsets of the six levels -/
@[expose] noncomputable def noff (i : Nat) : Nat :=
  nIf(Nat.beq i (nat_lit 0), nat_lit 0, nIf(Nat.beq i (nat_lit 1), nat_lit 306936,
  nIf(Nat.beq i (nat_lit 2), nat_lit 582200, nIf(Nat.beq i (nat_lit 3), nat_lit 800600,
  nIf(Nat.beq i (nat_lit 4), nat_lit 893912, nat_lit 894155)))))

@[expose] noncomputable def cntF (i : Nat) : Nat :=
  nIf(Nat.beq i (nat_lit 0), nat_lit 306936, nIf(Nat.beq i (nat_lit 1), nat_lit 275264,
  nIf(Nat.beq i (nat_lit 2), nat_lit 218400, nIf(Nat.beq i (nat_lit 3), nat_lit 93312,
  nIf(Nat.beq i (nat_lit 4), nat_lit 243, nat_lit 3)))))

/-- `par << 5 | lab` of node `k` of level `i` -/
@[expose] noncomputable def PLf (i k : Nat) : Nat := w4 D.PLT (Nat.add (noff i) k)

/-- `τ_{i,k}(i)` -/
@[expose] noncomputable def PTf (i k : Nat) : Nat := w4 D.PTT (Nat.add (noff i) k)

/-- `pos i y` -/
@[expose] noncomputable def POSf (i y : Nat) : Nat := w4 D.POST (Nat.add (Nat.mul i (nat_lit 306936)) y)

/-- local check at node `k` of level `i` -/
@[expose] noncomputable def chkNode (i k : Nat) : Bool :=
  bIf(Nat.beq k (nat_lit 0),
    Nat.beq (PTf i k) i,
    bAnd(Nat.blt (Nat.shiftRight (PLf i k) (nat_lit 5)) k,
    bAnd(Nat.blt (Nat.land (PLf i k) (nat_lit 31)) (nat_lit 26),
    bAnd(Nat.beq (PTf i k) (Ltf (Nat.land (PLf i k) (nat_lit 31))
        (PTf i (Nat.shiftRight (PLf i k) (nat_lit 5)))),
    bAnd(Nat.beq (POSf i (PTf i k)) k,
         allN i (fun j => Nat.beq (Ltf (Nat.land (PLf i k) (nat_lit 31)) j) j))))))

/-- nodes `lo ≤ k < lo + len` of level `i` -/
@[expose] noncomputable def chkRange (i lo len : Nat) : Bool :=
  allN len (fun j => chkNode i (Nat.add lo j))

end CFSG.LeanEval.Ore.Fi24S
