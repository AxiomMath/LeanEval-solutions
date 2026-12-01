module

public import LeanEval.Ore.Sporadic.Fi23.BigTables
public import LeanEval.Ore.Sporadic.Fi23.Tab.Data0
public import LeanEval.Ore.Sporadic.Fi23.Tab.Data1
public import LeanEval.Ore.Sporadic.Fi23.Tab.Data2
public import LeanEval.Ore.Sporadic.Fi23.Tab.DataP
public import CFSG.Certificates.Kernel.Spor.RawOrbEval

/-!
# Fi23 compact tables: packed lookups and the fast pointwise evaluators

* `PLn i` (i < 6): entry `k` (21 bits at `21 k`) = `(PARJ i k <<< 5) ||| LABJ i k`;
* `PSn i` (i < 6): entry `x` (16 bits) = `POSJ i x` (65535 if `x` is not in tree `i`);
* `LTn l` (l < 24): entry `x` (15 bits) = `LL l x`;
* `DD0`: entry `r` (15 bits) = `ρ d r`.
All hot loops are in corpus style (`Nat.rec` / `nIf` / `strictN`, no `List`/`Option`/`ite`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23Tab

open CFSG.KC.Enum CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.KS.PEnum

/-- packed lookup of an entry of width `w` (mask `m = 2^w - 1`) -/
@[expose] def pk (w m T x : Nat) : Nat := fld(T, Nat.mul w x, m)

@[expose] def LTn (l : Nat) : Nat :=
  nIf(Nat.beq l (nat_lit 0), LT0, nIf(Nat.beq l (nat_lit 1), LT1, nIf(Nat.beq l (nat_lit 2), LT2,
  nIf(Nat.beq l (nat_lit 3), LT3, nIf(Nat.beq l (nat_lit 4), LT4, nIf(Nat.beq l (nat_lit 5), LT5,
  nIf(Nat.beq l (nat_lit 6), LT6, nIf(Nat.beq l (nat_lit 7), LT7, nIf(Nat.beq l (nat_lit 8), LT8,
  nIf(Nat.beq l (nat_lit 9), LT9, nIf(Nat.beq l (nat_lit 10), LT10, nIf(Nat.beq l (nat_lit 11), LT11,
  nIf(Nat.beq l (nat_lit 12), LT12, nIf(Nat.beq l (nat_lit 13), LT13, nIf(Nat.beq l (nat_lit 14), LT14,
  nIf(Nat.beq l (nat_lit 15), LT15, nIf(Nat.beq l (nat_lit 16), LT16, nIf(Nat.beq l (nat_lit 17), LT17,
  nIf(Nat.beq l (nat_lit 18), LT18, nIf(Nat.beq l (nat_lit 19), LT19, nIf(Nat.beq l (nat_lit 20), LT20,
  nIf(Nat.beq l (nat_lit 21), LT21, nIf(Nat.beq l (nat_lit 22), LT22, LT23)))))))))))))))))))))))

@[expose] def PLn (i : Nat) : Nat :=
  nIf(Nat.beq i (nat_lit 0), PL0, nIf(Nat.beq i (nat_lit 1), PL1, nIf(Nat.beq i (nat_lit 2), PL2,
  nIf(Nat.beq i (nat_lit 3), PL3, nIf(Nat.beq i (nat_lit 4), PL4, PL5)))))

@[expose] def PSn (i : Nat) : Nat :=
  nIf(Nat.beq i (nat_lit 0), PS0, nIf(Nat.beq i (nat_lit 1), PS1, nIf(Nat.beq i (nat_lit 2), PS2,
  nIf(Nat.beq i (nat_lit 3), PS3, nIf(Nat.beq i (nat_lit 4), PS4, PS5)))))

/-- letter table lookup -/
@[expose] def LTf (l x : Nat) : Nat := pk (nat_lit 15) (nat_lit 32767) (LTn l) x

/-- `(PARJ i k <<< 5) ||| LABJ i k` -/
@[expose] def PLf (i k : Nat) : Nat := pk (nat_lit 21) (nat_lit 2097151) (PLn i) k

@[expose] def posT (i q : Nat) : Nat := pk (nat_lit 16) (nat_lit 65535) (PSn i) q

@[expose] def dT (r : Nat) : Nat := pk (nat_lit 15) (nat_lit 32767) DD0 r

/-- `τ_{i,k}(x)` by walking the parents (fuel `f`) -/
@[expose] def tevR (i : Nat) (f : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ x => x)
    (fun _ ih k x => nIf(Nat.beq k (nat_lit 0), x,
      strictN (PLf i k) (fun e =>
        LTf (Nat.land e (nat_lit 31)) (ih (Nat.shiftRight e (nat_lit 5)) x)))) f

@[expose] def tevT (i k x : Nat) : Nat := tevR i k k x

/-- `τ_{i,k}⁻¹(x)` (inverse letter = `l xor 1`) -/
@[expose] def tinvR (i : Nat) (f : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ x => x)
    (fun _ ih k x => nIf(Nat.beq k (nat_lit 0), x,
      strictN (PLf i k) (fun e =>
        ih (Nat.shiftRight e (nat_lit 5)) (LTf (Nat.xor (Nat.land e (nat_lit 31)) (nat_lit 1)) x)))) f

@[expose] def tinvT (i k x : Nat) : Nat := tinvR i k k x

/-! ### Kernel checks (Boolean), one per table -/

@[expose] def chkLT (l : Nat) : Bool :=
  allN (nat_lit 31671) (fun x => Nat.beq (LTf l x) (LL l x))

@[expose] def chkPL (i : Nat) : Bool :=
  allN (CNT i) (fun k => bAnd(Nat.beq (Nat.shiftRight (PLf i k) (nat_lit 5)) (r32 (PARJ i) k),
    Nat.beq (Nat.land (PLf i k) (nat_lit 31)) (r32 (LABJ i) k)))

@[expose] def chkPS (i : Nat) : Bool :=
  allN (CNT i) (fun k => Nat.beq (posT i (r32 (PTSJ i) k)) k)

@[expose] def chkPOS0 (lo len : Nat) : Bool :=
  allN len (fun j => Nat.beq (posT (nat_lit 0) (Nat.add lo j)) (r32 (POSJ (nat_lit 0)) (Nat.add lo j)))

@[expose] def chkD (lo len : Nat) : Bool :=
  allN len (fun j => Nat.beq (dT (Nat.add lo j)) (Fi23S.dEv (Nat.add lo j)))

end CFSG.LeanEval.Ore.Fi23Tab

end
