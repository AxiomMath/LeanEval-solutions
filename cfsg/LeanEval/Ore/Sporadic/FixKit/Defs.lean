module

public import CFSG.Certificates.Kernel.MonsterConv.PermValid
public import Certificates.Data.Kernel.YModel.Model
public import CFSG.Certificates.Kernel.Common.Lce

public section

/-! # FixKit: exact fixed-point counts of words of permutations on `n ≤ 2^k` points

Permutations are given as Beneš networks (`#kc_benes`) of the plane form of table columns
`colPlK k n rec RAW c`: `RAW` is a Nat holding `n` records of `rec` bits (a multiple of 32), column `c`
at bit offset `32 c` of each record, 32-bit little-endian entries; points `n ≤ q < 2^k` are fixed.
-/

namespace FixKit

open CFSG.KC CFSG.KC.Loop CFSG.KC.MonsterConv.Perm

/-- Plane stack (`k` planes of `2^k` bits) of column `c` of `RAW`, identity above `n`. -/
@[expose] noncomputable def colPlK (k n rec RAW c : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nat_lit 0)
    (fun b acc => Nat.lor acc (Nat.shiftLeft
      (Nat.lor (rawPlane RAW rec (Nat.shiftLeft (nat_lit 1) k) k c b)
        (Nat.land (idPlane (Nat.shiftLeft (nat_lit 1) k) b)
          (Nat.xor (ones (Nat.shiftLeft (nat_lit 1) k)) (ones n))))
      (Nat.mul b (Nat.shiftLeft (nat_lit 1) k)))) k

/-- A net is valid and its plane form is column `c` of the table. -/
@[expose] noncomputable def netChkK (k n rec RAW c N : Nat) : Bool :=
  andB (netValid k N)
    (Nat.beq (netApply k (Nat.shiftLeft (nat_lit 1) k)
      (repU (Nat.shiftLeft (nat_lit 1) k) k) N (idP k)) (colPlK k n rec RAW c))

/-- Fixed-point bitset of the composite of the nets, all `k` planes at once. -/
@[expose] noncomputable def fixSetK (k : Nat) (Ns : List Nat) : Nat :=
  fixedSet k (netsApply k (Nat.shiftLeft (nat_lit 1) k)
    (repU (Nat.shiftLeft (nat_lit 1) k) k) Ns (idP k))

/-- Fixed-point bitset after the first `j` planes, one identity plane at a time (memory `1/k`). -/
@[expose] noncomputable def fixAccP (k : Nat) (Ns : List Nat) (j : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (ones (Nat.shiftLeft (nat_lit 1) k))
    (fun b acc => Nat.land acc (Nat.xor (ones (Nat.shiftLeft (nat_lit 1) k))
      (Nat.xor (netsApply k (Nat.shiftLeft (nat_lit 1) k) (nat_lit 1) Ns
        (idPlane (Nat.shiftLeft (nat_lit 1) k) b)) (idPlane (Nat.shiftLeft (nat_lit 1) k) b)))) j

@[expose] noncomputable def fixSetP (k : Nat) (Ns : List Nat) : Nat := fixAccP k Ns k

/-- Check `|Fix| = F` (padding `2^k - n` excluded), words over letters `< m` with nets `L`. -/
@[expose] noncomputable def fixOKK (k n : Nat) (L : Nat → Nat) (m : Nat) (w : List Nat) (F : Nat) : Bool :=
  w.all (fun l => Nat.blt l m) &&
    Nat.beq (popcount (fixSetK k (w.map L)) (Nat.shiftLeft (nat_lit 1) k))
      (Nat.add F (Nat.sub (Nat.shiftLeft (nat_lit 1) k) n))

@[expose] noncomputable def fixOKP (k n : Nat) (L : Nat → Nat) (m : Nat) (w : List Nat) (F : Nat) : Bool :=
  w.all (fun l => Nat.blt l m) &&
    Nat.beq (popcount (fixSetP k (w.map L)) (Nat.shiftLeft (nat_lit 1) k))
      (Nat.add F (Nat.sub (Nat.shiftLeft (nat_lit 1) k) n))

end FixKit
