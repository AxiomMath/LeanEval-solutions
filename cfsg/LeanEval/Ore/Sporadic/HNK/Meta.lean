module

public meta import Lean

/-!
# HN chain tables (meta level): the archive permutations, the 12 letters, the three Schreier trees

Computed at elaboration time from the corpus archive `arrays.txt` and `chain.txt` (words of the deeper
letters); they are only *materialised* (`#krows`) and then checked in the kernel (`Check*.lean`).
-/

public meta section

namespace CFSG.LeanEval.Ore.HNK.M

/-- the corpus archive `CFSG/Sporadic/HNSchreier/Data/arrays.txt`, read from the `cfsg` package checkout -/
def archStr : String :=
  include_str ".."/".."/".."/".."/".lake"/"packages"/"cfsg"/"CFSG"/"Sporadic"/"HNSchreier"/"Data"/"arrays.txt"
/-- the words of the deeper letters (formerly `chain.txt`, inlined: the build syncs only `.lean` files) -/
def chainStr : String :=
  "3 1 2 1 3 1 2 1 2 1 3 1 3 1 3 1 3 1 3 0 2 0 2 0 2 0 2 0 2 0 3 0 3 0 2 0 3 0 2\n3 1 2 1 3 1 2 1 2 1 3 1 3 1 3 1 3 1 3 1 2 0 2 0 2 0 2 0 2 0 3 0 3 0 2 0 3 0 2\n3 1 3 1 3 1 3 1 2 1 2 1 2 1 3 1 3 1 2 1 2 1 2 1 2 1 3 1 2 0 3 0 3 0 3 0 2 0 3 0 2 0 2 0 3 0 2 0 2 0 2 0 2 0 2 0 3\n2 1 3 1 3 1 3 1 3 1 3 1 2 1 3 1 3 1 2 1 3 1 2 1 2 1 2 1 3 0 2 0 3 0 3 0 3 0 3 0 2 0 2 0 3 0 3 0 3 0 2 0 2 0 2 0 2\n5 7 5 7 7 7 5 6 5 6 6 5 7 7 5 6 6 4 7 7 4 7 4 6 6 6 4 6\n7 5 7 7 7 5 6 5 6 6 5 7 7 4 6 6 4 7 7 4 7 4 6 6 6 4 6 4\n5 6 5 6 5 6 5 6 6 5 7 7 5 6 6 6 4 7 7 4 6 6 6 4 6 4 7 7 4\n5 6 6 5 7 5 7 7 7 5 6 6 5 7 7 7 4 6 6 4 7 7 4 7 4 7 4 7 4\n"

def n : Nat := 1140000

def hexVal (c : Char) : Nat :=
  if c.toNat ≥ 48 ∧ c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

def archBytes : ByteArray := Id.run do
  let lines := archStr.splitOn "\n"
  let mut out := ByteArray.empty
  let mut first := true
  for l in lines do
    if first then first := false; continue
    let cs := l.trimAscii.toString.toList.toArray
    let mut i := 0
    while i + 1 < cs.size do
      out := out.push (UInt8.ofNat (16 * hexVal cs[i]! + hexVal cs[i+1]!))
      i := i + 2
  return out

def le32 (b : ByteArray) (k : Nat) : Nat :=
  (b.get! k).toNat + 256 * (b.get! (k+1)).toNat + 65536 * (b.get! (k+2)).toNat +
    16777216 * (b.get! (k+3)).toNat

def gen (c : Nat) : Array Nat := (List.range n).toArray.map fun r => le32 archBytes (12 + 8 * r + 4 * c)

def invArr (a : Array Nat) : Array Nat := Id.run do
  let mut r := Array.replicate a.size 0
  for i in [0:a.size] do
    r := r.set! a[i]! i
  return r

def words : Array (List Nat) :=
  (chainStr.splitOn "\n").toArray.filterMap fun l =>
    if l.trimAscii.isEmpty then none else some ((l.splitOn " ").map String.toNat!)

def idArr : Array Nat := (List.range n).toArray

/-- product of letters `w = [l₁,…,lₖ]` (leftmost acts last) -/
def permOfWord (letters : Array (Array Nat)) (w : List Nat) : Array Nat :=
  w.foldr (fun l acc => acc.map fun y => letters[l]![y]!) idArr

/-- the 12 letters: 0 = a0, 1 = a0⁻¹, 2 = a1, 3 = a1⁻¹, then the words of `chain.txt` -/
def letters : Array (Array Nat) := Id.run do
  let a0 := gen 0
  let a1 := gen 1
  let mut ls : Array (Array Nat) := #[a0, a0, a1, invArr a1]
  for w in words do
    ls := ls.push (permOfWord ls w)
  return ls

structure Tree where
  pts : Array Nat
  pos : Array Nat
  par : Array Nat
  lab : Array Nat

def bfs (ls : Array (Array Nat)) (root : Nat) (lv : List Nat) : Tree := Id.run do
  let mut pos : Array Nat := Array.replicate n n
  let mut pts : Array Nat := #[root]
  let mut par : Array Nat := #[0]
  let mut lab : Array Nat := #[0]
  pos := pos.set! root 0
  let mut h := 0
  while h < pts.size do
    let p := pts[h]!
    for l in lv do
      let q := ls[l]![p]!
      if pos[q]! == n then
        pos := pos.set! q pts.size
        pts := pts.push q
        par := par.push h
        lab := lab.push l
    h := h + 1
  return ⟨pts, pos, par, lab⟩

def lv : Nat → List Nat
  | 0 => [0, 2, 3]
  | 1 => [4, 5, 6, 7]
  | _ => [8, 9, 10, 11]

def base : Nat → Nat
  | 0 => 0
  | 1 => 1
  | _ => 3

def tree (i : Nat) : Tree := bfs letters (base i) (lv i)

/-- level 0 is indexed by points: parent point and label of the node `k` -/
def par0 : Array Nat :=
  let T := tree 0
  (List.range n).toArray.map fun k => if k == 0 then 0 else T.pts[T.par[T.pos[k]!]!]!

def lab0 : Array Nat :=
  let T := tree 0
  (List.range n).toArray.map fun k => if k == 0 then 0 else T.lab[T.pos[k]!]!

end CFSG.LeanEval.Ore.HNK.M
