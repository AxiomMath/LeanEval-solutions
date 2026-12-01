module

public import LeanEval.Ore.Sporadic.HN5b.Rep5

/-! Lexicographic comparison of adjacent lanes of `m` bit-planes (big-endian), used for injectivity. -/

public section

namespace Om

open CFSG.KC CFSG.KC.Loop CFSG.KC.Benes

/-- numeric value of the first `m` bits of lane `f` (`A i` the planes, big-endian) -/
@[expose] def Pv (A : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, f => 2 * Pv A m f + ((A m).testBit f).toNat

/-- `x` has no bits at or above `L` -/
@[expose] def Pl (L x : Nat) : Prop := ∀ q, L ≤ q → x.testBit q = false

theorem pl_pln' (L S s : Nat) : Pl L (pln L S s) := fun q hq => by
  rw [bits_pln L S s q]; have : ¬ q < L := by omega
  simp [this]

theorem pl_nt {L x : Nat} (hx : Pl L x) : Pl L (nt L x) := fun q hq => by
  unfold nt
  show (ONE L ^^^ x).testBit q = false
  rw [Nat.testBit_xor, testBit_ONE, hx q hq]
  have : ¬ q < L := by omega
  simp [this]

theorem pl_and_left {L x y : Nat} (hx : Pl L x) : Pl L (Nat.land x y) := fun q hq => by
  show (x &&& y).testBit q = false
  rw [Nat.testBit_and, hx q hq]; rfl

theorem pl_or {L x y : Nat} (hx : Pl L x) (hy : Pl L y) : Pl L (Nat.lor x y) := fun q hq => by
  show (x ||| y).testBit q = false
  rw [Nat.testBit_or, hx q hq, hy q hq]; rfl

theorem pl_xor {L x y : Nat} (hx : Pl L x) (hy : Pl L y) : Pl L (Nat.xor x y) := fun q hq => by
  show (x ^^^ y).testBit q = false
  rw [Nat.testBit_xor, hx q hq, hy q hq]; rfl

theorem pl_shr1 {L x : Nat} (hx : Pl L x) : Pl L (Nat.shiftRight x 1) := fun q hq => by
  show (x >>> 1).testBit q = false
  rw [Nat.testBit_shiftRight]; exact hx _ (by omega)


theorem testBit_nt_lt (L x : Nat) {q : Nat} (hq : q < L) : (nt L x).testBit q = !x.testBit q := by
  unfold nt
  show (ONE L ^^^ x).testBit q = _
  rw [Nat.testBit_xor, testBit_ONE]
  simp [hq]

theorem testBit_pln0 (L S : Nat) {q : Nat} (hq : q < L) : (pln L S 0).testBit q = S.testBit q := by
  rw [bits_pln L S 0 q]; simp [hq]

theorem testBit_pln1 (L S : Nat) {q : Nat} (hq : q < L) : (pln L S 1).testBit q = S.testBit (L + q) := by
  rw [bits_pln L S 1 q]; simp [hq]

theorem cmpStep_bit0 (L S a : Nat) {f : Nat} (hf : f < L) :
    (cmpStep L S a).testBit f = ((pln L S 0).testBit f ||
      ((pln L S 1).testBit f && !a.testBit f && a.testBit (f + 1))) := by
  unfold cmpStep
  show ((((pln L S 0) ||| ((pln L S 1 &&& nt L a) &&& (a >>> 1))) |||
    ((pln L S 1 &&& nt L (a ^^^ (a >>> 1))) <<< L))).testBit f = _
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, testBit_nt_lt L a hf]
  have : ¬ (L ≤ f) := by omega
  simp [this, Nat.add_comm 1 f]

theorem cmpStep_bit1 (L S a : Nat) {f : Nat} (hf : f < L) :
    (cmpStep L S a).testBit (L + f) =
      ((pln L S 1).testBit f && !(a.testBit f ^^ a.testBit (f + 1))) := by
  unfold cmpStep
  show ((((pln L S 0) ||| ((pln L S 1 &&& nt L a) &&& (a >>> 1))) |||
    ((pln L S 1 &&& nt L (a ^^^ (a >>> 1))) <<< L))).testBit (L + f) = _
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft]
  have h1 : (pln L S 0).testBit (L + f) = false := by
    rw [bits_pln L S 0 (L + f)]; have : ¬ (L + f < L) := by omega
    simp [this]
  have h2 : ((pln L S 1 &&& nt L a) &&& (a >>> 1)).testBit (L + f) = false := by
    rw [Nat.testBit_and, Nat.testBit_and, (pl_pln' L S 1) (L + f) (by omega)]; rfl
  rw [h1, h2, show L + f - L = f by omega, Nat.testBit_and, testBit_nt_lt L _ hf, Nat.testBit_xor,
    Nat.testBit_shiftRight]
  simp [show L ≤ L + f by omega, Nat.add_comm 1 f]


theorem strictN_eq'' (y : Nat) (k : Nat → Nat) : strictN y k = k y := by cases y <;> rfl

theorem cmp_arith (p q : Nat) (x y : Bool) :
    (decide (p < q) || (decide (p = q) && !x && y)) = decide (2 * p + x.toNat < 2 * q + y.toNat) ∧
    (decide (p = q) && !(x ^^ y)) = decide (2 * p + x.toNat = 2 * q + y.toNat) := by
  by_cases h1 : p < q <;> by_cases h2 : p = q <;> cases x <;> cases y <;>
    simp [h1, h2, Bool.toNat] <;> omega

theorem cmpFold_inv {L : Nat} {A : Nat → Nat} (hA : ∀ i, Pl L (A i)) (m : Nat) :
    ∀ f, f + 1 < L →
      (pln L (cmpFold L A m) 0).testBit f = decide (Pv A m f < Pv A m (f + 1)) ∧
      (pln L (cmpFold L A m) 1).testBit f = decide (Pv A m f = Pv A m (f + 1)) := by
  induction m with
  | zero =>
    intro f hf
    have hf' : f < L := by omega
    show (pln L (Nat.shiftLeft (ONE L) L) 0).testBit f = _ ∧ (pln L (Nat.shiftLeft (ONE L) L) 1).testBit f = _
    rw [testBit_pln0 L _ hf', testBit_pln1 L _ hf']
    show ((ONE L) <<< L).testBit f = _ ∧ ((ONE L) <<< L).testBit (L + f) = _
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, show L + f - L = f by omega, testBit_ONE]
    simp [Pv, hf', testBit_ONE, show ¬ (L ≤ f) by omega]
  | succ m ih =>
    intro f hf
    have hf' : f < L := by omega
    have hcs : cmpFold L A (m + 1) = cmpStep L (cmpFold L A m) (A m) := by
      show strictN (cmpFold L A m) (fun S => cmpStep L S (A m)) = _
      rw [strictN_eq'']
    rw [hcs, testBit_pln0 L _ hf', testBit_pln1 L _ hf', cmpStep_bit0 L _ _ hf', cmpStep_bit1 L _ _ hf']
    obtain ⟨i1, i2⟩ := ih f hf
    have a := cmp_arith (Pv A m f) (Pv A m (f + 1)) ((A m).testBit f) ((A m).testBit (f + 1))
    rw [i1, i2]
    exact ⟨a.1, a.2⟩

end Om
