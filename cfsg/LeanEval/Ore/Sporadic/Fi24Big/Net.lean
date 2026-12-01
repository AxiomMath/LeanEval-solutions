module

public import LeanEval.Ore.Sporadic.Fi24Big.Lookup
public import Certificates.Kernel.Sporadic.Fi24Base.Glue

/-!
# Fi24' letter tables = the corpus Benes networks

`chkLetter l` compares, plane by plane and block by block, the bit-sliced data of letter `l`
(`D.PLN`) with the plane `planeL NW l (idPl k)`; the corpus has proved that the networks `NW`
realise the chain letters (`letters_LN`).  Hence `Lc l x = LN NW l x` for `x < 306936`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.KC.Enum CFSG.KC.Fi24Net CFSG.KC.Fi24NetPt CFSG.KS.Fi24Net CFSG.KS.Fi24NetPt CFSG.KD.Fi24Net

/-- valid bits of block `b` (the last block stops at `306936`) -/
@[expose] noncomputable def bmask (b : Nat) : Nat :=
  nIf(Nat.beq b (nat_lit 599), Nat.sub (Nat.shiftLeft (nat_lit 1) (nat_lit 248)) (nat_lit 1),
    Nat.sub (Nat.shiftLeft (nat_lit 1) (nat_lit 512)) (nat_lit 1))

@[expose] noncomputable def chkLetter (l : Nat) : Bool :=
  allN (nat_lit 19) (fun k => strictB (planeL NW l (idPl k)) (fun V =>
    allN (nat_lit 600) (fun b => Nat.beq (Nat.land (Nat.xor (Nat.shiftRight V (Nat.mul b (nat_lit 512)))
      (Nat.shiftRight (D.PLN (Nat.add (Nat.mul l (nat_lit 600)) b)) (Nat.mul k (nat_lit 512))))
      (bmask b)) (nat_lit 0))))

theorem strictN_eq' (y : Nat) (k : Nat → Nat) : strictN y k = k y := by cases y <;> rfl

theorem strictB_eq' (y : Nat) (k : Nat → Bool) : strictB y k = k y := by cases y <;> rfl

theorem bAnd_true {a b : Bool} (h : Bool.rec (motive := fun _ => Bool) false b a = true) :
    a = true ∧ b = true := by
  cases a <;> simp_all

theorem allBlk_true {b : Nat} {f : Nat → Bool} : ∀ {len : Nat}, allBlk b f len = true →
    ∀ l < len, f (b + l) = true
  | 0, _, l, hl => absurd hl (Nat.not_lt_zero l)
  | len + 1, h, l, hl => by
    have h' : Bool.rec (motive := fun _ => Bool) false (allBlk b f len) (f (Nat.add b len)) = true := h
    obtain ⟨h1, h2⟩ := bAnd_true h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · exact allBlk_true h2 l hl
    · exact h1

theorem allN_true {n : Nat} {f : Nat → Bool} (h : allN n f = true) : ∀ i < n, f i = true := by
  intro i hi
  have h' : Bool.rec (motive := fun _ => Bool) false
      (Nat.rec (motive := fun _ => Bool) true
        (fun h ih => Bool.rec (motive := fun _ => Bool) false ih (allBlk (Nat.shiftLeft h 6) f 64))
        (n >>> 6))
      (allBlk (Nat.shiftLeft (n >>> 6) 6) f (n &&& 63)) = true := h
  obtain ⟨h1, h2⟩ := bAnd_true h'
  have e1 : n &&& 63 = n % 64 := by
    have := Nat.and_two_pow_sub_one_eq_mod n 6
    simpa using this
  have e2 : n >>> 6 = n / 64 := by rw [Nat.shiftRight_eq_div_pow]
  rw [e1] at h1
  rw [e2] at h1 h2
  by_cases hq : i < 64 * (n / 64)
  · have key : ∀ q, (Nat.rec (motive := fun _ => Bool) true
        (fun h ih => Bool.rec (motive := fun _ => Bool) false ih (allBlk (Nat.shiftLeft h 6) f 64)) q
          = true) → ∀ i < 64 * q, f i = true := by
      intro q
      induction q with
      | zero => intro _ i hi; omega
      | succ q ih =>
        intro hq' i hi
        obtain ⟨a, b⟩ := bAnd_true hq'
        by_cases hlt : i < 64 * q
        · exact ih b i hlt
        · have := allBlk_true a (i - 64 * q) (by omega)
          have e : Nat.shiftLeft q 6 + (i - 64 * q) = i := by
            show q <<< 6 + _ = _
            rw [Nat.shiftLeft_eq]; omega
          rw [e] at this
          exact this
    exact key _ h2 i hq
  · have := allBlk_true h1 (i - 64 * (n / 64)) (by omega)
    have e : Nat.shiftLeft (n / 64) 6 + (i - 64 * (n / 64)) = i := by
      show (n / 64) <<< 6 + _ = _
      rw [Nat.shiftLeft_eq]; omega
    rw [e] at this
    exact this

theorem bmask_testBit {b r : Nat} (hb : b < 600) (hr : r < 512) (h : b = 599 → r < 248) :
    (bmask b).testBit r = true := by
  unfold bmask
  by_cases hb' : b = 599
  · have : Nat.beq b 599 = true := by rw [hb']; rfl
    rw [this]
    show ((1 <<< 248) - 1).testBit r = true
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    simpa using h hb'
  · have : Nat.beq b 599 = false := by
      cases e : Nat.beq b 599
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) hb'
    rw [this]
    show ((1 <<< 512) - 1).testBit r = true
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    simpa using hr

theorem plane_spec {l : Nat} (h : chkLetter l = true) {k : Nat} (hk : k < 19) {x : Nat}
    (hx : x < 306936) :
    (D.PLN (l * 600 + x / 512)).testBit (512 * k + x % 512) =
      (planeL NW l (idPl k)).testBit x := by
  have h1 := allN_true h k hk
  unfold chkLetter at h1
  have h1' : strictB (planeL NW l (idPl k)) _ = true := h1
  rw [strictB_eq'] at h1'
  have hb6 : x / 512 < 600 := by omega
  have h2 := allN_true h1' (x / 512) hb6
  have h3 : ((planeL NW l (idPl k) >>> (x / 512 * 512)) ^^^
      (D.PLN (l * 600 + x / 512) >>> (k * 512))) &&& bmask (x / 512) = 0 :=
    Nat.eq_of_beq_eq_true h2
  have hlast : x / 512 = 599 → x % 512 < 248 := by intro h599; omega
  have hm := bmask_testBit hb6 (Nat.mod_lt x (by norm_num)) hlast
  have h4 := congrArg (fun z => z.testBit (x % 512)) h3
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hm, Bool.and_true,
    Nat.zero_testBit] at h4
  have e1 : x / 512 * 512 + x % 512 = x := by omega
  rw [e1] at h4
  have e2 : k * 512 + x % 512 = 512 * k + x % 512 := by rw [Nat.mul_comm]
  rw [e2] at h4
  revert h4
  cases (planeL NW l (idPl k)).testBit x <;>
    cases (D.PLN (l * 600 + x / 512)).testBit (512 * k + x % 512) <;> simp

/-- gather bits `c 0 … c (m-1)` into a number -/
def gather (c : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => gather c m ||| (if c m then 2 ^ m else 0)

theorem gather_spec (c : Nat → Bool) (m : Nat) :
    gather c m < 2 ^ m ∧ ∀ k, (gather c m).testBit k = (decide (k < m) && c k) := by
  induction m with
  | zero => exact ⟨by simp [gather], fun k => by simp [gather]⟩
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs : gather c (m + 1) = gather c m ||| (if c m then 2 ^ m else 0) := rfl
    refine ⟨?_, fun k => ?_⟩
    · rw [hs]
      apply Nat.or_lt_two_pow (by calc _ < 2 ^ m := ih1
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
      split_ifs
      · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      · exact Nat.two_pow_pos _
    · rw [hs, Nat.testBit_or, ih2 k]
      by_cases hc : c m
      · rw [if_pos hc, Nat.testBit_two_pow]
        by_cases hk : k < m
        · simp [hk, show ¬ m = k by omega]; omega
        · by_cases hk2 : k = m
          · subst hk2; simp [hc]
          · simp [hk, hk2, show ¬ k < m + 1 by omega, show ¬ m = k by omega]
      · rw [if_neg hc]
        by_cases hk : k < m
        · simp [hk, show k < m + 1 by omega]
        · by_cases hk2 : k = m
          · subst hk2; simp [hc]
          · simp [hk, show ¬ k < m + 1 by omega]

theorem bit_eq (lf s : Nat) : (lf >>> s) &&& 1 = if lf.testBit s then 1 else 0 := by
  rw [Nat.and_one_is_mod]
  have := Nat.testBit_zero (lf >>> s)
  rw [Nat.testBit_shiftRight, Nat.add_zero] at this
  by_cases h : lf.testBit s
  · rw [if_pos h]
    have h' : (lf >>> s) % 2 = 1 := of_decide_eq_true (by rw [← this]; exact h)
    exact h'
  · rw [if_neg h]
    have h' : ¬ (lf >>> s) % 2 = 1 := by
      intro h2
      have h3 : lf.testBit s = true := by rw [this]; exact decide_eq_true h2
      exact h h3
    omega

theorem loop_eq (lf x m : Nat) :
    (Nat.rec (motive := fun _ => Nat) (nat_lit 0)
      (fun k ih => Nat.lor ih (Nat.shiftLeft
        (Nat.land (Nat.shiftRight lf (Nat.add (Nat.mul k (nat_lit 512)) (Nat.land x (nat_lit 511))))
          (nat_lit 1)) k)) m : Nat) = gather (fun k => lf.testBit (k * 512 + x % 512)) m := by
  have e : x &&& 511 = x % 512 := by
    have := Nat.and_two_pow_sub_one_eq_mod x 9
    simpa using this
  induction m with
  | zero => rfl
  | succ m ih =>
    show (_ : Nat) ||| (((lf >>> (m * 512 + (x &&& 511))) &&& 1) <<< m) = _
    rw [ih, e, bit_eq]
    show _ = _ ||| _
    congr 1
    split_ifs <;> simp [Nat.shiftLeft_eq]

theorem Lc_eq {l : Nat} (hl : l < 26) (h : chkLetter l = true) {x : Nat} (hx : x < 306936) :
    Lc l x = LN NW l x := by
  unfold Lc
  rw [strictN_eq']
  refine (loop_eq _ _ 19).trans ?_
  obtain ⟨h1, h2⟩ := gather_spec (fun k => (D.PLN (l * 600 + x / 512)).testBit (k * 512 + x % 512)) 19
  have hb : Nat.add (Nat.mul l 600) (Nat.shiftRight x 9) = l * 600 + x / 512 := by
    show l * 600 + x >>> 9 = _
    rw [Nat.shiftRight_eq_div_pow]
  rw [hb]
  have hlt := CFSG.KD.Fi24Base.LN_lt hl hx
  apply eq_of_planes (by simpa using h1) (by omega)
  intro k hk
  have e : k * 512 + x % 512 = 512 * k + x % 512 := by rw [Nat.mul_comm]
  rw [h2 k, e, plane_spec h hk hx, testBit_planeL (CFSG.KD.Fi24Base.nv_LN hl), testBit_idPl hk]
  simp [hk, show LN NW l x < 524288 by omega]

end CFSG.LeanEval.Ore.Fi24S
