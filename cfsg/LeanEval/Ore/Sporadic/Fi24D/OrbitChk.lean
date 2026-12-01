module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
public import LeanEval.Ore.Sporadic.Fi24D.EvalGrp
public import LeanEval.Ore.Sporadic.Orbit.Tree
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Fi24-D: orbit spanning-tree checker in the 306936-point action

`planeList w` forces the 19 image bit-planes `walkP (planeL NW) w (idPl19 k)` of the word `w`;
`imgP` reads off the image of a point.  `chkTree gens root L` checks a spanning tree of the orbit
of `root` under the words `gens`: entries `(t, q, e)` with `q` reached, `t` new, `t = gens[e] q`.
`chkTree_sound` yields `TreeOk` for the corresponding group elements, hence `|L|+1 ≤ |C|` for any
subgroup `C` containing them.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl
  CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC CFSG.KC.Loop
  CertificateChecks.KernelFi24OrbL CFSG.KD.Fi24Net CFSG.KS.Fi24Net

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- the image planes `k, k+1, …, k+n-1` of the word `w` -/
@[expose] noncomputable def planesFrom (w : List ℕ) (k n : ℕ) : List ℕ :=
  (List.range' k n).map fun j => walkP (planeL NW) w (idPl19 j)

/-- the image of the point `q` read from image planes -/
@[expose] def imgP : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: r, q => (if p.testBit q then 1 else 0) + 2 * imgP r q

/-- Bit `k` of the image of `q` under `w` is read off from the `k`-th image bit-plane of `w`. -/
theorem plane_bit {w : List ℕ} (hw : ∀ l ∈ w, l < 26) {k : ℕ} (hk : k < 19) {q : ℕ}
    (hq : q < 306936) :
    (walkP (planeL NW) w (idPl19 k)).testBit q = (evW w q).testBit k := by
  have hq' : q < 524288 := by omega
  have hev := (apWord_ev w hw q hq).2
  rw [CFSG.KS.Fi24FixP.testBit_walkP (σ := LN NW) (A := planeL NW) w
    (fun l hl q hq => LN_lt19 (hw l hl) hq)
    (fun l hl v q _ => CFSG.KS.Fi24NetPt.testBit_planeL (nv_LN (hw l hl)) v q) _ q hq',
    CFSG.KS.Fi24FixP.testBit_idPl19 hk]
  have : w.foldr (LN NW) q = evW w q := rfl
  rw [this, decide_eq_true (by omega : evW w q < 524288), Bool.true_and]

/-- Reading `n` image planes from `k` recovers the corresponding `n` bits of the image of `q` under `w`. -/
theorem imgP_planesFrom {w : List ℕ} (hw : ∀ l ∈ w, l < 26) {q : ℕ} (hq : q < 306936) :
    ∀ n k, k + n ≤ 19 → imgP (planesFrom w k n) q = (evW w q / 2 ^ k) % 2 ^ n
  | 0, k, _ => by simp [planesFrom, imgP, Nat.mod_one]
  | n + 1, k, hkn => by
    have e : planesFrom w k (n + 1) =
        (walkP (planeL NW) w (idPl19 k)) :: planesFrom w (k + 1) n := by
      simp [planesFrom, List.range'_succ]
    rw [e, imgP, imgP_planesFrom hw hq n (k + 1) (by omega), plane_bit hw (by omega) hq,
      Nat.testBit_eq_decide_div_mod_eq]
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    have h3 : evW w q / 2 ^ (k + 1) = evW w q / 2 ^ k / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [h2, Nat.mod_mul, h3]
    have : (evW w q / 2 ^ k % 2 = 1) ∨ (evW w q / 2 ^ k % 2 = 0) := by omega
    rcases this with h | h <;> simp [h]

/-- Reading all 19 image planes recovers the image `evW w q`. -/
theorem imgP_eval {w : List ℕ} (hw : ∀ l ∈ w, l < 26) {q : ℕ} (hq : q < 306936) :
    imgP (planesFrom w 0 19) q = evW w q := by
  rw [imgP_planesFrom hw hq 19 0 (by omega)]
  have := (apWord_ev w hw q hq).2
  simp only [pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt (by omega)

/-- the spanning-tree checker (`vis` is the bitset of reached points) -/
@[expose] def chkAux (ps : List (List ℕ)) : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (t, q, e) :: r, vis =>
    decide (e < ps.length) && vis.testBit q && !vis.testBit t && decide (t < 306936) &&
      (imgP (ps.getD e []) q == t) && chkAux ps r (vis ||| (1 <<< t))

/-- force each element of a list of naturals to a literal before continuing -/
@[expose] noncomputable def forceL : List ℕ → (List ℕ → ℕ) → ℕ
  | [], k => k []
  | x :: r, k => strictN x (fun x' => forceL r (fun r' => k (x' :: r')))

/-- force every plane of every generator -/
@[expose] noncomputable def forceLL : List (List ℕ) → (List (List ℕ) → ℕ) → ℕ
  | [], k => k []
  | l :: r, k => forceL l (fun l' => forceLL r (fun r' => k (l' :: r')))

/-- Spanning-tree checker for the orbit of `root` under the words `gens`; returns `1` exactly when the list `L` of tree entries is a valid tree. -/
@[expose] noncomputable def chkN (gens : List (List ℕ)) (root : ℕ) (L : List (ℕ × ℕ × ℕ)) : ℕ :=
  forceLL (gens.map fun w => planesFrom w 0 19)
    (fun ps => if root < 306936 ∧ chkAux ps L (1 <<< root) = true then 1 else 0)

/-- `forceL` is the identity on continuations. -/
theorem forceL_eq (xs : List ℕ) (k : List ℕ → ℕ) : forceL xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x r ih => simp only [forceL, CFSG.KS.Fi24FixP.strictN_eq, ih]

/-- `forceLL` is the identity on continuations. -/
theorem forceLL_eq (xs : List (List ℕ)) (k : List (List ℕ) → ℕ) : forceLL xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x r ih => simp only [forceLL, forceL_eq, ih]

/-- entries as points of `Fin 306936` -/
@[expose] def toF (x : ℕ × ℕ × ℕ) : Fin 306936 × Fin 306936 × ℕ :=
  (Fin.ofNat 306936 x.1, Fin.ofNat 306936 x.2.1, x.2.2)

/-- Bit `x` of `1 <<< t` is set iff `x = t`. -/
theorem testBit_one_shiftLeft (t x : ℕ) : (1 <<< t).testBit x = decide (x = t) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : x = t
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Soundness of the tree checker: if `chkAux` succeeds from a visited set `V` (given as a bitset `vis`), then the entries `L` form a valid spanning-tree extension (`TreeOk`) for the group elements of the words `gens`. -/
theorem chkAux_sound (gens : List (List ℕ)) (hg : ∀ w ∈ gens, ∀ l ∈ w, l < 26) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (vis : ℕ) (V : Finset (Fin 306936)),
      (∀ x, vis.testBit x = decide (∃ y ∈ V, y.val = x)) →
      chkAux (gens.map fun w => planesFrom w 0 19) L vis = true →
      TreeOk (gens.map wordElt) V (L.map toF)
  | [], _, _, _, _ => trivial
  | (t, q, e) :: r, vis, V, hvis, hchk => by
    simp only [chkAux, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq,
      List.length_map] at hchk
    obtain ⟨⟨⟨⟨⟨he, hq⟩, ht⟩, htl⟩, himg⟩, hrest⟩ := hchk
    have hq' : q < 306936 := by
      have := (hvis q).symm.trans hq
      simp only [decide_eq_true_eq] at this
      obtain ⟨y, -, hy⟩ := this
      omega
    have hqV : (Fin.ofNat 306936 q) ∈ V := by
      have := (hvis q).symm.trans hq
      simp only [decide_eq_true_eq] at this
      obtain ⟨y, hy, hyq⟩ := this
      have : y = Fin.ofNat 306936 q := Fin.ext (by rw [hyq]; simp [Fin.val_ofNat, Nat.mod_eq_of_lt hq'])
      rwa [← this]
    have htV : (Fin.ofNat 306936 t) ∉ V := by
      intro hmem
      have h1 := hvis t
      rw [ht] at h1
      have : decide (∃ y ∈ V, y.val = t) = true := by
        simp only [decide_eq_true_eq]
        exact ⟨_, hmem, by simp [Fin.val_ofNat, Nat.mod_eq_of_lt htl]⟩
      rw [← h1] at this
      exact Bool.false_ne_true this
    have hgl : e < gens.length := by simpa using he
    have hw : ∀ l ∈ gens[e], l < 26 := hg _ (List.getElem_mem hgl)
    have hev : imgP (planesFrom gens[e] 0 19) q = evW gens[e] q := imgP_eval hw hq'
    have hget : ((gens.map fun w => planesFrom w 0 19).getD e []) = planesFrom gens[e] 0 19 := by
      simp [List.getD_eq_getElem?_getD, hgl]
    rw [hget, hev] at himg
    have hfq : (Fin.ofNat 306936 q : Fin 306936) = ⟨q, hq'⟩ :=
      Fin.ext (by simp [Fin.val_ofNat, Nat.mod_eq_of_lt hq'])
    refine ⟨hqV, htV, ⟨by simpa using hgl, ?_⟩, ?_⟩
    · apply Fin.ext
      have h1 := idx_wordElt_ev gens[e] hw q hq'
      rw [idx_of_lt (wordElt gens[e]) hq'] at h1
      simp only [List.getElem_map, toF, hfq, Fin.val_ofNat, Nat.mod_eq_of_lt htl]
      exact himg.symm.trans h1.symm
    · refine chkAux_sound gens hg r (vis ||| (1 <<< t)) (insert (Fin.ofNat 306936 t) V) ?_ hrest
      intro x
      rw [Nat.testBit_or, testBit_one_shiftLeft, hvis x]
      have key : (∃ y ∈ insert (Fin.ofNat 306936 t) V, y.val = x) ↔
          ((∃ y ∈ V, y.val = x) ∨ x = t) := by
        constructor
        · rintro ⟨y, hy, hyx⟩
          rcases Finset.mem_insert.1 hy with rfl | hy
          · right; rw [← hyx]; simp [Fin.val_ofNat, Nat.mod_eq_of_lt htl]
          · left; exact ⟨y, hy, hyx⟩
        · rintro (⟨y, hy, hyx⟩ | rfl)
          · exact ⟨y, Finset.mem_insert_of_mem hy, hyx⟩
          · exact ⟨_, Finset.mem_insert_self _ _, by simp [Fin.val_ofNat, Nat.mod_eq_of_lt htl]⟩
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact key.symm

/-- If `chkN gens root L` returns `1` and the words `gens` lie in a subgroup `C`, then `C` has order at least `|L| + 1`. -/
theorem chkN_sound (gens : List (List ℕ)) (hg : ∀ w ∈ gens, ∀ l ∈ w, l < 26) (root : ℕ)
    (L : List (ℕ × ℕ × ℕ)) (h0 : Nat.beq (chkN gens root L) 1 = true) (C : Subgroup J)
    (hC : ∀ w ∈ gens, wordElt w ∈ C) : L.length + 1 ≤ Nat.card C := by
  have h := Nat.eq_of_beq_eq_true h0
  unfold chkN at h
  rw [forceLL_eq] at h
  have h' : root < 306936 ∧ chkAux (gens.map fun w => planesFrom w 0 19) L (1 <<< root) = true := by
    by_contra hn
    rw [if_neg hn] at h
    exact absurd h (by decide)
  obtain ⟨hr, hc⟩ := h'
  have := tree_le_card (X := Fin 306936) C (gens.map wordElt) (by
    intro g hg'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hg'
    exact hC w hw) (Fin.ofNat 306936 root) (L.map toF)
    (chkAux_sound gens hg L (1 <<< root) {Fin.ofNat 306936 root} (by
      intro x
      rw [testBit_one_shiftLeft]
      simp [Fin.val_ofNat, Nat.mod_eq_of_lt hr, eq_comm]) hc)
  simpa using this

/-- unpack `n` entries `(t, q, e)` from 64-bit fields of a packed natural number -/
@[expose] def unpackL : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, N =>
    (N % 2 ^ 64 % 2 ^ 19, N % 2 ^ 64 / 2 ^ 19 % 2 ^ 19, N % 2 ^ 64 / 2 ^ 38) ::
      unpackL n (N / 2 ^ 64)

/-- `unpackL n N` unpacks a list of exactly `n` triples. -/
theorem length_unpackL : ∀ n N, (unpackL n N).length = n
  | 0, _ => rfl
  | n + 1, N => by simp [unpackL, length_unpackL n]

end CFSG.LeanEval.Ore.Fi24D
