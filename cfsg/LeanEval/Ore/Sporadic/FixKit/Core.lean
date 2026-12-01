module

public import LeanEval.Ore.Sporadic.FixKit.Defs
public import CFSG.Certificates.Kernel.YModel.SchSem
public import CFSG.Certificates.Kernel.KDense.SortSound

public section

/-! # FixKit core: columns of a packed table as Beneš-network plane stacks

Lemmas about `colPlK` (`FixKit.Defs`): its bits are those of the packed table `RAW` (`testBit_colPlK`),
and, if a Beneš network `N` evaluates to `colPlK … c` (the check `netChkK`) and the table entries lie
below `n`, then `N` is `Good` for `n` points and realises the permutation read off the table
(`good_of_colK`, `good_of_colK'`).  These are the bridge between raw certificate data and permutations.
-/

namespace FixKit

open CFSG.KC CFSG.KC.MonsterConv.Perm CFSG.KC.Benes CFSG.KC.YModel.Sem CFSG.KC.YModel.Sch
  CFSG.KC.KDense.SortAux

theorem rawPlane_col (RAW rec n h c b : Nat) :
    rawPlane RAW rec n h c b = rawPlane RAW rec n h 0 (32 * c + b) := by
  rw [rawPlane_eq, rawPlane_eq]
  have e : Nat.add (Nat.mul 32 0) (32 * c + b) = Nat.add (Nat.mul 32 c) b := by simp
  rw [e]

/-- bit `q` of plane `b` (before stacking). -/
theorem testBit_colPlane {k n rec : Nat} (hrec : 0 < rec) (hn : n ≤ 2 ^ k) {b : Nat} (hb : b < k)
    (raw c q : Nat) :
    (Nat.lor (rawPlane raw rec (2 ^ k) k c b)
        (Nat.land (idPlane (2 ^ k) b)
          (Nat.xor (ones (2 ^ k)) (ones n)))).testBit q =
      (decide (q < 2 ^ k) && raw.testBit (rec * q + (32 * c + b)) ||
        (decide (n ≤ q ∧ q < 2 ^ k) && q.testBit b)) := by
  have hid := idPlane_testBit hb q
  rw [nlor, Nat.testBit_or, nland, Nat.testBit_and, nxor, Nat.testBit_xor, testBit_ones',
    testBit_ones', rawPlane_col, testBit_rawPlane hrec rfl q, hid]
  by_cases h1 : q < n
  · have h2 : q < 2 ^ k := by omega
    have h3 : ¬ n ≤ q := by omega
    simp [h1, h2, h3]
  · by_cases h2 : q < 2 ^ k
    · have h3 : n ≤ q := by omega
      simp [h1, h2, h3]
    · simp [h1, h2]

theorem testBit_colPlK {k n rec : Nat} (hrec : 0 < rec) (hn : n ≤ 2 ^ k) {raw c u r : Nat}
    (hu : u < k) (hr : r < 2 ^ k) :
    (colPlK k n rec raw c).testBit (2 ^ k * u + r) =
      (raw.testBit (rec * r + (32 * c + u)) || (decide (n ≤ r) && r.testBit u)) := by
  have hP : ∀ b < k, (Nat.lor (rawPlane raw rec (2 ^ k) k c b)
        (Nat.land (idPlane (2 ^ k) b)
          (Nat.xor (ones (2 ^ k)) (ones n)))) < 2 ^ 2 ^ k := by
    intro b hb
    refine Nat.lt_pow_two_of_testBit _ fun q hq => ?_
    rw [testBit_colPlane hrec hn hb]
    have : ¬ q < 2 ^ k := by omega
    have h2 : ¬ (n ≤ q ∧ q < 2 ^ k) := fun h => this h.2
    simp [this, h2]
  have := (testBit_planes (S := 2 ^ k) (fun b => Nat.lor
    (rawPlane raw rec (2 ^ k) k c b)
        (Nat.land (idPlane (2 ^ k) b)
          (Nat.xor (ones (2 ^ k)) (ones n)))) k hP).1 u hu r hr
  unfold colPlK
  rw [shl1]
  refine this.trans ?_
  rw [testBit_colPlane hrec hn hu]
  by_cases h : n ≤ r <;> simp [h, hr]

theorem good_of_colK {k n rec raw c N : Nat} {T : Nat → Nat} (hrec : 0 < rec) (hn : n ≤ 2 ^ k)
    (hv : StagesValid k N)
    (hE : netApply k (2 ^ k) (repU (2 ^ k) k) N (idP k) = colPlK k n rec raw c)
    (hT : ∀ r < n, T r < n ∧ ∀ b < k, raw.testBit (rec * r + (32 * c + b)) = (T r).testBit b)
    (hz : ∀ r, n ≤ r → r < 2 ^ k → ∀ b < k, raw.testBit (rec * r + (32 * c + b)) = false) :
    Good k n N ∧ ∀ r < n, benesPerm k N r = T r := by
  have key : ∀ r < 2 ^ k, ∀ b < k, (benesPerm k N r).testBit b =
      (raw.testBit (rec * r + (32 * c + b)) || (decide (n ≤ r) && r.testBit b)) := by
    intro r hr b hb
    have h1 := (testBit_netApply (k := k) (W := 2 ^ k) (P := k) rfl hv (idP k)).1 b hb r hr
    rw [hE] at h1
    have hlt := benesPerm_lt hv (p := r) hr
    rw [testBit_colPlK hrec hn hb hr] at h1
    have h2 := testBit_idP (k := k) (u := b) (r := benesPerm k N r) hb hlt
    rw [h2] at h1
    exact h1.symm
  have hlow : ∀ r < n, benesPerm k N r = T r := by
    intro r hr
    apply eq_of_bits (k := k) (benesPerm_lt hv (p := r) (by omega))
      (by have := (hT r hr).1; omega)
    intro b hb
    rw [key r (by omega) b hb, (hT r hr).2 b hb]
    have : ¬ n ≤ r := by omega
    simp [this]
  refine ⟨⟨hn, hv, fun i h1 h2 => ?_⟩, hlow⟩
  apply eq_of_bits (k := k) (benesPerm_lt hv h2) h2
  intro b hb
  rw [key i h2 b hb, hz i h1 h2 b hb]
  simp [h1]


/-- Variant without a priori knowledge of the table: only that the RAW records are zero from `n` on. -/
theorem good_of_colK' {k n rec raw c N : Nat} (hrec : 0 < rec) (hn : n ≤ 2 ^ k)
    (hv : StagesValid k N)
    (hE : netApply k (2 ^ k) (repU (2 ^ k) k) N (idP k) = colPlK k n rec raw c)
    (hz : ∀ r, n ≤ r → r < 2 ^ k → ∀ b < k, raw.testBit (rec * r + (32 * c + b)) = false) :
    Good k n N ∧ ∀ r < n, benesPerm k N r = (raw >>> (rec * r + 32 * c)) % 2 ^ k := by
  have key : ∀ r < 2 ^ k, ∀ b < k, (benesPerm k N r).testBit b =
      (raw.testBit (rec * r + (32 * c + b)) || (decide (n ≤ r) && r.testBit b)) := by
    intro r hr b hb
    have h1 := (testBit_netApply (k := k) (W := 2 ^ k) (P := k) rfl hv (idP k)).1 b hb r hr
    rw [hE] at h1
    have hlt := benesPerm_lt hv (p := r) hr
    rw [testBit_colPlK hrec hn hb hr] at h1
    have h2 := testBit_idP (k := k) (u := b) (r := benesPerm k N r) hb hlt
    rw [h2] at h1
    exact h1.symm
  have hlow : ∀ r < n, benesPerm k N r = (raw >>> (rec * r + 32 * c)) % 2 ^ k := by
    intro r hr
    apply eq_of_bits (k := k) (benesPerm_lt hv (p := r) (by omega)) (Nat.mod_lt _ (Nat.two_pow_pos k))
    intro b hb
    rw [key r (by omega) b hb, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      show rec * r + 32 * c + b = rec * r + (32 * c + b) by omega]
    have : ¬ n ≤ r := by omega
    simp [this, hb]
  refine ⟨⟨hn, hv, fun i h1 h2 => ?_⟩, hlow⟩
  apply eq_of_bits (k := k) (benesPerm_lt hv h2) h2
  intro b hb
  rw [key i h2 b hb, hz i h1 h2 b hb]
  simp [h1]

end FixKit
