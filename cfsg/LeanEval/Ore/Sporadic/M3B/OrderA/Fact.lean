module

public import LeanEval.Ore.Sporadic.M3B.OrderA.Fam

/-!
# M-3B P9: factored transversals

A level's transversal is `T[k] = A[pa k] * B[pb k]`, where `A`, `B` are tree-built families and
`(pa k, pb k)` are read from a packed numeral (12 bits each).
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

variable (D p d : ℕ)

/-- the pair numbers are stored in chunks of 4096 pairs, 24 bits each -/
@[expose] def pa (PS : List ℕ) (k : ℕ) : ℕ := PS.getD (k / 4096) 0 / 2 ^ (24 * (k % 4096)) % 2 ^ 12
@[expose] def pb (PS : List ℕ) (k : ℕ) : ℕ := PS.getD (k / 4096) 0 / 2 ^ (24 * (k % 4096) + 12) % 2 ^ 12

/-- packed level, factored -/
@[expose] def factP (Am Bm : List ℕ) (pairs : List ℕ) (n : ℕ) : PLevel :=
  ⟨n, fun k => mmA D p d (Am.getD (pa pairs k) 0) d (Bm.getD (pb pairs k) 0)⟩

/-- packed level, direct -/
@[expose] def directP (Am : List ℕ) (n : ℕ) : PLevel := ⟨n, fun k => Am.getD k 0⟩

/-- bound check on one chunk, peeling the numeral -/
@[expose] def chkOne (nA nB : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, X => (decide (X % 2 ^ 12 ≤ nA) && decide (X / 2 ^ 12 % 2 ^ 12 ≤ nB)) &&
      chkOne nA nB c (X / 2 ^ 24)

theorem chkOne_spec (nA nB : ℕ) :
    ∀ c X, chkOne nA nB c X = true → ∀ k < c,
      X / 2 ^ (24 * k) % 2 ^ 12 ≤ nA ∧ X / 2 ^ (24 * k + 12) % 2 ^ 12 ≤ nB
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | c + 1, X, h, k, hk => by
    simp only [chkOne, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := chkOne_spec nA nB c (X / 2 ^ 24) h.2 k (by omega)
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.div_div_eq_div_mul, ← pow_add] at this
      have e1 : 24 + 24 * k = 24 * (k + 1) := by ring
      have e2 : 24 + (24 * k + 12) = 24 * (k + 1) + 12 := by ring
      rwa [e1, e2] at this

/-- bound check over all chunks (`n` pairs in total) -/
@[expose] def pairsChk (nA nB : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, X :: rest => chkOne nA nB (min 4096 n) X && pairsChk nA nB (n - 4096) rest

theorem pairsChk_spec (nA nB : ℕ) :
    ∀ (PS : List ℕ) (n : ℕ), pairsChk nA nB n PS = true → n ≤ 4096 * PS.length →
      ∀ k < n, pa PS k ≤ nA ∧ pb PS k ≤ nB
  | [], n, _, hn, k, hk => by simp at hn; omega
  | X :: rest, n, h, hn, k, hk => by
    simp only [pairsChk, Bool.and_eq_true] at h
    by_cases hk4 : k < 4096
    · have := chkOne_spec nA nB _ X h.1 k (by omega)
      simp only [pa, pb, Nat.div_eq_of_lt hk4, Nat.mod_eq_of_lt hk4, List.getD_cons_zero]
      exact this
    · have ih := pairsChk_spec nA nB rest (n - 4096) h.2 (by simp at hn; omega) (k - 4096) (by omega)
      have e1 : (k - 4096) / 4096 + 1 = k / 4096 := by omega
      have e2 : (k - 4096) % 4096 = k % 4096 := by omega
      simp only [pa, pb, e2] at ih
      simp only [pa, pb]
      have e3 : k / 4096 = (k - 4096) / 4096 + 1 := by omega
      rw [e3, List.getD_cons_succ]
      exact ih

variable {D p d}

section G

variable [NeZero p]

/-- group level, factored -/
@[expose] noncomputable def factG (g : ℕ → GL (Fin d) (ZMod p)) (XA XB : ℕ) (pairs : List ℕ) (n : ℕ) :
    GLevel (GL (Fin d) (ZMod p)) :=
  ⟨n, fun k => famG g XA (pa pairs k) * famG g XB (pb pairs k)⟩

@[expose] noncomputable def directG (g : ℕ → GL (Fin d) (ZMod p)) (XA n : ℕ) :
    GLevel (GL (Fin d) (ZMod p)) := ⟨n, fun k => famG g XA k⟩

theorem factG_rel (hp : p ≤ D) (hD : d * (p * p) < D) (g : ℕ → GL (Fin d) (ZMod p))
    (XA XB nA nB : ℕ) (Am Bm : List ℕ) (pairs : List ℕ) (n : ℕ)
    (hA : ∀ a ≤ nA, Am.getD a 0 =
      cM D ((famG g XA a : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)))
    (hB : ∀ a ≤ nB, Bm.getD a 0 =
      cM D ((famG g XB a : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)))
    (hpair : ∀ k < n, pa pairs k ≤ nA ∧ pb pairs k ≤ nB) :
    ∀ k < n, (factP D p d Am Bm pairs n).tm k =
      cM D (((factG g XA XB pairs n).Tg k : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)) := by
  intro k hk
  obtain ⟨h1, h2⟩ := hpair k hk
  simp only [factP, factG]
  rw [hA _ h1, hB _ h2, mmA_spec D hp hD, Units.val_mul]

theorem directG_rel (g : ℕ → GL (Fin d) (ZMod p)) (XA nA : ℕ) (Am : List ℕ) (n : ℕ)
    (hA : ∀ a ≤ nA, Am.getD a 0 =
      cM D ((famG g XA a : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)))
    (hn : n ≤ nA + 1) :
    ∀ k < n, (directP Am n).tm k =
      cM D (((directG g XA n).Tg k : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)) := by
  intro k hk
  exact hA k (by omega)

theorem fact_mem (g : ℕ → GL (Fin d) (ZMod p)) (m : ℕ) (K : Subgroup (GL (Fin d) (ZMod p)))
    (hg : ∀ l < m, g l ∈ K) (XA XB nA nB : ℕ) (pairs : List ℕ) (n : ℕ)
    (hA : ∀ a < nA, labOf (XA / 2 ^ (20 * a)) < m ∧ parOf (XA / 2 ^ (20 * a)) < a + 1)
    (hB : ∀ a < nB, labOf (XB / 2 ^ (20 * a)) < m ∧ parOf (XB / 2 ^ (20 * a)) < a + 1)
    (hpair : ∀ k < n, pa pairs k ≤ nA ∧ pb pairs k ≤ nB) :
    ∀ k < n, (factG g XA XB pairs n).Tg k ∈ K := by
  intro k hk
  obtain ⟨h1, h2⟩ := hpair k hk
  exact K.mul_mem (famG_mem g m K hg XA nA (fun a ha => (hA a ha).1) (fun a ha => (hA a ha).2) _ h1)
    (famG_mem g m K hg XB nB (fun a ha => (hB a ha).1) (fun a ha => (hB a ha).2) _ h2)

theorem fact_one (g : ℕ → GL (Fin d) (ZMod p)) (XA XB : ℕ) (pairs : List ℕ) (n : ℕ) (hn : 0 < n)
    (h0 : pa pairs 0 = 0 ∧ pb pairs 0 = 0) : (factG g XA XB pairs n).Tg 0 = 1 := by
  simp only [factG, h0.1, h0.2, famG, mul_one]

theorem direct_mem (g : ℕ → GL (Fin d) (ZMod p)) (m : ℕ) (K : Subgroup (GL (Fin d) (ZMod p)))
    (hg : ∀ l < m, g l ∈ K) (XA nA n : ℕ)
    (hA : ∀ a < nA, labOf (XA / 2 ^ (20 * a)) < m ∧ parOf (XA / 2 ^ (20 * a)) < a + 1)
    (hn : n ≤ nA + 1) : ∀ k < n, (directG g XA n).Tg k ∈ K := by
  intro k hk
  exact famG_mem g m K hg XA nA (fun a ha => (hA a ha).1) (fun a ha => (hA a ha).2) _ (by omega)

end G

end CFSG.LeanEval.Ore.M3B
