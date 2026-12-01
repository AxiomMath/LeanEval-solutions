module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Blocks
public import LeanEval.Ore.Lie.ExcResidue.MatCover.F4Poly
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Decidable normal form `Nstd4` of a block-diagonal matrix of companion matrices over `GF4`

A *key* `k = m * 16 + e` stands for the block `compMat ((toPoly4 lo hi)^e)` where
`(lo, hi) = (m % 512, m / 512)`.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue CFSG.LeanEval.Ore.ExcResidue.MatCover4

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Degree of a pair polynomial. -/
@[expose] def dg4 (p : ℕ × ℕ) : ℕ := (p.1 ||| p.2).log2

/-- Power of a pair polynomial. -/
@[expose] def ppow4 (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | e + 1 => pmul4 (ppow4 p e) p

lemma toPoly4_ppow4 (p : ℕ × ℕ) (h1 : p.1 < 2 ^ 32) (h2 : p.2 < 2 ^ 32) (e : ℕ) :
    toPoly4 (ppow4 p e).1 (ppow4 p e).2 = toPoly4 p.1 p.2 ^ e := by
  induction e with
  | zero => simp [ppow4, toPoly4_one]
  | succ e ih => rw [ppow4, toPoly4_pmul4 _ _ h1 h2, ih, pow_succ]

lemma toPoly4_ne_zero {lo hi : ℕ} (h : lo ||| hi ≠ 0) : toPoly4 lo hi ≠ 0 := by
  intro h0
  have htop := Nat.testBit_log2 h
  have hc := coeff_toPoly4 lo hi (lo ||| hi).log2
  rw [h0, Polynomial.coeff_zero] at hc
  rw [Nat.testBit_or] at htop
  unfold cf at hc
  cases h1 : lo.testBit (lo ||| hi).log2 <;> cases h2 : hi.testBit (lo ||| hi).log2 <;>
    simp_all

lemma natDegree_toPoly4 {lo hi : ℕ} (h : lo ||| hi ≠ 0) :
    (toPoly4 lo hi).natDegree = (lo ||| hi).log2 := by
  have htop := Nat.testBit_log2 h
  have hbelow : ∀ j, (lo ||| hi).log2 < j → lo.testBit j = false ∧ hi.testBit j = false := by
    intro j hj
    have hlt : lo ||| hi < 2 ^ j := by
      calc lo ||| hi < 2 ^ ((lo ||| hi).log2 + 1) := Nat.lt_log2_self
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    have := Nat.testBit_eq_false_of_lt hlt
    rw [Nat.testBit_or] at this
    simpa using this
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_toPoly4]
    obtain ⟨h1, h2⟩ := hbelow j hj
    simp [cf, h1, h2]
  · rw [coeff_toPoly4]
    rw [Nat.testBit_or] at htop
    unfold cf
    cases h1 : lo.testBit (lo ||| hi).log2 <;> cases h2 : hi.testBit (lo ||| hi).log2 <;>
      simp_all

/-- Companion matrix of the pair polynomial `p`. -/
@[expose] def cmBits4 (p : ℕ × ℕ) : Matrix (Fin (dg4 p)) (Fin (dg4 p)) GF4 :=
  Matrix.of fun i j =>
    (if (i : ℕ) = j + 1 then 1 else 0) + (if (j : ℕ) + 1 = dg4 p then cf p.1 p.2 i else 0)

@[expose] def toG4 : ℕ → GF4
  | 0 => .z | 1 => .o | 2 => .w | _ => .v

/-- Matrix from a list of rows, each row a base-4 numeral. -/
@[expose] def bitMat4 (n : ℕ) (rows : List ℕ) : Matrix (Fin n) (Fin n) GF4 :=
  Matrix.of fun i j => toG4 ((rows.getD i 0 / 4 ^ (j : ℕ)) % 4)

/-- The polynomial pair of a key. -/
@[expose] def kPoly4 (k : ℕ) : ℕ × ℕ := ppow4 ((k / 16) % 512, (k / 16) / 512) (k % 16)
/-- The weight (degree) of a key. -/
@[expose] def wt4 (k : ℕ) : ℕ := dg4 (kPoly4 k)

/-- The base polynomial pair of a key `m * 16 + e`. -/
@[expose] def pcode (k : ℕ) : ℕ × ℕ := ((k / 16) % 512, (k / 16) / 512)
/-- Cheap weight of a key: `deg p * e`. -/
@[expose] def wtc (k : ℕ) : ℕ := dg4 (pcode k) * (k % 16)
/-- Cheap constant coefficient of a key. -/
@[expose] def detc (k : ℕ) : GF4 := (cf (pcode k).1 (pcode k).2 0) ^ (k % 16)

@[expose] def Nstd4 {r : ℕ} (key : Fin r → ℕ) (n : ℕ) (h : ∑ j, wt4 (key j) = n) :
    Matrix (Fin n) (Fin n) GF4 :=
  (Matrix.blockDiagonal' fun j => cmBits4 (kPoly4 (key j))).submatrix
    ((finSigmaFinEquiv.trans (finCongr h)).symm) ((finSigmaFinEquiv.trans (finCongr h)).symm)

@[expose] def cmE4 (d : ℕ) (c : ℕ → GF4) (i j : ℕ) : GF4 :=
  (if i = j + 1 then 1 else 0) + (if j + 1 = d then c i else 0)

lemma compMat_eq_cmE4 (f : GF4[X]) (a b : Fin f.natDegree) :
    compMat f a b = cmE4 f.natDegree f.coeff a b := by
  have : ∀ x : GF4, -x = x := by decide
  simp only [compMat, cmE4, Matrix.of_apply, this]

lemma cmBits4_eq_cmE4 (p : ℕ × ℕ) (a b : Fin (dg4 p)) :
    cmBits4 p a b = cmE4 (dg4 p) (fun i => cf p.1 p.2 i) a b := rfl

lemma block_eq_Nstd4 {n r : ℕ} (F : Fin r → GF4[X]) (key : Fin r → ℕ)
    (hF : ∀ j, F j = toPoly4 (kPoly4 (key j)).1 (kPoly4 (key j)).2)
    (hne : ∀ j, (kPoly4 (key j)).1 ||| (kPoly4 (key j)).2 ≠ 0)
    (σ : Fin n ≃ Σ j, Fin (F j).natDegree) :
    ∃ h : ∑ j, wt4 (key j) = n, ∃ ρ : Equiv.Perm (Fin n),
      (Matrix.blockDiagonal' fun j => compMat (F j)).submatrix σ σ =
        (Nstd4 key n h).submatrix ρ ρ := by
  have hd : ∀ j, (F j).natDegree = wt4 (key j) := fun j => by
    rw [hF j, natDegree_toPoly4 (hne j)]; rfl
  have hco : ∀ j i, (F j).coeff i = cf (kPoly4 (key j)).1 (kPoly4 (key j)).2 i := fun j i => by
    rw [hF j, coeff_toPoly4]
  have h : ∑ j, wt4 (key j) = n := by
    have := Fintype.card_congr σ
    simp only [Fintype.card_fin, Fintype.card_sigma] at this
    rw [this]; exact Finset.sum_congr rfl fun j _ => (hd j).symm ▸ rfl
  let θ : (Σ j, Fin (F j).natDegree) ≃ Σ j, Fin (wt4 (key j)) :=
    Equiv.sigmaCongrRight fun j => finCongr (hd j)
  let e : (Σ j, Fin (wt4 (key j))) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h)
  refine ⟨h, σ.trans (θ.trans e), ?_⟩
  have hb := blocks_congr (K := GF4) (fun j => compMat (F j)) (fun j => cmBits4 (kPoly4 (key j))) hd
    (fun j a b => by
      rw [compMat_eq_cmE4, cmBits4_eq_cmE4]
      simp only [Fin.val_cast, hd j]
      congr 1
      · funext i; exact hco j i)
  rw [hb]
  ext x y
  have hk : ∀ x, e.symm ((σ.trans (θ.trans e)) x) = θ (σ x) := fun x => e.symm_apply_apply _
  simp only [Nstd4, Matrix.submatrix_apply]
  show _ = Matrix.blockDiagonal' (fun j => cmBits4 (kPoly4 (key j))) (e.symm ((σ.trans (θ.trans e)) x))
    (e.symm ((σ.trans (θ.trans e)) y))
  rw [hk, hk]
  rfl


lemma toPoly4_kPoly4 (k : ℕ) (hk : (k / 16) / 512 < 512) :
    toPoly4 (kPoly4 k).1 (kPoly4 k).2 = toPoly4 (pcode k).1 (pcode k).2 ^ (k % 16) :=
  toPoly4_ppow4 (pcode k) (by simp only [pcode]; omega) (by simp only [pcode]; omega) _

lemma detc_eq (k : ℕ) (hk : (k / 16) / 512 < 512) :
    cf (kPoly4 k).1 (kPoly4 k).2 0 = detc k := by
  have h := congrArg (fun p : GF4[X] => p.coeff 0) (toPoly4_kPoly4 k hk)
  simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow] at h
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
    coeff_toPoly4, coeff_toPoly4] at h
  exact h

lemma wt4_eq_wtc (k : ℕ) (hk : (k / 16) / 512 < 512) (hne : (pcode k).1 ||| (pcode k).2 ≠ 0) :
    wt4 k = wtc k := by
  by_cases he : k % 16 = 0
  · simp [wt4, wtc, dg4, kPoly4, ppow4, he]
  · have hq := toPoly4_ne_zero hne
    have hpow := toPoly4_kPoly4 k hk
    have hne' : (kPoly4 k).1 ||| (kPoly4 k).2 ≠ 0 := by
      intro h0
      have h1 := Nat.or_eq_zero_iff.mp h0
      rw [h1.1, h1.2, toPoly4_zero] at hpow
      exact pow_ne_zero _ hq hpow.symm
    have := natDegree_toPoly4 hne'
    rw [hpow, Polynomial.natDegree_pow, natDegree_toPoly4 hne] at this
    simp only [wt4, wtc, dg4]
    rw [← this]
    ring

end CFSG.LeanEval.Ore.ExcResidue
