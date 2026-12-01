module

public import LeanEval.Ore.Lie.POmegaOdd.Weak
public import LeanEval.Ore.Lie.POmegaOdd.Compound
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Triangular matrices with admissible diagonal are weakly regular
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem weak_of_lower (s : Matrix (Fin n) (Fin n) K) (hs : ∀ i j : Fin n, i < j → s i j = 0)
    (hd1 : ∀ i, s i i ≠ 1) (hdd : ∀ i j, i ≠ j → s i i * s j j ≠ 1) : WeakReg s := by
  classical
  constructor
  · have : (s - 1 : Matrix (Fin n) (Fin n) K).BlockTriangular OrderDual.toDual := by
      intro i j hij
      have : i < j := hij
      simp [Matrix.one_apply, hs i j this, this.ne]
    rw [Matrix.det_of_lowerTriangular _ this]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa [sub_ne_zero] using hd1 i
  · intro hz
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
    have hne : (Finset.univ.filter (fun p : Pair n => y p ≠ 0)).Nonempty := by
      by_contra h
      apply hy0
      funext p
      by_contra hp
      exact h ⟨p, by simpa using hp⟩
    obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image _ (fun p : Pair n => (p.1.1 : ℕ) * n + (p.1.2 : ℕ)) hne
    obtain ⟨⟨a, b⟩, hab⟩ := p0
    have hyp0 : y ⟨(a, b), hab⟩ ≠ 0 := (Finset.mem_filter.1 hp0).2
    have hrow := congrFun hy ⟨(a, b), hab⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    have key : ∀ q : Pair n, q ≠ ⟨(a, b), hab⟩ →
        (compound2 s - 1 : Matrix (Pair n) (Pair n) K) ⟨(a, b), hab⟩ q * y q = 0 := by
      intro q hq
      obtain ⟨⟨i, j⟩, hij⟩ := q
      by_cases hyq : y ⟨(i, j), hij⟩ = 0
      · rw [hyq, mul_zero]
      have hmq := hmin ⟨(i, j), hij⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyq⟩)
      simp only at hmq
      have hij' : i < j := hij
      have hab' : a < b := hab
      have hne' : (a, b) ≠ (i, j) := fun h => hq (by cases h; rfl)
      have hent : (compound2 s - 1 : Matrix (Pair n) (Pair n) K) ⟨(a, b), hab⟩ ⟨(i, j), hij⟩ =
          s a i * s b j - s a j * s b i := by
        simp only [Matrix.sub_apply, compound2, Matrix.one_apply]
        rw [if_neg (fun h => hne' (by simpa using congrArg Subtype.val h)), sub_zero]
      by_cases hnz : s a i * s b j - s a j * s b i = 0
      · rw [hent, hnz, zero_mul]
      · exfalso
        have hcomp : i ≤ a ∧ j ≤ b := by
          by_contra hcon
          apply hnz
          rcases not_and_or.1 hcon with h | h
          · push Not at h
            rw [hs a i h, hs a j (lt_trans h hij')]; ring
          · push Not at h
            by_cases hja : a < j
            · rw [hs a j hja, hs b j h]; ring
            · push Not at hja
              exact absurd (lt_of_le_of_lt hja hab') (not_lt.2 h.le)
        obtain ⟨hia, hjb⟩ := hcomp
        have hlt : (i : ℕ) * n + j < (a : ℕ) * n + b := by
          have hia' : (i : ℕ) ≤ a := hia
          have hjb' : (j : ℕ) ≤ b := hjb
          have hjn := j.isLt
          rcases Nat.lt_or_ge (i : ℕ) a with h | h
          · have : (i : ℕ) * n + n ≤ a * n := by nlinarith
            omega
          · have hia2 : (i : ℕ) = a := le_antisymm hia' h
            have : (j : ℕ) < b := by
              rcases Nat.lt_or_ge (j : ℕ) b with h' | h'
              · exact h'
              · exfalso; apply hne'; ext <;> simp <;> omega
            rw [hia2]; omega
        omega
    rw [Finset.sum_eq_single ⟨(a, b), hab⟩ (fun q _ hq => key q hq) (fun h => absurd (Finset.mem_univ _) h)] at hrow
    have hdiag : (compound2 s - 1 : Matrix (Pair n) (Pair n) K) ⟨(a, b), hab⟩ ⟨(a, b), hab⟩ = s a a * s b b - 1 := by
      simp only [Matrix.sub_apply, compound2, Matrix.one_apply, if_true]
      rw [hs a b hab]; ring
    rw [hdiag] at hrow
    rcases mul_eq_zero.1 hrow with h | h
    · exact hdd a b (ne_of_lt hab) (sub_eq_zero.1 h)
    · exact hyp0 h

theorem weak_transpose' {s : Matrix (Fin n) (Fin n) K} (h : WeakReg s) : WeakReg sᵀ :=
  ⟨by rw [← Matrix.transpose_one, ← Matrix.transpose_sub, Matrix.det_transpose]; exact h.1, weak_transpose h.2⟩

theorem weak_of_upper (s : Matrix (Fin n) (Fin n) K) (hs : ∀ i j : Fin n, j < i → s i j = 0)
    (hd1 : ∀ i, s i i ≠ 1) (hdd : ∀ i j, i ≠ j → s i i * s j j ≠ 1) : WeakReg s := by
  have := weak_of_lower sᵀ (fun i j h => by simpa using hs j i h) (fun i => by simpa using hd1 i)
    (fun i j hij => by simpa using hdd i j hij)
  simpa using weak_transpose' this

end CFSG.LeanEval.Ore