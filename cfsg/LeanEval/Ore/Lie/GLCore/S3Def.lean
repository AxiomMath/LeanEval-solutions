module

public import LeanEval.Ore.Lie.GLCore.S3Wit
public import LeanEval.Ore.Lie.GLCore.S3Bit
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
Decidable certificates over `ZMod 3` in dimension 5 for `split_three`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

/-- decode a base-3 code into a vector of `ZMod 3` -/
@[expose] def dec5 (c : ℕ) : Fin 5 → ZMod 3 := fun i => (((c / 3 ^ (i : ℕ)) % 3 : ℕ) : ZMod 3)

/-- dot product of two codes, as a natural number mod 3 -/
@[expose] def dot5 (x y : ℕ) : ℕ :=
  ((x % 3) * (y % 3) + (x / 3 % 3) * (y / 3 % 3) + (x / 9 % 3) * (y / 9 % 3) +
    (x / 27 % 3) * (y / 27 % 3) + (x / 81 % 3) * (y / 81 % 3)) % 3

theorem dot5_eq (a b : ℕ) : ((dot5 a b : ℕ) : ZMod 3) = dec5 a ⬝ᵥ dec5 b := by
  simp [dot5, dec5, dotProduct, Fin.sum_univ_five, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]

theorem dot5_lt (x y : ℕ) : dot5 x y < 3 := Nat.mod_lt _ (by norm_num)

theorem dec5_cover : ∀ c : Fin 5 → ZMod 3, ∃ a < 243, dec5 a = c := by decide +kernel

theorem dec5_zero : dec5 0 = 0 := by decide +kernel

/-- a table entry `(x1, x2, l1, l2, i, j, i', j')` -/
abbrev S3Ent := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

@[expose] def XmOf (t : S3Ent) : Matrix (Fin 5) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j => if j = 0 then dec5 t.1 i else dec5 t.2.1 i

@[expose] def LmOf (t : S3Ent) : Matrix (Fin 2) (Fin 5) (ZMod 3) :=
  Matrix.of fun i j => if i = 0 then dec5 t.2.2.1 j else dec5 t.2.2.2.1 j

@[expose] def fin5 (n : ℕ) : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩

@[expose] def ValidT5 (A : Matrix (Fin 5) (Fin 5) (ZMod 3)) (t : S3Ent) : Prop :=
  t.1 < 243 ∧ t.2.1 < 243 ∧ t.2.2.1 < 243 ∧ t.2.2.2.1 < 243 ∧
  LmOf t * XmOf t = 1 ∧ LmOf t * (A - 1) * XmOf t = 0 ∧ (A - 1) * XmOf t ≠ 0 ∧
  LmOf t * (A - 1) ≠ 0 ∧
  ((A - 1 + XmOf t * LmOf t).submatrix (fin5 t.2.2.2.2.1).succAbove
      (fin5 t.2.2.2.2.2.1).succAbove).det ≠ 0 ∧
  ((A + 1 - XmOf t * LmOf t).submatrix (fin5 t.2.2.2.2.2.2.1).succAbove
      (fin5 t.2.2.2.2.2.2.2).succAbove).det ≠ 0

instance (A : Matrix (Fin 5) (Fin 5) (ZMod 3)) (t : S3Ent) : Decidable (ValidT5 A t) := by
  unfold ValidT5; infer_instance

@[expose] def covC (t : S3Ent) (a : ℕ) : Bool := dot5 t.2.2.1 a != 0 || dot5 t.2.2.2.1 a != 0
@[expose] def covR (t : S3Ent) (b : ℕ) : Bool := dot5 b t.1 != 0 || dot5 b t.2.1 != 0

@[expose] def maskOf (f : S3Ent → Bool) : List S3Ent → ℕ
  | [] => 0
  | t :: c => (if f t then 1 else 0) + 2 * maskOf f c

/-- coverage check: every pair of nonzero `(c0, r0)` is covered by some entry -/
@[expose] def cover5 (cert : List S3Ent) : Bool :=
  let nz := (List.range 243).filter (· != 0)
  let RC := (nz.map fun a => maskOf (covC · a) cert).eraseDups
  let RR := (nz.map fun b => maskOf (covR · b) cert).eraseDups
  RC.all fun i => RR.all fun j => (i &&& j) != 0

theorem maskOf_and (f g : S3Ent → Bool) : ∀ (cert : List S3Ent),
    (maskOf f cert &&& maskOf g cert) ≠ 0 → ∃ t ∈ cert, f t = true ∧ g t = true := by
  intro cert
  induction cert with
  | nil => intro h; simp [maskOf] at h
  | cons t c ih =>
    intro h
    by_cases hfg : f t = true ∧ g t = true
    · exact ⟨t, List.mem_cons_self .., hfg.1, hfg.2⟩
    · have key := land_cons_no (if f t then 1 else 0) (if g t then 1 else 0) (maskOf f c) (maskOf g c)
        (by split_ifs <;> omega) (by split_ifs <;> omega) (by
          by_cases hf : f t = true
          · right; have : g t ≠ true := fun hg => hfg ⟨hf, hg⟩
            simp [this]
          · left; simp [hf])
      simp only [maskOf] at h
      rw [key] at h
      have h2 : (maskOf f c &&& maskOf g c) ≠ 0 := fun h0 => h (by rw [h0])
      obtain ⟨t', ht', h3, h4⟩ := ih h2
      exact ⟨t', List.mem_cons_of_mem _ ht', h3, h4⟩

theorem cover5_sound (cert : List S3Ent) (h : cover5 cert = true) :
    ∀ a < 243, a ≠ 0 → ∀ b < 243, b ≠ 0 → ∃ t ∈ cert, covC t a = true ∧ covR t b = true := by
  intro a ha ha0 b hb hb0
  simp only [cover5, List.all_eq_true, bne_iff_ne, ne_eq] at h
  have hmemC : maskOf (covC · a) cert ∈
      (((List.range 243).filter (· != 0)).map fun a => maskOf (covC · a) cert).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.mem_map.2 ⟨a, by simp [ha, ha0], rfl⟩
  have hmemR : maskOf (covR · b) cert ∈
      (((List.range 243).filter (· != 0)).map fun b => maskOf (covR · b) cert).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.mem_map.2 ⟨b, by simp [hb, hb0], rfl⟩
  exact maskOf_and _ _ cert (h _ hmemC _ hmemR)

theorem dot5_ne {a b : ℕ} (h : dot5 a b ≠ 0) : dec5 a ⬝ᵥ dec5 b ≠ 0 := by
  intro h0
  rw [← dot5_eq] at h0
  have := (ZMod.natCast_eq_zero_iff (dot5 a b) 3).1 h0
  have h3 := dot5_lt a b
  obtain ⟨k, hk⟩ := this
  omega

theorem specTW_of_cover (A : Matrix (Fin 5) (Fin 5) (ZMod 3)) (cert : List S3Ent)
    (hv : ∀ t ∈ cert, ValidT5 A t) (hcov : cover5 cert = true) (c0 r0 : Fin 5 → ZMod 3)
    (hc : c0 ≠ 0) (hr : r0 ≠ 0) : SpecTW A c0 r0 := by
  obtain ⟨a, ha, rfl⟩ := dec5_cover c0
  obtain ⟨b, hb, rfl⟩ := dec5_cover r0
  have ha0 : a ≠ 0 := by rintro rfl; exact hc dec5_zero
  have hb0 : b ≠ 0 := by rintro rfl; exact hr dec5_zero
  obtain ⟨t, ht, hC, hR⟩ := cover5_sound cert hcov a ha ha0 b hb hb0
  obtain ⟨_, _, _, _, v1, v2, v3, v4, v5, v6⟩ := hv t ht
  refine ⟨XmOf t, LmOf t, v1, v2, v3, v4, ?_, ?_, ⟨_, _, v5⟩, ⟨_, _, v6⟩⟩
  · intro h0
    simp only [covC, Bool.or_eq_true, bne_iff_ne, ne_eq] at hC
    rcases hC with h | h
    · have := congrFun h0 0
      apply dot5_ne h
      simpa [LmOf, Matrix.mulVec, dotProduct, Fin.sum_univ_five, dotProduct_comm] using this
    · have := congrFun h0 1
      apply dot5_ne h
      simpa [LmOf, Matrix.mulVec, dotProduct, Fin.sum_univ_five, dotProduct_comm] using this
  · intro h0
    simp only [covR, Bool.or_eq_true, bne_iff_ne, ne_eq] at hR
    rcases hR with h | h
    · have := congrFun h0 0
      apply dot5_ne h
      simpa [XmOf, Matrix.vecMul, dotProduct, Fin.sum_univ_five] using this
    · have := congrFun h0 1
      apply dot5_ne h
      simpa [XmOf, Matrix.vecMul, dotProduct, Fin.sum_univ_five] using this

end CFSG.LeanEval.Ore.GLCore
