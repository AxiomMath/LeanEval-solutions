module

public import LeanEval.Ore.Sporadic.B3B.Model

/-!
# B3B model: kernel-fast 8×8 matrices over `F_3` as lists of naturals

`NM = List (List ℕ)`; `nmul` multiplies with Nat arithmetic (GMP-accelerated in the kernel); `toM` interprets as a `Mat8`.
`toM_nmul : toM (nmul A B) = toM A * toM B` lets kernel-checked identities between `NM`s transfer to `Mat8`.
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

abbrev NM : Type := List (List ℕ)

@[expose] def nget (A : NM) (i j : ℕ) : ℕ := (A.getD i []).getD j 0

/-- specification of the product (slow in the kernel) -/
@[expose] def nmulS (A B : NM) : NM :=
  (List.range 8).map fun i => (List.range 8).map fun j =>
    (nget A i 0 * nget B 0 j + nget A i 1 * nget B 1 j + nget A i 2 * nget B 2 j + nget A i 3 * nget B 3 j +
      nget A i 4 * nget B 4 j + nget A i 5 * nget B 5 j + nget A i 6 * nget B 6 j + nget A i 7 * nget B 7 j) % 3

@[expose] def ntr (A : NM) : NM := (List.range 8).map fun i => (List.range 8).map fun j => nget A j i

@[expose] def NI : NM := (List.range 8).map fun i => (List.range 8).map fun j => if i = j then 1 else 0

@[expose] def toM (A : NM) : Mat8 := Matrix.of fun (i j : Fin 8) => ((nget A i.val j.val : ℕ) : ZMod 3)

theorem nget_map (f : ℕ → ℕ → ℕ) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    nget ((List.range 8).map fun i => (List.range 8).map fun j => f i j) i j = f i j := by
  simp [nget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hi, hj]

theorem toM_nmulS (A B : NM) : toM (nmulS A B) = toM A * toM B := by
  ext i j
  simp only [toM, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_eight]
  unfold nmulS
  rw [nget_map _ i.2 j.2]
  push_cast
  rw [ZMod.natCast_mod]
  push_cast
  rfl

@[expose] def dotn : ℕ → List ℕ → List ℕ → ℕ
  | n + 1, a :: as, b :: bs => a * b + dotn n as bs
  | _, _, _ => 0

/-- columns of `B` -/
@[expose] def ntc (B : NM) : NM := (List.range 8).map fun j => B.map fun r => r.getD j 0

/-- the product, kernel-fast: row dot column on lists -/
@[expose] def nmul (A B : NM) : NM :=
  (List.range 8).map fun i => (ntc B).map fun c => dotn 8 (A.getD i []) c % 3

theorem dotn_eq : ∀ (n : ℕ) (r c : List ℕ),
    dotn n r c = ∑ k ∈ Finset.range n, r.getD k 0 * c.getD k 0 := by
  intro n
  induction n with
  | zero => intro r c; simp [dotn]
  | succ n ih =>
    intro r c
    rcases r with _ | ⟨a, as⟩
    · simp [dotn]
    rcases c with _ | ⟨b, bs⟩
    · simp [dotn]
    rw [Finset.sum_range_succ', dotn, ih]
    simp [List.getD_cons_succ, add_comm]

theorem nmul_eq (A B : NM) : nmul A B = nmulS A B := by
  unfold nmul nmulS
  apply List.map_congr_left
  intro i _
  unfold ntc
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.1 hj
  simp only [Function.comp, nget]
  rw [dotn_eq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hg : ∀ k : ℕ, (List.map (fun r : List ℕ => r.getD j 0) B).getD k 0 = (B.getD k []).getD j 0 := by
    intro k
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases B[k]? <;> simp
  simp only [hg]

theorem toM_nmul (A B : NM) : toM (nmul A B) = toM A * toM B := by
  rw [nmul_eq, toM_nmulS]

theorem toM_ntr (A : NM) : toM (ntr A) = (toM A).transpose := by
  ext i j
  simp only [toM, Matrix.of_apply, Matrix.transpose_apply]
  unfold ntr
  rw [nget_map _ i.2 j.2]

theorem toM_NI : toM NI = 1 := by
  ext i j
  simp only [toM, Matrix.of_apply]
  unfold NI
  rw [nget_map _ i.2 j.2]
  by_cases h : i = j
  · subst h; simp
  · have : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [this, h]

theorem toM_inj_of_lt {A B : NM} (hA : ∀ i j : ℕ, nget A i j < 3) (hB : ∀ i j : ℕ, nget B i j < 3)
    (h : toM A = toM B) (i j : Fin 8) : nget A i j = nget B i j := by
  have := congrFun (congrFun h i) j
  simp only [toM, Matrix.of_apply] at this
  have h3 := (ZMod.natCast_eq_natCast_iff' _ _ 3).1 this
  rw [Nat.mod_eq_of_lt (hA i j), Nat.mod_eq_of_lt (hB i j)] at h3
  exact h3

end CFSG.LeanEval.Ore.B3B.H3a
