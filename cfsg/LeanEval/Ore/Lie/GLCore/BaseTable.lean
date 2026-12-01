module

public import LeanEval.Ore.Lie.GLCore.BaseCertK

/-!
# Class-representative tables over `ZMod p` and their transfer to arbitrary fields with `p` elements
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

/-! ### compM commutes with ring homomorphisms -/

theorem getD_map_zero {R S : Type*} [Semiring R] [Semiring S] (F : R →+* S) (c : List R) (i : ℕ) :
    (c.map F).getD i 0 = F (c.getD i 0) := by
  induction c generalizing i with
  | nil => simp
  | cons a c ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

theorem compBlk_map {R S : Type*} [Ring R] [Ring S] (F : R →+* S) (c : List R) (i j : ℕ) :
    compBlk (c.map F) i j = F (compBlk c i j) := by
  unfold compBlk
  simp only [List.length_map, getD_map_zero]
  split_ifs <;> simp

theorem compM_map {R S : Type*} [Ring R] [Ring S] (F : R →+* S) (L : List (List R)) :
    ∀ i j, compM (L.map (List.map F)) i j = F (compM L i j) := by
  induction L with
  | nil => intro i j; simp [compM]
  | cons c L ih =>
    intro i j
    simp only [compM, List.map_cons, List.length_map]
    split_ifs <;> simp [compBlk_map, ih]

/-! ### enumeration of all coefficient-list lists -/

@[expose] def coeffs {R : Type*} (elems : List R) : ℕ → List (List R)
  | 0 => [[]]
  | d + 1 => elems.flatMap fun a => (coeffs elems d).map (a :: ·)

@[expose] def allLists {R : Type*} (elems : List R) : ℕ → ℕ → List (List (List R))
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | f + 1, n + 1 => (List.range (n + 1)).flatMap fun d =>
      (coeffs elems (d + 1)).flatMap fun c => (allLists elems f (n - d)).map (c :: ·)

theorem mem_coeffs {R : Type*} {elems : List R} (hel : ∀ x, x ∈ elems) :
    ∀ c : List R, c ∈ coeffs elems c.length := by
  intro c
  induction c with
  | nil => simp [coeffs]
  | cons a c ih => simp [coeffs, List.mem_flatMap, hel a, ih]

theorem mem_allLists {R : Type*} {elems : List R} (hel : ∀ x, x ∈ elems) :
    ∀ (f n : ℕ) (L : List (List R)), (L.map List.length).sum = n → (∀ c ∈ L, c ≠ []) → n ≤ f →
      L ∈ allLists elems f n := by
  intro f
  induction f with
  | zero =>
    intro n L hs hne hn
    have : n = 0 := by omega
    subst this
    cases L with
    | nil => simp [allLists]
    | cons c L =>
      exfalso
      have := hne c (by simp)
      have h1 : 0 < c.length := List.length_pos_iff.2 this
      simp only [List.map_cons, List.sum_cons] at hs; omega
  | succ f ih =>
    intro n L hs hne hn
    cases n with
    | zero =>
      cases L with
      | nil => simp [allLists]
      | cons c L =>
        exfalso
        have := hne c (by simp)
        have h1 : 0 < c.length := List.length_pos_iff.2 this
        simp only [List.map_cons, List.sum_cons] at hs; omega
    | succ n =>
      cases L with
      | nil => simp at hs
      | cons c L =>
        have hc := hne c (by simp)
        obtain ⟨d, hd⟩ : ∃ d, c.length = d + 1 := ⟨c.length - 1, by
          have := List.length_pos_iff.2 hc; omega⟩
        simp only [List.map_cons, List.sum_cons, hd] at hs
        have hmc := mem_coeffs hel c
        rw [hd] at hmc
        simp only [allLists, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨d, by omega, c, hmc, L, ih (n - d) L (by omega)
          (fun c' hc' => hne c' (by simp [hc'])) (by omega), rfl⟩

/-! ### a kernel-friendly determinant -/

@[expose] def ldet {R : Type*} [CommRing R] : (n : ℕ) → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | n + 1, M => ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * M 0 j * ldet n (M.submatrix Fin.succ j.succAbove)

theorem ldet_eq {R : Type*} [CommRing R] : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) R), ldet n M = M.det := by
  intro n
  induction n with
  | zero => intro M; simp [ldet]
  | succ n ih =>
    intro M
    rw [Matrix.det_succ_row_zero]
    simp only [ldet, ih, smul_eq_mul]

/-! ### table entries -/

inductive Ent
  | cyc (B C KB KC : List (List ℕ))
  | det
  | zrow (i : ℕ)
  | neg
  | rk1 (u v : List ℕ)
  | fail

@[expose] def Ent.isNeg : Ent → Bool
  | .neg => true
  | _ => false

@[expose] def zmat (p e : ℕ) (rows : List (List ℕ)) : Matrix (Fin e) (Fin e) (ZMod p) :=
  Matrix.of fun i j => (((rows.getD i []).getD j 0 : ℕ) : ZMod p)

@[expose] def zvec (p e : ℕ) (r : List ℕ) : Fin e → ZMod p := fun i => ((r.getD i 0 : ℕ) : ZMod p)

@[expose] def matOf (p e : ℕ) (L : List (List (ZMod p))) : Matrix (Fin e) (Fin e) (ZMod p) :=
  Matrix.of fun i j : Fin e => compM L i j

/-- companion matrix of the monic polynomial with coefficient list `cs` (leading `1` last). -/
@[expose] def compMat (p e : ℕ) (cs : List (ZMod p)) : Matrix (Fin e) (Fin e) (ZMod p) :=
  Matrix.of fun i j : Fin e => compBlk (cs.take e) i j

@[expose] def e0vec (p e : ℕ) : Fin e → ZMod p := fun i => if (i : ℕ) = 0 then 1 else 0

@[expose] def globOk (p e : ℕ) (cs : List (ZMod p)) : Bool :=
  decide (evalMat cs (compMat p e cs) = 0 ∧ kry (compMat p e cs) (e0vec p e) = 1)

@[expose] def entOk (p e : ℕ) (cs : List (ZMod p)) (M : Matrix (Fin e) (Fin e) (ZMod p)) :
    Ent → Bool
  | .cyc B C KB KC =>
    decide (M * zmat p e C = zmat p e B ∧ zmat p e B * zmat p e KB = zmat p e KB * compMat p e cs ∧
      zmat p e C * zmat p e KC = zmat p e KC * compMat p e cs ∧ ldet e (zmat p e KB) ≠ 0 ∧
      ldet e (zmat p e KC) ≠ 0 ∧ ldet e (zmat p e C) ≠ 0)
  | .det => decide (ldet e M ≠ 1)
  | .zrow i => decide (∃ h : i < e, ∀ j, M ⟨i, h⟩ j = 0)
  | .neg => decide (M = -1)
  | .rk1 u v => decide (M ≠ 1 ∧ M - 1 = Matrix.vecMulVec (zvec p e u) (zvec p e v))
  | .fail => false

@[expose] def tableOk (p e : ℕ) (cs : List (ZMod p)) :
    List (List (List (ZMod p))) → List Ent → Bool
  | [], [] => true
  | L :: Ls, t :: ts => entOk p e cs (matOf p e L) t && tableOk p e cs Ls ts
  | _, _ => false

theorem tableOk_spec (p e : ℕ) (cs : List (ZMod p)) :
    ∀ (Ls : List (List (List (ZMod p)))) (ts : List Ent), tableOk p e cs Ls ts = true →
      ∀ L ∈ Ls, ∃ t, t ∈ ts ∧ entOk p e cs (matOf p e L) t = true := by
  intro Ls
  induction Ls with
  | nil => intro ts _ L hL; simp at hL
  | cons L0 Ls ih =>
    intro ts h L hL
    cases ts with
    | nil => simp [tableOk] at h
    | cons t ts =>
      simp only [tableOk, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hL with rfl | hL
      · exact ⟨t, by simp, h.1⟩
      · obtain ⟨t', ht', h'⟩ := ih ts h.2 L hL
        exact ⟨t', by simp [ht'], h'⟩

end CFSG.LeanEval.Ore.GLCore
