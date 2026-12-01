module

public import LeanEval.Ore.Lie.GLCore.BaseCert
public import LeanEval.Ore.Lie.RCF.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Table machinery over `𝔽₃`

For a field `K` with 3 elements, reduce `CycFact` statements about `A ∈ SL_n(K)` to a finite check over
`ZMod 3`: by the rational canonical form `A ~ bdMat L n`, and a table with one entry for each block list
`L` (exclusion tags or an explicit certificate for `cycFact_of_certO`), checked by `decide +kernel`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial CFSG.LeanEval.Ore CFSG.LeanEval.Ore.RCF

section Poly

variable {R : Type*} [Ring R]

/-- polynomial with integer coefficient list `[c0, c1, …]` -/
@[expose] noncomputable def polyL : List ℤ → R[X]
  | [] => 0
  | a :: c => C (a : R) + X * polyL c

/-- evaluation of `polyL c` at a matrix (Horner) -/
@[expose] def evalM {n : ℕ} (B : Matrix (Fin n) (Fin n) R) : List ℤ → Matrix (Fin n) (Fin n) R
  | [] => 0
  | a :: c => Matrix.diagonal (fun _ => (a : R)) + B * evalM B c

end Poly

theorem aeval_polyL {K : Type*} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (c : List ℤ) :
    aeval B (polyL c : K[X]) = evalM B c := by
  induction c with
  | nil => simp [polyL, evalM]
  | cons a c ih =>
    simp only [polyL, evalM, map_add, map_mul, aeval_C, aeval_X, ih, Matrix.algebraMap_eq_diagonal]
    rfl

theorem map_evalM {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (c : List ℤ) :
    φ.mapMatrix (evalM B c) = evalM (φ.mapMatrix B) c := by
  induction c with
  | nil => simp [evalM]
  | cons a c ih =>
    simp only [evalM, map_add, map_mul, ih]
    congr 1
    ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> simp


section Enum

/-- The field `𝔽₃`. -/
abbrev F3 := ZMod 3

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- all lists of length `k` over `𝔽₃` -/
@[expose] def allListsO : ℕ → List (List F3)
  | 0 => [[]]
  | k + 1 => ([0, 1, 2] : List F3).flatMap fun a => (allListsO k).map (a :: ·)

theorem mem_allListsO : ∀ c : List F3, c ∈ allListsO c.length
  | [] => by simp [allListsO]
  | a :: c => by
    have ha : a ∈ ([0, 1, 2] : List F3) := by revert a; decide
    simp only [List.length_cons, allListsO, List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, c, mem_allListsO c, rfl⟩

/-- all lists of nonempty companion-coefficient lists of total length `m` (with fuel) -/
@[expose] def gen : ℕ → ℕ → List (List (List F3))
  | 0, m => if m = 0 then [[]] else []
  | fuel + 1, m => if m = 0 then [[]] else
      (List.range m).flatMap fun k => (allListsO (k + 1)).flatMap fun c =>
        (gen fuel (m - (k + 1))).map (c :: ·)

theorem mem_gen : ∀ (fuel m : ℕ) (L : List (List F3)), (∀ c ∈ L, c ≠ []) →
    (L.map List.length).sum = m → L.length ≤ fuel → L ∈ gen fuel m := by
  intro fuel
  induction fuel with
  | zero =>
    intro m L hL hs hlen
    have : L = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    simp at hs
    subst hs
    simp [gen]
  | succ fuel ih =>
    intro m L hL hs hlen
    cases L with
    | nil =>
      simp at hs; subst hs; simp [gen]
    | cons c L =>
      simp only [List.map_cons, List.sum_cons] at hs
      have hc : c ≠ [] := hL c (by simp)
      have hpos : 0 < c.length := List.length_pos_iff.2 hc
      have hm : m ≠ 0 := by omega
      simp only [gen, if_neg hm, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨c.length - 1, by omega, c, ?_, L, ?_, rfl⟩
      · have := mem_allListsO c
        rwa [show c.length - 1 + 1 = c.length by omega]
      · refine ih _ L (fun d hd => hL d (by simp [hd])) ?_ (by simp at hlen; omega)
        rw [show c.length - 1 + 1 = c.length by omega]; omega

end Enum


section MapBd

variable {R S : Type*} [Field R] [Field S]

theorem compEntry_map (g : R →+* S) (c : List R) (a b : ℕ) :
    compEntry (c.map g) a b = g (compEntry c a b) := by
  simp only [compEntry, List.length_map]
  split_ifs <;> simp [List.getD_eq_getElem?_getD, List.getElem?_map]
  all_goals (cases h : c[a]? <;> simp)

theorem bdEntry_map (g : R →+* S) : ∀ (L : List (List R)) (a b : ℕ),
    bdEntry (L.map (List.map g)) a b = g (bdEntry L a b)
  | [], a, b => by simp [bdEntry]
  | c :: L, a, b => by
    simp only [List.map_cons, bdEntry, List.length_map]
    split_ifs
    · exact compEntry_map g c a b
    · exact bdEntry_map g L _ _
    · simp

theorem bdMat_map (g : R →+* S) (L : List (List R)) (n : ℕ) :
    bdMat (L.map (List.map g)) n = g.mapMatrix (bdMat L n) := by
  ext a b
  simp [bdMat, bdEntry_map]

end MapBd

end CFSG.LeanEval.Ore.GLCore
