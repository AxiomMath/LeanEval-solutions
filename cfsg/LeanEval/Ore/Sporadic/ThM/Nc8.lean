module

public import LeanEval.Ore.Sporadic.ThM.Inst8a
public import LeanEval.Ore.Sporadic.ThM.Inst8b
public import LeanEval.Ore.Sporadic.ThM.NcInv

/-!
# Th, Ore: `8a` and `8b` are not conjugate

Both representatives satisfy `g⁴ = z`, so a conjugator lies in `M`, and the images in `A9`
have different cycle types `(2,2,2,2)` and `(2,4)`.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native

theorem nc_cycle_ls_n (W1 W2 : List Gen) (n : ℕ) (hx : wordProd W1 ^ n = z) (hy : wordProd W2 ^ n = z)
    (ls1 ls2 : List (List (Fin 9)))
    (e1 : (W1.map (Gen.eval aPerm bPerm)).prod = (ls1.map List.formPerm).prod)
    (e2 : (W2.map (Gen.eval aPerm bPerm)).prod = (ls2.map List.formPerm).prod)
    (hnd1 : ∀ l ∈ ls1, l.Nodup ∧ 2 ≤ l.length)
    (hd1 : (ls1.map List.formPerm).Pairwise Equiv.Perm.Disjoint)
    (hnd2 : ∀ l ∈ ls2, l.Nodup ∧ 2 ≤ l.length)
    (hd2 : (ls2.map List.formPerm).Pairwise Equiv.Perm.Disjoint)
    (hlen : (↑(ls1.map List.length) : Multiset ℕ) ≠ ↑(ls2.map List.length)) :
    ¬ IsConj (wordProd W1) (wordProd W2) :=
  nc_cycle hx hy (by
    rw [e1, e2, cycleType_formPerm_prod ls1 hnd1 hd1, cycleType_formPerm_prod ls2 hnd2 hd2]
    exact hlen)

theorem nc_8a_8b_J : ¬ IsConj (wordProd W_c8a) (wordProd W_c8b) :=
  nc_cycle_ls_n W_c8a W_c8b 4
    (by have h := rep_pow_z W_c8a 8 [2] mask_c8a facts_c8a; simpa using h)
    (by have h := rep_pow_z W_c8b 8 [2] mask_c8b facts_c8b; simpa using h)
    ([[0, 6], [1, 7], [3, 8], [4, 5]] : List (List (Fin 9))) ([[0, 7, 1, 3], [5, 8]] : List (List (Fin 9))) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ncG_of_8 {x y : J} (h : ¬ IsConj x y) :
    ¬ IsConj (thEquivJ.symm x : CFSG.Blueprint.NativeSporadic.Th) (thEquivJ.symm y) := by
  intro h'
  obtain ⟨c, hc⟩ := isConj_iff.1 h'
  apply h
  refine isConj_iff.2 ⟨thEquivJ c, ?_⟩
  have := congrArg thEquivJ hc
  simpa using this

theorem ncG_8a_8b : ¬ IsConj r_c8a r_c8b := ncG_of_8 nc_8a_8b_J

end CFSG.LeanEval.Ore.ThM
