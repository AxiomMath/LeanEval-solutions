module

public import LeanEval.Ore.Sporadic.ThD.Assemble
public import LeanEval.Ore.Sporadic.Rank.NotInv
public import LeanEval.Ore.Sporadic.ThM.Nc8
public import LeanEval.Ore.Sporadic.ThM.BridgeNc
public import LeanEval.Ore.Sporadic.Th3B.Nc27G
public import LeanEval.Ore.Sporadic.Th3B.Nc
public import LeanEval.Ore.Sporadic.ThD.Nc3B

/-!
# Th, Ore: non-conjugacy of representatives of the same order (SORRIED inputs)

Representatives of different orders are not conjugate (`orderOf`); the 34 pairs below have equal order
and need an invariant (power maps, exact centraliser orders, character values, rank of a polynomial in the
matrix model; see `Th/CLASSDATA.md`).
-/

/-!
## Sorried nc_* pairs (name: reps indices)
* `nc_3a_3b`: reps 2 vs reps 3
* `nc_3a_3c`: reps 2 vs reps 4
* `nc_3b_3c`: reps 3 vs reps 4
* `nc_4a_4b`: reps 5 vs reps 6
* `nc_6a_6b`: reps 8 vs reps 9
* `nc_6a_6c`: reps 8 vs reps 10
* `nc_6b_6c`: reps 9 vs reps 10
* `nc_8a_8b`: reps 12 vs reps 13
* `nc_9a_9b`: reps 14 vs reps 15
* `nc_9a_9c`: reps 14 vs reps 16
* `nc_9b_9c`: reps 15 vs reps 16
* `nc_12a_12b`: reps 18 vs reps 19
* `nc_12a_12c`: reps 18 vs reps 20
* `nc_12a_12d`: reps 18 vs reps 21
* `nc_12b_12c`: reps 19 vs reps 20
* `nc_12b_12d`: reps 19 vs reps 21
* `nc_12c_12d`: reps 20 vs reps 21
* `nc_15a_15b`: reps 24 vs reps 25
* `nc_18a_18b`: reps 26 vs reps 27
* `nc_24a_24b`: reps 31 vs reps 32
* `nc_24a_24c`: reps 31 vs reps 33
* `nc_24a_24d`: reps 31 vs reps 34
* `nc_24b_24c`: reps 32 vs reps 33
* `nc_24b_24d`: reps 32 vs reps 34
* `nc_24c_24d`: reps 33 vs reps 34
* `nc_27a_27b`: reps 35 vs reps 36
* `nc_27a_27c`: reps 35 vs reps 37
* `nc_27b_27c`: reps 36 vs reps 37
* `nc_30a_30b`: reps 39 vs reps 40
* `nc_36a_36b`: reps 43 vs reps 44
* `nc_36a_36c`: reps 43 vs reps 45
* `nc_36b_36c`: reps 44 vs reps 45
-/

public section

namespace CFSG.LeanEval.Ore.ThD

/-- non-conjugacy from the 248-dimensional rank invariants `rkTab` -/
theorem nc_of_rk (i j : Fin 48) (n a b : ℕ) (hi : (n, a) ∈ rkTab i) (hj : (n, b) ∈ rkTab j)
    (hab : a ≠ b) (hi42 : i ≠ 42) (hi47 : i ≠ 47) (hj42 : j ≠ 42) (hj47 : j ≠ 47) :
    ¬ IsConj (reps i) (reps j) := by
  rw [reps_eq_reps0 i hi42 hi47, reps_eq_reps0 j hj42 hj47]
  exact not_isConj_of_fixRkN (n := n) (by rw [reps0_fixRkN i n a hi, reps0_fixRkN j n b hj]; exact hab)

theorem nc_3a_3b : ¬ IsConj (reps 2) (reps 3) := by
  exact nc_of_rk 2 3 1 156 162 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_3a_3c : ¬ IsConj (reps 2) (reps 4) := by
  exact nc_of_rk 2 4 1 156 168 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_3b_3c : ¬ IsConj (reps 3) (reps 4) := by
  exact nc_of_rk 3 4 1 162 168 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_4a_4b : ¬ IsConj (reps 5) (reps 6) := by
  exact nc_of_rk 5 6 3 56 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_6a_6b : ¬ IsConj (reps 8) (reps 9) := by
  exact nc_of_rk 8 9 1 208 200 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_6a_6c : ¬ IsConj (reps 8) (reps 10) := by
  exact nc_of_rk 8 10 1 208 204 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_6b_6c : ¬ IsConj (reps 9) (reps 10) := by
  exact nc_of_rk 9 10 1 200 204 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_8a_8b : ¬ IsConj (reps 12) (reps 13) := by
  rw [reps_eq_reps0 12 (by decide) (by decide), reps_eq_reps0 13 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_c8a) rfl, reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_c8b) rfl]
  exact CFSG.LeanEval.Ore.ThM.ncG_8a_8b

theorem nc_9a_9b : ¬ IsConj (reps 14) (reps 15) :=
  nc_of_conc (by decide) (by decide) (by decide) (by decide) (r := CFSG.Sporadic.Th.thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9a) (s := CFSG.Sporadic.Th.thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9b) rfl rfl
    CFSG.LeanEval.Ore.Th3B.nc_9a_9b

theorem nc_9a_9c : ¬ IsConj (reps 14) (reps 16) :=
  nc_of_conc (by decide) (by decide) (by decide) (by decide) (r := CFSG.Sporadic.Th.thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9a) (s := CFSG.Sporadic.Th.thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9c) rfl rfl
    CFSG.LeanEval.Ore.Th3B.nc_9a_9c

theorem nc_9b_9c : ¬ IsConj (reps 15) (reps 16) :=
  nc_of_conc (by decide) (by decide) (by decide) (by decide) (r := CFSG.Sporadic.Th.thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9b) (s := CFSG.Sporadic.Th.thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9c) rfl rfl
    CFSG.LeanEval.Ore.Th3B.nc_9b_9c

theorem nc_12a_12b : ¬ IsConj (reps 18) (reps 19) := by
  rw [reps_eq_reps0 18 (by decide) (by decide), reps_eq_reps0 19 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_c12a) rfl, reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_c12b) rfl]
  exact CFSG.LeanEval.Ore.ThM.ncB_c12a_c12b

theorem nc_12a_12c : ¬ IsConj (reps 18) (reps 20) := by
  exact nc_of_rk 18 20 1 224 226 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_12a_12d : ¬ IsConj (reps 18) (reps 21) := by
  exact nc_of_rk 18 21 1 224 228 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_12b_12c : ¬ IsConj (reps 19) (reps 20) := by
  exact nc_of_rk 19 20 1 224 226 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_12b_12d : ¬ IsConj (reps 19) (reps 21) := by
  exact nc_of_rk 19 21 1 224 228 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_12c_12d : ¬ IsConj (reps 20) (reps 21) := by
  exact nc_of_rk 20 21 1 226 228 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nc_15a_15b : ¬ IsConj (reps 24) (reps 25) := by
  rw [reps_eq_reps0 24 (by decide) (by decide), reps_eq_reps0 25 (by decide) (by decide),
    reps0_of_concEl (i := 24) (r := CFSG.Sporadic.Th.thEquivJ.symm r15J) rfl, reps0_of_concEl (i := 25) (r := CFSG.Sporadic.Th.thEquivJ.symm s15J) rfl]
  exact nc_thG_15

theorem nc_18a_18b : ¬ IsConj (reps 26) (reps 27) := by
  rw [reps_eq_reps0 26 (by decide) (by decide), reps_eq_reps0 27 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_c18a) rfl, reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_c18b) rfl]
  exact CFSG.LeanEval.Ore.ThM.ncB_c18a_c18b

theorem nc_24a_24b : ¬ IsConj (reps 31) (reps 32) := by
  rw [reps_eq_reps0 31 (by decide) (by decide), reps_eq_reps0 32 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24a) rfl, reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24b) rfl]
  exact CFSG.LeanEval.Ore.ThM.ncG_r24a_r24b

theorem nc_24a_24c : ¬ IsConj (reps 31) (reps 33) := by
  rw [reps_eq_reps0 31 (by decide) (by decide), reps_eq_reps0 33 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24a) rfl, reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24c) rfl]
  exact CFSG.LeanEval.Ore.ThM.ncG_r24a_r24c

theorem nc_24a_24d : ¬ IsConj (reps 31) (reps 34) := by
  rw [reps_eq_reps0 31 (by decide) (by decide), reps_eq_reps0 34 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24a) rfl, reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24d) rfl]
  exact CFSG.LeanEval.Ore.ThM.ncG_r24a_r24d

theorem nc_24b_24c : ¬ IsConj (reps 32) (reps 33) := by
  rw [reps_eq_reps0 32 (by decide) (by decide), reps_eq_reps0 33 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24b) rfl, reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24c) rfl]
  exact CFSG.LeanEval.Ore.ThM.ncG_r24b_r24c

theorem nc_24b_24d : ¬ IsConj (reps 32) (reps 34) := by
  rw [reps_eq_reps0 32 (by decide) (by decide), reps_eq_reps0 34 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24b) rfl, reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24d) rfl]
  exact CFSG.LeanEval.Ore.ThM.ncG_r24b_r24d

theorem nc_24c_24d : ¬ IsConj (reps 33) (reps 34) := by
  rw [reps_eq_reps0 33 (by decide) (by decide), reps_eq_reps0 34 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24c) rfl, reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_r24d) rfl]
  exact CFSG.LeanEval.Ore.ThM.ncG_r24c_r24d

theorem nc_27a_27b : ¬ IsConj (reps 35) (reps 36) := by
  rw [reps_eq_reps0 35 (by decide) (by decide), reps_eq_reps0 36 (by decide) (by decide),
    reps0_of_concEl (r := (CFSG.Sporadic.Th.thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep27a)) rfl, reps0_of_concEl (r := CFSG.Sporadic.Th.thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep27b) rfl]
  exact CFSG.LeanEval.Ore.Th3B.nc_27a_27b

theorem nc_27a_27c : ¬ IsConj (reps 35) (reps 37) := by
  rw [reps_eq_reps0 35 (by decide) (by decide), reps_eq_reps0 37 (by decide) (by decide),
    reps0_of_concEl (r := (CFSG.Sporadic.Th.thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep27a)) rfl, reps0_of_concEl (r := (CFSG.Sporadic.Th.thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep27b)⁻¹) rfl]
  exact CFSG.LeanEval.Ore.Th3B.nc_27a_27binv

theorem nc_27b_27c : ¬ IsConj (reps 36) (reps 37) := by
  rw [reps_eq_reps0 36 (by decide) (by decide), reps_eq_reps0 37 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.Sporadic.Th.thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep27b) rfl, reps0_of_concEl (r := (CFSG.Sporadic.Th.thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep27b)⁻¹) rfl]
  exact CFSG.LeanEval.Ore.ThD.nc_27b_27c_G

theorem nc_30a_30b : ¬ IsConj (reps 39) (reps 40) := by
  rw [reps_eq_reps0 39 (by decide) (by decide), reps_eq_reps0 40 (by decide) (by decide),
    reps0_of_concEl (i := 39) (r := CFSG.Sporadic.Th.thEquivJ.symm r30J) rfl, reps0_of_concEl (i := 40) (r := CFSG.Sporadic.Th.thEquivJ.symm s30J) rfl]
  exact nc_thG_30

/-- `31a`, `31b`: `31b` is the inverse of `31a`, which is not conjugate to its inverse (Sylow arithmetic) -/
theorem nc_31a_31b : ¬ IsConj (reps 41) (reps 42) := by
  rw [reps_41, reps_42]
  exact CFSG.LeanEval.Ore.Rank.th_not_isConj_31 card_thG (reps0_order 41) (reps0_card 41)

theorem nc_36a_36b : ¬ IsConj (reps 43) (reps 44) := by
  rw [reps_eq_reps0 43 (by decide) (by decide), reps_eq_reps0 44 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_c36a) rfl, reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_c36b) rfl]
  exact CFSG.LeanEval.Ore.ThM.ncB_c36a_c36b

theorem nc_36a_36c : ¬ IsConj (reps 43) (reps 45) := by
  rw [reps_eq_reps0 43 (by decide) (by decide), reps_eq_reps0 45 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_c36a) rfl, reps0_of_concEl (r := (CFSG.LeanEval.Ore.ThM.r_c36b)⁻¹) rfl]
  exact CFSG.LeanEval.Ore.ThM.ncB_c36a_c36c

theorem nc_36b_36c : ¬ IsConj (reps 44) (reps 45) := by
  rw [reps_eq_reps0 44 (by decide) (by decide), reps_eq_reps0 45 (by decide) (by decide),
    reps0_of_concEl (r := CFSG.LeanEval.Ore.ThM.r_c36b) rfl, reps0_of_concEl (r := (CFSG.LeanEval.Ore.ThM.r_c36b)⁻¹) rfl]
  exact CFSG.LeanEval.Ore.ThM.ncB_c36b_c36c

theorem nc_39a_39b : ¬ IsConj (reps 46) (reps 47) := by
  rw [reps_46, reps_47]; exact s39_nc

/-- the list of same-order index pairs -/
@[expose] def sameOrderPairs : List (Fin 48 × Fin 48) :=
  [(2, 3), (2, 4), (3, 4), (5, 6), (8, 9), (8, 10), (9, 10), (12, 13), (14, 15), (14, 16), (15, 16), (18, 19), (18, 20), (18, 21), (19, 20), (19, 21), (20, 21), (24, 25), (26, 27), (31, 32), (31, 33), (31, 34), (32, 33), (32, 34), (33, 34), (35, 36), (35, 37), (36, 37), (39, 40), (41, 42), (43, 44), (43, 45), (44, 45), (46, 47)]

theorem mem_sameOrderPairs : ∀ i j : Fin 48, i < j → ord i = ord j → (i, j) ∈ sameOrderPairs := by
  decide +kernel

theorem nc_pairs : ∀ p ∈ sameOrderPairs, ¬ IsConj (reps p.1) (reps p.2) := by
  intro p hp
  simp only [sameOrderPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nc_3a_3b
  · exact nc_3a_3c
  · exact nc_3b_3c
  · exact nc_4a_4b
  · exact nc_6a_6b
  · exact nc_6a_6c
  · exact nc_6b_6c
  · exact nc_8a_8b
  · exact nc_9a_9b
  · exact nc_9a_9c
  · exact nc_9b_9c
  · exact nc_12a_12b
  · exact nc_12a_12c
  · exact nc_12a_12d
  · exact nc_12b_12c
  · exact nc_12b_12d
  · exact nc_12c_12d
  · exact nc_15a_15b
  · exact nc_18a_18b
  · exact nc_24a_24b
  · exact nc_24a_24c
  · exact nc_24a_24d
  · exact nc_24b_24c
  · exact nc_24b_24d
  · exact nc_24c_24d
  · exact nc_27a_27b
  · exact nc_27a_27c
  · exact nc_27b_27c
  · exact nc_30a_30b
  · exact nc_31a_31b
  · exact nc_36a_36b
  · exact nc_36a_36c
  · exact nc_36b_36c
  · exact nc_39a_39b

theorem nonconj_reps (i j : Fin 48) (hij : i ≠ j) : ¬ IsConj (reps i) (reps j) := by
  intro h
  by_cases ho : ord i = ord j
  · rcases lt_or_gt_of_ne hij with hl | hl
    · exact nc_pairs (i, j) (mem_sameOrderPairs i j hl ho) h
    · exact nc_pairs (j, i) (mem_sameOrderPairs j i hl ho.symm) h.symm
  · apply ho
    rw [← reps_order i, ← reps_order j]
    exact orderOf_eq_of_isConj h

end CFSG.LeanEval.Ore.ThD
