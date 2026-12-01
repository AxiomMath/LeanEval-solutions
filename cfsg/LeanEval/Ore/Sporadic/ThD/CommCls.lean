module

public import LeanEval.Ore.Sporadic.ThD.CommData
public import LeanEval.Ore.Sporadic.ThD.CommLem
public import LeanEval.Ore.Sporadic.ThD.CommNR

/-!
# Th, Ore: `comm_*` for 8ab, 12abcd, 15ab, 27abc, 30ab from the witnesses of `CommData`

The non-real classes (`12a 12b 15a 15b 27b 27c 30a 30b`) take the hypothesis `NonReal i`
(`reps i` is not conjugate to its inverse): this is what `nc_*` of an inverse pair provides.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Max3.AllConj

theorem fixRkN_symm_one {w : J} {k r : ℕ} (h : fixRkN (thEquivJ.symm w ^ 1) k = r) :
    fixRkN (thEquivJ.symm w) k = r := by
  simpa using h

/-! ### 4a -/

theorem commw_4a : reps 5 ∈ commutatorSet ThG :=
  comm_rk 5 (by decide) comm_w4a (by rw [orderOf_symm, ord_w4a]; rfl) (n := 3) (a := 56) (by decide)
    (fixRkN_symm_one rk_w4a) (by decide)

/-! ### 8a, 8b -/

theorem commw_8ab : reps 12 ∈ commutatorSet ThG ∧ reps 13 ∈ commutatorSet ThG :=
  cover2 (n := 8) (by decide) (by decide) comm_w8x comm_w8y
    (by rw [orderOf_symm, ord_w8x]) (by rw [orderOf_symm, ord_w8y])
    (fun h => by
      have := fixRkN_conj (isConj_pow h 2) 3
      rw [rk_w8x, rk_w8y] at this
      exact absurd this (by norm_num))

theorem commw_8a : reps 12 ∈ commutatorSet ThG := commw_8ab.1
theorem commw_8b : reps 13 ∈ commutatorSet ThG := commw_8ab.2

/-! ### 12a–d -/

theorem commw_12c : reps 20 ∈ commutatorSet ThG :=
  comm_rk 20 (by decide) comm_w12c (by rw [orderOf_symm, ord_w12c]; rfl) (n := 1) (a := 226) (by decide)
    (fixRkN_symm_one rk_w12c) (by decide)

theorem commw_12d : reps 21 ∈ commutatorSet ThG :=
  comm_rk 21 (by decide) comm_w12d (by rw [orderOf_symm, ord_w12d]; rfl) (n := 1) (a := 228) (by decide)
    (fixRkN_symm_one rk_w12d) (by decide)

theorem all12 : ∀ k : Fin 48, ord k = 12 → k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 := by decide

theorem commw_12ab (h18 : NonReal 18) (h19 : NonReal 19) :
    reps 18 ∈ commutatorSet ThG ∧ reps 19 ∈ commutatorSet ThG := by
  have hr : fixRkN (thEquivJ.symm (abProd (commWord x_w12z y_w12z))) 1 = 224 :=
    fixRkN_symm_one rk_w12z
  have hrk : ∀ k : Fin 48, ord k = 12 → ∀ g : ThG, IsConj g (reps k) → fixRkN g 1 = 224 →
      k = 18 ∨ k = 19 := by
    intro k hk g hg hgr
    have hk' : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 := all12 k hk
    rcases hk' with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; subst h
      have := reps_fixRkN 20 (by decide) (by decide) 1 226 (by decide)
      rw [← fixRkN_conj hg 1, hgr] at this; exact absurd this (by norm_num)
    · exfalso; subst h
      have := reps_fixRkN 21 (by decide) (by decide) 1 228 (by decide)
      rw [← fixRkN_conj hg 1, hgr] at this; exact absurd this (by norm_num)
  refine pair_cover' h18 h19 comm_w12z (fun k hk => hrk k ?_ _ hk hr) (fun k hk => hrk k ?_ _ hk ?_)
  · rw [← reps_order k]
    exact (orderOf_eq_of_isConj hk).symm.trans (by rw [orderOf_symm, ord_w12z])
  · rw [← reps_order k]
    exact (orderOf_eq_of_isConj hk).symm.trans (by rw [orderOf_inv, orderOf_symm, ord_w12z])
  · rw [fixRkN_one, fixRk_inv, ← fixRkN_one]; exact hr

theorem commw_12a (h18 : NonReal 18) (h19 : NonReal 19) : reps 18 ∈ commutatorSet ThG := (commw_12ab h18 h19).1
theorem commw_12b (h18 : NonReal 18) (h19 : NonReal 19) : reps 19 ∈ commutatorSet ThG := (commw_12ab h18 h19).2

/-! ### 15a, 15b, 30a, 30b -/

theorem commw_15ab (h24 : NonReal 24) (h25 : NonReal 25) :
    reps 24 ∈ commutatorSet ThG ∧ reps 25 ∈ commutatorSet ThG :=
  pair_cover (n := 15) (by decide) h24 h25 comm_w15 (by rw [orderOf_symm, ord_w15])

theorem commw_15a (h24 : NonReal 24) (h25 : NonReal 25) : reps 24 ∈ commutatorSet ThG := (commw_15ab h24 h25).1
theorem commw_15b (h24 : NonReal 24) (h25 : NonReal 25) : reps 25 ∈ commutatorSet ThG := (commw_15ab h24 h25).2

theorem commw_30ab (h39 : NonReal 39) (h40 : NonReal 40) :
    reps 39 ∈ commutatorSet ThG ∧ reps 40 ∈ commutatorSet ThG :=
  pair_cover (n := 30) (by decide) h39 h40 comm_w30 (by rw [orderOf_symm, ord_w30])

theorem commw_30a (h39 : NonReal 39) (h40 : NonReal 40) : reps 39 ∈ commutatorSet ThG := (commw_30ab h39 h40).1
theorem commw_30b (h39 : NonReal 39) (h40 : NonReal 40) : reps 40 ∈ commutatorSet ThG := (commw_30ab h39 h40).2

/-! ### 27a, 27b, 27c -/

theorem commw_27abc (h36 : NonReal 36) (h37 : NonReal 37) :
    reps 35 ∈ commutatorSet ThG ∧ reps 36 ∈ commutatorSet ThG ∧ reps 37 ∈ commutatorSet ThG :=
  cover27 (by decide) h36 h37 comm_w27a comm_w27b (by rw [orderOf_symm, ord_w27a])
    (by rw [orderOf_symm, ord_w27b])
    (by
      have h1 : fixRk (thEquivJ.symm (abProd (commWord x_w27a y_w27a))) = 238 := by
        rw [← fixRkN_one]; exact fixRkN_symm_one rk_w27a
      have h2 : fixRk (thEquivJ.symm (abProd (commWord x_w27b y_w27b))) = 240 := by
        rw [← fixRkN_one]; exact fixRkN_symm_one rk_w27b
      rw [h1, h2]; norm_num)

theorem commw_27a (h36 : NonReal 36) (h37 : NonReal 37) : reps 35 ∈ commutatorSet ThG := (commw_27abc h36 h37).1
theorem commw_27b (h36 : NonReal 36) (h37 : NonReal 37) : reps 36 ∈ commutatorSet ThG := (commw_27abc h36 h37).2.1
theorem commw_27c (h36 : NonReal 36) (h37 : NonReal 37) : reps 37 ∈ commutatorSet ThG := (commw_27abc h36 h37).2.2

end CFSG.LeanEval.Ore.ThD
