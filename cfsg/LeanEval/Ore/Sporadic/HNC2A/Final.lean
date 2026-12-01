module

public import LeanEval.Ore.Sporadic.HNC2A.ClassFinal
public import LeanEval.Ore.Sporadic.HNC2A.CgEq
public import LeanEval.Ore.Sporadic.HNCls.Data

/-!
# HN, the block `C(2A)`: centraliser bounds for the words `repW 8a, 10a, 22a, 40a, 40b`

`c2a_hcent` : the five bounds `|C_PH (wordPH (repW i))| ≤ cTabC i` for `i = 17, 20, 44, 52, 53`
(`8a, 10a, 22a, 40a, 40b`), and `c2a_hnc` : `wordPH (repW 52)`, `wordPH (repW 53)` are not conjugate.
The hypothesis `h2a` is `|C_PH(wordPH [0])| ≤ 177408000`, i.e. `HNCls.cent_fusion 1`.
-/

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.Sporadic.HNSchreier

theorem conj_transfer (r g x : PH) (hx : x * g = r * x) :
    IsConj r g ∧ Nat.card (Subgroup.centralizer ({r} : Set PH)) ≤
      Nat.card (Subgroup.centralizer ({g} : Set PH)) := by
  have e : x⁻¹ * r * x⁻¹⁻¹ = g := by
    rw [inv_inv]
    calc x⁻¹ * r * x = x⁻¹ * (r * x) := by group
      _ = g := by rw [← hx]; group
  refine ⟨isConj_iff.2 ⟨x⁻¹, e⟩, ?_⟩
  have := card_cent_le_conj r x⁻¹
  rwa [e] at this

theorem conj_of_words {i : Fin 54} {cx cxn cg cgn : ℕ} {c : List ℕ}
    (hcg : unpack cg cgn = kExp c) (hxl : ∀ l ∈ unpack cx cxn, l < 4)
    (hrl : ∀ l ∈ repW i, l < 4)
    (h : wordPerm (unpack cx cxn ++ unpack cg cgn) = wordPerm (repW i ++ unpack cx cxn)) :
    IsConj (wordPH (repW i)) (wordPH (kExp c)) ∧
      Nat.card (Subgroup.centralizer ({wordPH (repW i)} : Set PH)) ≤
        Nat.card (Subgroup.centralizer ({wordPH (kExp c)} : Set PH)) := by
  rw [hcg] at h
  refine conj_transfer _ _ (wordPH (unpack cx cxn)) (Subtype.ext ?_)
  show wordPerm (unpack cx cxn) * wordPerm (kExp c) = wordPerm (repW i) * wordPerm (unpack cx cxn)
  rw [← wordPerm_append, ← wordPerm_append]; exact h

theorem cc_8a : IsConj (wordPH (repW ⟨17, by norm_num⟩)) (wordPH (kExp cand8a)) ∧
    Nat.card (Subgroup.centralizer ({wordPH (repW ⟨17, by norm_num⟩)} : Set PH)) ≤
      Nat.card (Subgroup.centralizer ({wordPH (kExp cand8a)} : Set PH)) :=
  conj_of_words cg_eq_8a cx_lt_8a rep_lt_8a conj_8a

theorem cc_10a : IsConj (wordPH (repW ⟨20, by norm_num⟩)) (wordPH (kExp cand10a)) ∧
    Nat.card (Subgroup.centralizer ({wordPH (repW ⟨20, by norm_num⟩)} : Set PH)) ≤
      Nat.card (Subgroup.centralizer ({wordPH (kExp cand10a)} : Set PH)) :=
  conj_of_words cg_eq_10a cx_lt_10a rep_lt_10a conj_10a

theorem cc_22a : IsConj (wordPH (repW ⟨44, by norm_num⟩)) (wordPH (kExp cand22a)) ∧
    Nat.card (Subgroup.centralizer ({wordPH (repW ⟨44, by norm_num⟩)} : Set PH)) ≤
      Nat.card (Subgroup.centralizer ({wordPH (kExp cand22a)} : Set PH)) :=
  conj_of_words cg_eq_22a cx_lt_22a rep_lt_22a conj_22a

theorem cc_40a : IsConj (wordPH (repW ⟨52, by norm_num⟩)) (wordPH (kExp cand40a)) ∧
    Nat.card (Subgroup.centralizer ({wordPH (repW ⟨52, by norm_num⟩)} : Set PH)) ≤
      Nat.card (Subgroup.centralizer ({wordPH (kExp cand40a)} : Set PH)) :=
  conj_of_words cg_eq_40a cx_lt_40a rep_lt_40a conj_40a

theorem cc_40b : IsConj (wordPH (repW ⟨53, by norm_num⟩)) (wordPH (kExp cand40b)) ∧
    Nat.card (Subgroup.centralizer ({wordPH (repW ⟨53, by norm_num⟩)} : Set PH)) ≤
      Nat.card (Subgroup.centralizer ({wordPH (kExp cand40b)} : Set PH)) :=
  conj_of_words cg_eq_40b cx_lt_40b rep_lt_40b conj_40b

theorem c2a_hcent (h2a : Nat.card (Subgroup.centralizer ({wordPH [0]} : Set PH)) ≤ 177408000) :
    Nat.card (Subgroup.centralizer ({wordPH (repW ⟨17, by norm_num⟩)} : Set PH)) ≤
      cTabC ⟨17, by norm_num⟩ ∧
    Nat.card (Subgroup.centralizer ({wordPH (repW ⟨20, by norm_num⟩)} : Set PH)) ≤
      cTabC ⟨20, by norm_num⟩ ∧
    Nat.card (Subgroup.centralizer ({wordPH (repW ⟨44, by norm_num⟩)} : Set PH)) ≤
      cTabC ⟨44, by norm_num⟩ ∧
    Nat.card (Subgroup.centralizer ({wordPH (repW ⟨52, by norm_num⟩)} : Set PH)) ≤
      cTabC ⟨52, by norm_num⟩ ∧
    Nat.card (Subgroup.centralizer ({wordPH (repW ⟨53, by norm_num⟩)} : Set PH)) ≤
      cTabC ⟨53, by norm_num⟩ := by
  obtain ⟨-, -, b8, b10, b22, b40a, b40b, -, -⟩ := c2a_final h2a
  have t17 : cTabC ⟨17, by norm_num⟩ = 80 := by decide +kernel
  have t20 : cTabC ⟨20, by norm_num⟩ = 2000 := by decide +kernel
  have t44 : cTabC ⟨44, by norm_num⟩ = 22 := by decide +kernel
  have t52 : cTabC ⟨52, by norm_num⟩ = 40 := by decide +kernel
  have t53 : cTabC ⟨53, by norm_num⟩ = 40 := by decide +kernel
  rw [t17, t20, t44, t52, t53]
  exact ⟨le_trans cc_8a.2 b8, le_trans cc_10a.2 b10, le_trans cc_22a.2 b22,
    le_trans cc_40a.2 b40a, le_trans cc_40b.2 b40b⟩

theorem c2a_hnc (h2a : Nat.card (Subgroup.centralizer ({wordPH [0]} : Set PH)) ≤ 177408000) :
    ¬ IsConj (wordPH (repW ⟨52, by norm_num⟩)) (wordPH (repW ⟨53, by norm_num⟩)) := by
  obtain ⟨-, -, -, -, -, -, -, -, hn⟩ := c2a_final h2a
  intro h
  exact hn (cc_40a.1.symm.trans (h.trans cc_40b.1))

end CFSG.LeanEval.Ore.HNC2A
