module

public import LeanEval.Ore.Sporadic.J4.P5.X5R
public import CFSG.Sporadic.J4.QT2LocX0CentMain
public import CFSG.Sporadic.J4.QT2LocX0Main

/-!
# J4-P, `p = 5` (class 5A): every `g ∈ C(t5)` with `t5 ∈ ⟨g⟩` and `3 ∤ ord g` is a commutator

`t5 = fiveElt`, `C(t5) = X0Sub` of order `6720 = 2^6·3·5·7` (corpus), `C = ⟨t5⟩ × K` with
`K = 2^3·L3(2)`.  The proof is `cent_comm_5` (`Gen5C`) applied to kernel-checked data
(`X5Bool`): a Sylow `2`-subgroup of order `64` with a conjugation table to 7 representatives,
an element `x7` of order `7` with `m x7 m⁻¹ = x7²` and nine Sylow `7`-subgroups, and nine
commutator witnesses `[x, y] = t5·r`, `t5·x7^{±1}`.
-/

public section

namespace CFSG.LeanEval.Ore.J4P5

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT2 CFSG.Sporadic.J4.QT2A Subgroup CFSG.LeanEval.Ore

theorem tt_eq : tt = fiveElt := by
  simp [tt, el, wordProd, Y, bw, bw0, el5, gen5, fiveElt, QT2.fiveWord, xJ]

theorem data5 : Data5 tt nn x7 mm SS RR cc :=
  { ht5 := by rw [tt_eq]; exact orderOf_fiveElt_J4
    hC := by rw [tt_eq]; exact card_centralizer_fiveElt j4Facts
    hn := nn_conj
    hSC := SS_le_CC
    hS := card_SS
    hR := hR
    hSrep := hSrep
    hx := x7_mem
    hx7 := seven_facts.1
    hx1 := seven_facts.2.1
    hm := mm_mem
    hm3 := seven_facts.2.2.1
    hmx := seven_facts.2.2.2
    hw1 := w1
    hw2 := w2
    hc := cc_mem
    hdist := dist9 }

theorem J4_P5 : ∀ g ∈ Subgroup.centralizer ({fiveElt} : Set J), fiveElt ∈ Subgroup.zpowers g →
    (∀ q, q.Prime → q ≠ 2 → q < 5 → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  rw [← tt_eq]
  exact cent_comm_5 data5

end CFSG.LeanEval.Ore.J4P5
