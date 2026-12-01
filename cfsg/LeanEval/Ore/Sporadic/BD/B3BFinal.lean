module

public import LeanEval.Ore.Sporadic.BD.B3BLink
public import LeanEval.Ore.Sporadic.B3B.H5Final
public import LeanEval.Ore.Sporadic.B3B.Order

/-!
# B-3B: the final instantiation on `NativeSporadic.B`

`hodd3B_final`: the `hodd3B` statement for `B` (the `3B` row: every `g ∈ C_B(t)`, `t` of order 3 not 2A-inverted,
`t ∈ ⟨g⟩`, not a 3-element, with involution power not `zB`-conjugate, is a commutator) from the two named inputs
* `H : H5Data B` (H4: the Heisenberg embedding of `R = O_3(C_B(3B))`, `n₀ n₁`, the `j0`/cube/`s9`/witness words,
  all proved in `B` itself — e.g. by pushing `M`-data along `πB'`), and
* `tp : Nat.card S = 3317760 → ThreePrimeLayer` (H3a).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.B3B

open CFSG.Blueprint.NativeSporadic

/-- the finiteness of `B` -/
noncomputable instance : Finite B := CFSG.Monster.B.Pinned.finite_B

/-- **`hodd3B` for `B`, from H4 and H3a.** -/
theorem hodd3B_final (H : CFSG.LeanEval.Ore.B3B.H5Data B)
    (tp : Nat.card CFSG.LeanEval.Ore.B3B.S = 3317760 → CFSG.LeanEval.Ore.B3B.ThreePrimeLayer) :
    ∀ t : B, orderOf t = 3 → ¬ InvA' t →
      ∀ g ∈ Subgroup.centralizer ({t} : Set B), t ∈ Subgroup.zpowers g →
        (¬ ∃ k, orderOf g = 3 ^ k) →
        (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) H.E.zB) → g ∈ commutatorSet B := by
  have hcard := CFSG.LeanEval.Ore.B3B.card_cent_eq H.D H.hC CFSG.LeanEval.Ore.B3B.S_card_ge
  have hord : orderOf H.D.t = 3 := H.D.orderOf_t
  intro t ht hnA g hg hz h3 h2
  exact hodd3B_of_body H.E.zB H.D.t InvA' (hlink_B H.D.t hord hcard)
    (fun g hg hz hadm => CFSG.LeanEval.Ore.B3B.hbody_Adm' H tp g hg hz hadm) t ht hnA g hg hz h3 h2

/-- the same with the 2B exclusion stated for any `z` conjugate to `H.E.zB` -/
theorem hodd3B_final_of_conj (H : CFSG.LeanEval.Ore.B3B.H5Data B)
    (tp : Nat.card CFSG.LeanEval.Ore.B3B.S = 3317760 → CFSG.LeanEval.Ore.B3B.ThreePrimeLayer)
    (z : B) (hz : IsConj z H.E.zB) :
    ∀ t : B, orderOf t = 3 → ¬ InvA' t →
      ∀ g ∈ Subgroup.centralizer ({t} : Set B), t ∈ Subgroup.zpowers g →
        (¬ ∃ k, orderOf g = 3 ^ k) →
        (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) z) → g ∈ commutatorSet B := by
  intro t ht hnA g hg hzp h3 h2
  exact hodd3B_final H tp t ht hnA g hg hzp h3 fun h e => h2 h (e.trans hz.symm)

/-- the centraliser order of the `3B` element of `H` -/
theorem card_cent_final (H : CFSG.LeanEval.Ore.B3B.H5Data B) :
    Nat.card (Subgroup.centralizer ({H.D.t} : Set B)) = 65303470080 :=
  CFSG.LeanEval.Ore.B3B.card_cent_eq H.D H.hC CFSG.LeanEval.Ore.B3B.S_card_ge

end CFSG.LeanEval.Ore.BD.B3B
