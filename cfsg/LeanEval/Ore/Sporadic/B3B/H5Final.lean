module

public import LeanEval.Ore.Sporadic.B3B.H5Main
public import LeanEval.Ore.Sporadic.B3B.NineS2
public import LeanEval.Ore.Sporadic.B3B.Order
public import LeanEval.Ore.Sporadic.BD.B3BGeneric

/-!
# H5a: `hbody_final` — the `hbody` of `hodd3B_of_body` from the H4 data, `S`-facts proved
-/

public section

namespace CFSG.LeanEval.Ore.B3B

variable {G : Type*} [Group G] [Finite G]

/-- **`hbody_final`**: with the H4 data `H` and the `3'`-layer `tp`, every `g ∈ C_G(t)` with `t ∈ ⟨g⟩`
that is not a `3`-element lies in `commutatorSet G` -/
theorem hbody_final (H : H5Data G) (tp : ThreePrimeLayer) :
    ∀ g ∈ Subgroup.centralizer ({H.D.t} : Set G), H.D.t ∈ Subgroup.zpowers g →
      (¬ ∃ k, orderOf g = 3 ^ k) → g ∈ commutatorSet G := by
  obtain ⟨hD, hS⟩ := Setup.mk' H.D H.hC S_card_ge
  exact hbody_of_data H S_card_ge tp (sfacts hS)

/-- the `hbody` shape of `hodd3B_of_body` -/
theorem hbody_Adm (H : H5Data G) (tp : ThreePrimeLayer) :
    ∀ g ∈ Subgroup.centralizer ({H.D.t} : Set G), H.D.t ∈ Subgroup.zpowers g →
      CFSG.LeanEval.Ore.BD.B3B.Adm H.E.zB g → g ∈ commutatorSet G :=
  fun g hg ht hA => hbody_final H tp g hg ht hA.1

/-- `hbody_final` with the `3'`-layer taken under the internally derived `|S| = 3317760` -/
theorem hbody_final' (H : H5Data G) (tp : Nat.card S = 3317760 → ThreePrimeLayer) :
    ∀ g ∈ Subgroup.centralizer ({H.D.t} : Set G), H.D.t ∈ Subgroup.zpowers g →
      (¬ ∃ k, orderOf g = 3 ^ k) → g ∈ commutatorSet G := by
  obtain ⟨hD, hS⟩ := Setup.mk' H.D H.hC S_card_ge
  exact hbody_of_data H S_card_ge (tp hS) (sfacts hS)

/-- the `hbody` shape of `hodd3B_of_body`, with `3'`-layer under `|S| = 3317760` -/
theorem hbody_Adm' (H : H5Data G) (tp : Nat.card S = 3317760 → ThreePrimeLayer) :
    ∀ g ∈ Subgroup.centralizer ({H.D.t} : Set G), H.D.t ∈ Subgroup.zpowers g →
      CFSG.LeanEval.Ore.BD.B3B.Adm H.E.zB g → g ∈ commutatorSet G :=
  fun g hg ht hA => hbody_final' H tp g hg ht hA.1

end CFSG.LeanEval.Ore.B3B
