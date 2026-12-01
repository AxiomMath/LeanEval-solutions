module

public import LeanEval.Ore.Sporadic.Local.SevenSAssemblyP

/-!
# Template for the `3B` local argument

`hCR_of_core` converts the `H3B_core` form "`O_p(C(z)) = QQ` and `C_C(QQ) ≤ QQ`" into the form
`C_C(R) ≤ R` needed by the `pLocal` machinery, and `exists_involution_commute_of_threeB_core`
packages the resulting conclusion for `p = 3`: every `g` with `3 ∥ o(g)` and `g^{o/3}` conjugate to `z`
commutes with an involution.
-/

public section

namespace CFSG.LeanEval.Ore

/-- `C_C(R) ≤ R` for `R = O_p(C(z))` from the statement "`O_p(C(z)) = QQ` and `C_C(QQ) ≤ QQ`"
(the shape of `H3B_core`). -/
theorem hCR_of_core {G : Type*} [Group G] [Finite G] {p : ℕ} (z : G) (QQ : Subgroup G)
    (h1 : (CFSG.pCore p (Subgroup.centralizer ({z} : Set G))).map
      (Subgroup.centralizer ({z} : Set G)).subtype = QQ)
    (h2 : ∀ g ∈ Subgroup.centralizer ({z} : Set G), (∀ r ∈ QQ, g * r = r * g) → g ∈ QQ) :
    ∀ x : Subgroup.centralizer ({z} : Set G),
      (∀ r ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)), x * r = r * x) →
        x ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)) := by
  intro x hx
  have hxQ : (x : G) ∈ QQ := by
    refine h2 x x.2 ?_
    intro r hr
    rw [← h1] at hr
    obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.1 hr
    exact congrArg Subtype.val (hx c hc)
  rw [← h1] at hxQ
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hxQ
  have : y = x := Subtype.ext hyx
  rwa [this] at hy

/-- **p = 3 template (3B).** `z` of order 3, `w` an involution commuting with `z` that inverts
`R ⧸ ⟨z⟩` for `R = O₃(C(z))`, and `C_C(R) ≤ R` in the `H3B_core` form: every `g` with `3 ∥ o(g)`
and `g^{o/3}` conjugate to `z` commutes with an involution. -/
theorem exists_involution_commute_of_threeB_core {G : Type*} [Group G] [Finite G] (z w : G)
    (hz : orderOf z = 3) (hw : orderOf w = 2) (hwz : w * z = z * w) (QQ : Subgroup G)
    (h1 : (CFSG.pCore 3 (Subgroup.centralizer ({z} : Set G))).map
      (Subgroup.centralizer ({z} : Set G)).subtype = QQ)
    (h2 : ∀ g ∈ Subgroup.centralizer ({z} : Set G), (∀ r ∈ QQ, g * r = r * g) → g ∈ QQ)
    (hwinvG : ∀ r ∈ CFSG.pCore 3 (Subgroup.centralizer ({z} : Set G)),
      w * (r : G) * w⁻¹ * (r : G) ∈ Subgroup.zpowers z)
    (g : G) (h3 : 3 ∣ orderOf g) (h9 : ¬ 9 ∣ orderOf g)
    (hg : IsConj (g ^ (orderOf g / 3)) z) :
    ∃ w' : G, orderOf w' = 2 ∧ w' * g = g * w' := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact exists_involution_commute_of_pRoot_winv (p := 3) (by norm_num) z w hz hw hwz
    (hCR_of_core z QQ h1 h2) hwinvG g h3 (by simpa using h9) hg

end CFSG.LeanEval.Ore
