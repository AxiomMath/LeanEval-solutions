module

public import LeanEval.Ore.Sporadic.M3B.CentProd
public import LeanEval.Ore.Sporadic.M3B.SylowFus
public import Mathlib.Tactic.NormNum.Prime

public section

namespace CFSG.LeanEval.Ore.M3B

variable {G : Type*} [Group G] [Finite G]

/-- P17: `11 ∣ [C_G(t) : H] - 1`.  (`H.relIndex (centralizer {t})` is the index `[C_G(t) : H]`
of `H` in `C_G(t)`, since `H ≤ C_G(t)`.)  Inputs: `x ∈ H` of order 11 with `C_G(x) = ⟨x⟩ K`,
`K ≅ M12`-side class datum (`t ∈ K` lies in M12-class 3A with `|C_K(t)| = 54`, the only other
class of elements of order 3 having `|C| = 36`), `|C_H(x)| = 594`, rationality of `x` in `H`,
and `|H|_11 = 11`. -/
theorem step11 {t x : G} {H K : Subgroup G}
    (hx : orderOf x = 11) (hH : H ≤ Subgroup.centralizer {t}) (hxH : x ∈ H) (hxK : x ∉ K)
    (hKc : K ≤ Subgroup.centralizer {x})
    (hdec : ∀ g ∈ Subgroup.centralizer {x}, ∃ i : ℕ, ∃ k ∈ K, g = x ^ i * k)
    (hdat : Nat.card ↥(K ⊓ Subgroup.centralizer {t}) = 54 ∨
      Nat.card ↥(K ⊓ Subgroup.centralizer {t}) = 36)
    (hHx : Nat.card ↥(H ⊓ Subgroup.centralizer {x}) = 11 * 54)
    (hrat : ∀ k : ℤ, ¬ (11 : ℤ) ∣ k → ∃ h ∈ H, h * x * h⁻¹ = x ^ k)
    (hSyl : ¬ 11 ^ 2 ∣ Nat.card H) :
    11 ∣ H.relIndex (Subgroup.centralizer {t}) - 1 := by
  have hp : (11 : ℕ).Prime := by norm_num
  refine prime_dvd_relIndex hp hx hH hxH
    (centralizer_card_le hp hx hH hxH hxK hKc hdec hdat (m := 54) (B := 36) (by norm_num) hHx)
    (by exact_mod_cast hrat) ?_
  intro c hc hcH
  obtain ⟨h, hh, k, hk, he⟩ := sylow_fusion_sub hp hSyl hxH hcH hx
    (by rw [orderOf_conj_eq]; exact hx)
  exact ⟨h, hh, k, by exact_mod_cast hk, he⟩

end CFSG.LeanEval.Ore.M3B
