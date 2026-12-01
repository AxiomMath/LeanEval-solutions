module

public import LeanEval.Ore.Sporadic.M3B.CentProd
public import LeanEval.Ore.Sporadic.M3B.SylowFus
public import Mathlib.Tactic.NormNum.Prime

public section

namespace CFSG.LeanEval.Ore.M3B

variable {G : Type*} [Group G]

/-- Conjugating by `c ∈ C(t)` does not increase `|C(a) ∩ C(t)|`. -/
theorem card_cent_conj_le [Finite G] {t : G} (c a : G) (hc : c ∈ Subgroup.centralizer {t}) :
    Nat.card ↥(Subgroup.centralizer {c⁻¹ * a * c} ⊓ Subgroup.centralizer {t}) ≤
      Nat.card ↥(Subgroup.centralizer {a} ⊓ Subgroup.centralizer {t}) := by
  have hct : t * c = c * t := ((Subgroup.mem_centralizer_iff.mp hc) t (Set.mem_singleton _))
  have hct' : t * c⁻¹ = c⁻¹ * t := by
    calc t * c⁻¹ = c⁻¹ * (c * t) * c⁻¹ := by group
      _ = c⁻¹ * (t * c) * c⁻¹ := by rw [hct]
      _ = c⁻¹ * t := by group
  let f : ↥(Subgroup.centralizer {c⁻¹ * a * c} ⊓ Subgroup.centralizer {t}) →
      ↥(Subgroup.centralizer {a} ⊓ Subgroup.centralizer {t}) := fun g =>
    ⟨c * g * c⁻¹, by
      have h1 := (Subgroup.mem_centralizer_iff.mp g.2.1) (c⁻¹ * a * c) (Set.mem_singleton _)
      have h2 := (Subgroup.mem_centralizer_iff.mp g.2.2) t (Set.mem_singleton _)
      refine ⟨Subgroup.mem_centralizer_iff.mpr ?_, Subgroup.mem_centralizer_iff.mpr ?_⟩
      · intro m hm
        rw [Set.mem_singleton_iff.mp hm]
        calc a * (c * g * c⁻¹) = c * (c⁻¹ * a * c * g) * c⁻¹ := by group
          _ = c * (g * (c⁻¹ * a * c)) * c⁻¹ := by rw [h1]
          _ = c * g * c⁻¹ * a := by group
      · intro m hm
        rw [Set.mem_singleton_iff.mp hm]
        calc t * (c * g * c⁻¹) = (t * c) * g * c⁻¹ := by group
          _ = c * (t * g) * c⁻¹ := by rw [hct]; group
          _ = c * (g * t) * c⁻¹ := by rw [h2]
          _ = c * g * (t * c⁻¹) := by group
          _ = c * g * c⁻¹ * t := by rw [hct']; group⟩
  refine Nat.card_le_card_of_injective f ?_
  intro g g' h
  have := congrArg Subtype.val h
  simp only [f, mul_left_inj, mul_right_inj] at this
  exact Subtype.ext this

/-- P16: `5 ∣ [C_G(t) : H] - 1`.  (`H.relIndex (centralizer {t})` is the index `[C_G(t) : H]`
of `H` in `C_G(t)`, since `H ≤ C_G(t)`.)  Inputs: `a ∈ H` of order 5 with `C_G(a) = ⟨a⟩ K`
(`K ≅ HN`, `t ∈ K`; the HN datum: the order-3 element `t` has `|C_K(t)| ∈ {29160, 544320}`),
`|C_H(a)| = 145800`, rationality of `a` in `H`, and the `H`-fusion datum `hH5` (an element of order 5
of `H` is `H`-conjugate into a generator of `⟨a⟩`, or its `H`-centraliser has order divisible by 16). -/
theorem step5 [Finite G] {t a : G} {H K : Subgroup G}
    (ha : orderOf a = 5) (hH : H ≤ Subgroup.centralizer {t}) (haH : a ∈ H) (haK : a ∉ K)
    (hKc : K ≤ Subgroup.centralizer {a})
    (hdec : ∀ g ∈ Subgroup.centralizer {a}, ∃ i : ℕ, ∃ k ∈ K, g = a ^ i * k)
    (hdat : Nat.card ↥(K ⊓ Subgroup.centralizer {t}) = 29160 ∨
      Nat.card ↥(K ⊓ Subgroup.centralizer {t}) = 544320)
    (hHa : Nat.card ↥(H ⊓ Subgroup.centralizer {a}) = 5 * 29160)
    (hrat : ∀ k : ℤ, ¬ (5 : ℤ) ∣ k → ∃ h ∈ H, h * a * h⁻¹ = a ^ k)
    (hH5 : ∀ z ∈ H, orderOf z = 5 →
      (∃ h ∈ H, ∃ k : ℤ, ¬ (5 : ℤ) ∣ k ∧ h * z * h⁻¹ = a ^ k) ∨
        2 ^ 4 ∣ Nat.card ↥(H ⊓ Subgroup.centralizer {z})) :
    5 ∣ H.relIndex (Subgroup.centralizer {t}) - 1 := by
  have hp : (5 : ℕ).Prime := by norm_num
  have hC := centralizer_card_le hp ha hH haH haK hKc hdec hdat (m := 29160) (B := 544320)
    (by norm_num) hHa
  have hDa : Nat.card ↥(Subgroup.centralizer {a} ⊓ Subgroup.centralizer {t}) = 5 * 29160 := by
    apply le_antisymm (hC.trans hHa.le)
    rw [← hHa]
    exact Subgroup.card_le_of_le (fun g hg => ⟨hg.2, hH hg.1⟩)
  refine prime_dvd_relIndex hp ha hH haH hC (by exact_mod_cast hrat) ?_
  intro c hc hcH
  rcases hH5 _ hcH (by rw [orderOf_conj_eq]; exact ha) with ⟨h, hh, k, hk, he⟩ | h16
  · exact ⟨h, hh, k, by exact_mod_cast hk, he⟩
  · exfalso
    have hdvd := Subgroup.card_dvd_of_le
      (show H ⊓ Subgroup.centralizer {c⁻¹ * a * c} ≤
        Subgroup.centralizer {c⁻¹ * a * c} ⊓ Subgroup.centralizer {t} from
        fun g hg => ⟨hg.2, hH hg.1⟩)
    have hle := card_cent_conj_le c a hc
    have hge := card_cent_conj_le c⁻¹ (c⁻¹ * a * c) (Subgroup.inv_mem _ hc)
    have e : c⁻¹⁻¹ * (c⁻¹ * a * c) * c⁻¹ = a := by group
    rw [e] at hge
    have hz : Nat.card ↥(Subgroup.centralizer {c⁻¹ * a * c} ⊓ Subgroup.centralizer {t}) =
        5 * 29160 := le_antisymm (hle.trans hDa.le) (hDa ▸ hge)
    rw [hz] at hdvd
    have := h16.trans hdvd
    norm_num at this

end CFSG.LeanEval.Ore.M3B
