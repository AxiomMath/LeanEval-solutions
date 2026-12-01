module

public import LeanEval.Ore.Sporadic.M3B.L3B.Reduce2C
public import LeanEval.Ore.Sporadic.M3B.L3B.Decomp

/-!
# L3B piece 3a: `L3Bcore` modulo the residual `L3Bres` and `h81`

Decompose `g = g₃ g₂` (commuting 3- and 2-parts, orders `3^a`, `2^b`).  Primes of `o` are `2, 3`
(`primes_235`, `not_five_dvd`), `a ≥ 1`, and:
* `a = 1`: `g₃ ∈ ⟨tbw⟩`, `two_part_false`;
* `a = 2`, or `a = 3` with `4 ∣ o(g₂)`: the residual `L3Bres` gives a 2B involution commuting with `g`;
* `a = 3`, `b ≤ 1`: `o ∈ {27, 54}`;
* `a ≥ 4`: excluded by `h81`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B

/-- the residual case of `L3Bcore`: the 3-part has order `9`, or order `27` with a 2-part of order
`≥ 4`; then a 2B involution commutes with `g` -/
def L3Bres : Prop := ∀ g t' : Gmat, L3BPair g t' → ∀ g₃ g₂ : Gmat, g = g₃ * g₂ →
  g₃ * g₂ = g₂ * g₃ → (∃ a : ℕ, orderOf g₃ = 3 ^ a) → (∃ b : ℕ, orderOf g₂ = 2 ^ b) →
  Nat.Coprime (orderOf g₃) (orderOf g₂) →
  (orderOf g₃ = 9 ∨ (orderOf g₃ = 27 ∧ 4 ∣ orderOf g₂)) →
  ∃ x : Gmat, IsConj xGmat x ∧ x * g = g * x

/-- the inputs of pieces 1 and 2 -/
structure L3BIn where
  hker : rhoH0.ker = QQ.subgroupOf H0
  h2B : ∀ x : H0, orderOf x = 2 → mfix (rhoH0 x) ≠ 8 → IsConj xGmat (x : Gmat)
  zH0 : H0
  hz2 : orderOf zH0 = 2
  hzρ : rhoH0 zH0 = -1
  aH0 : H0
  haA : IsConj t5A (aH0 : Gmat)
  haH : orderOf aH0 = 5
  hcls5 : ∀ A ∈ rhoH0.range, orderOf A = 5 → mfix A = 0 ∨
    (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 aH0 * h⁻¹)
  h0 : CgL0
  h7 : CgL7
  h11 : CgL11
  h13 : CgLp 13 {13, 26, 104}
  h17 : CgLp 17 {17, 34}
  h19 : CgLp 19 {19, 38}
  h23 : CgLp 23 ∅
  h31 : CgLp 31 {31, 62}
  h47 : CgLp 47 {47, 94}

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1000000 in
/-- **L3B piece 3a.** -/
theorem l3bcore_of (I : L3BIn) (h81 : ∀ y ∈ H0, (∃ a : ℕ, orderOf y = 3 ^ a) → ¬ 81 ∣ orderOf y)
    (hres : L3Bres) : L3Bcore := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro g t' hg ht hconj hcomm htbw hnH hgr hnc
  have h : L3BPair g t' := ⟨hg, ht, hconj, hcomm, htbw, hnH, hgr, hnc⟩
  have hp235 := primes_235 I.h0 I.h7 I.h11 I.h13 I.h17 I.h19 I.h23 I.h31 I.h47 h
  have h5 := not_five_dvd I.hker I.h2B I.zH0 I.hz2 I.hzρ I.aH0 I.haA I.haH I.hcls5 h
  have h3 := three_dvd_order h
  obtain ⟨a, b, hab⟩ := smooth23 (orderOf g) (orderOf_pos g) (fun p hp hpd => by
    rcases hp235 p hp hpd with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · subst e; exact absurd hpd h5)
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have : a = 0 := by omega
    subst this
    rw [hab] at h3
    simp only [pow_zero, mul_one] at h3
    have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)
    omega
  have hcop : Nat.Coprime (3 ^ a) (2 ^ b) := Nat.Coprime.pow _ _ (by norm_num)
  obtain ⟨g₃, g₂, hgeq, hc32, hm3, hm2, ho3, ho2⟩ := decomp_coprime (g := g) hcop
    (by rw [hab]; ring) (by positivity) (by positivity)
  have hz : Subgroup.zpowers g ≤ H0 := Subgroup.zpowers_le.mpr hg
  have hg₃H : g₃ ∈ H0 := hz hm3
  have hg₂H : g₂ ∈ H0 := hz hm2
  have hcommG : g₃ * g₂ = g₂ * g₃ := hc32
  -- conclusions from the residual
  have hres' : (orderOf g₃ = 9 ∨ (orderOf g₃ = 27 ∧ 4 ∣ orderOf g₂)) → False := by
    intro hcase
    obtain ⟨x, hx, hxg⟩ := hres g t' h g₃ g₂ hgeq hcommG ⟨a, ho3⟩ ⟨b, ho2⟩
      (by rw [ho3, ho2]; exact hcop) hcase
    obtain ⟨c, hc⟩ := noHmat_false (g := g) hx hxg
    exact hnH c hc
  have hg0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have ha4 : a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a := by omega
  rcases ha4 with ha | ha | ha | ha
  · -- `a = 1`
    exfalso
    subst ha
    have hx3 : orderOf g₃ = 3 := by rw [ho3]; norm_num
    have hgz : g * g₂⁻¹ ∈ Subgroup.zpowers tbw := by
      have e : g * g₂⁻¹ = g₃ := by rw [hgeq]; group
      rw [e]
      exact mem_zpowers_of_order3 hg0 h3 hm3 htbw hx3 tbCommData.orderOf_z
    exact two_part_false I.hker I.h2B I.zH0 I.hz2 I.hzρ h hg₂H ⟨b, ho2⟩ hgz
  · exfalso
    subst ha
    exact hres' (Or.inl (by rw [ho3]; norm_num))
  · by_cases hb : 2 ≤ b
    · exfalso
      subst ha
      refine hres' (Or.inr ⟨by rw [ho3]; norm_num, ?_⟩)
      rw [ho2]
      calc 4 = 2 ^ 2 := by norm_num
        _ ∣ 2 ^ b := pow_dvd_pow 2 hb
    · subst ha
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl
      · left; rw [hab]; norm_num
      · right; rw [hab]; norm_num
  · exfalso
    have h81d : 81 ∣ orderOf g₃ := by
      rw [ho3]
      calc 81 = 3 ^ 4 := by norm_num
        _ ∣ 3 ^ a := pow_dvd_pow 3 ha
    exact h81 g₃ hg₃H ⟨a, ho3⟩ h81d

end CFSG.LeanEval.Ore.M
