module

public import LeanEval.Ore.Sporadic.M3B.L3B.Excl3
public import LeanEval.Ore.Sporadic.M3B.L3B.Reduce2B
public import LeanEval.Ore.Sporadic.M3B.MainFinal
public import Mathlib.Tactic.NormNum.Prime

/-!
# H_Excl′, piece `X9`: `¬ 9 ∣ o` for a candidate

`x9'_of`: if `g` has no centralising involution and no good root, `7, 11 ∤ o`, `o ≠ 27`, then
`9 ∤ o`.  Route: a 3B-root conjugates `g` into `H0 = C(tbw)` with `tbw ∈ ⟨g⟩`; primes of `o` are
`3` (2: `NoInvol`; 5: `not_five_dvd_gen`; 7, 11: hypotheses; 13: `hJ13`), `81 ∤ o` (`h81_of`), so
`o ∈ {9, 27}`; `o = 9` is excluded by `h9even`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B

/-- A prime dividing `2^14·5²·7·11·13` is one of `2,5,7,11,13`. -/
theorem prime_dvd_cases5 {p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 14 * 5 ^ 2 * 7 * 11 * 13) :
    p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  simp only [hp.dvd_mul] at h
  rcases h with ((((h | h) | h) | h) | h) <;>
    first
      | (have e := dvd_atom_pow hp (by norm_num) h; subst e; simp)
      | (have e := dvd_atom hp (by norm_num) h; subst e; simp)

/-- If `g` has no commuting involution (`NoInvol g`), no 2B involution commutes with `g`. -/
theorem noinvol_no_2B {g : Gmat} (hno : NoInvol g) :
    ∀ x : Gmat, IsConj xGmat x → x * g = g * x → False := by
  intro x hx hxg
  have ho : orderOf x = 2 := by
    rw [← CFSG.Monster.Existence.orderOf_xGmat]
    exact (Uniq.orderOf_eq_of_conj' hx).symm
  exact hno x ho hxg

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1000000 in
/-- the case `g ∈ H0` with `tbw ∈ ⟨g⟩` -/
theorem x9_main (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hcard : Nat.card rhoH0.range = 2 * 448345497600)
    (h2B : ∀ x : H0, orderOf x = 2 → mfix (rhoH0 x) ≠ 8 → IsConj xGmat (x : Gmat))
    (zH0 : H0) (hz2 : orderOf zH0 = 2) (hzρ : rhoH0 zH0 = -1)
    (aH0 : H0) (haA : IsConj t5A (aH0 : Gmat)) (haH : orderOf aH0 = 5)
    (hcls5 : ∀ A ∈ rhoH0.range, orderOf A = 5 → mfix A = 0 ∨
      (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 aH0 * h⁻¹))
    (h9even : ∀ g ∈ H0, orderOf g = 9 → g ^ 3 ∈ Subgroup.zpowers tbw →
      ∃ x : Gmat, orderOf x = 2 ∧ x * g = g * x)
    (hJ13 : ∀ u ∈ H0, orderOf u = 9 → u ^ 3 ∈ Subgroup.zpowers tbw →
      ¬ 13 ∣ Nat.card ↥(H0 ⊓ Subgroup.centralizer {u}))
    {g : Gmat} (hg : g ∈ H0) (htbw : tbw ∈ Subgroup.zpowers g) (hno : NoInvol g)
    (hgr : ¬ GoodRoot g) (h7 : ¬ 7 ∣ orderOf g) (h11 : ¬ 11 ∣ orderOf g)
    (h27 : orderOf g ≠ 27) : ¬ 9 ∣ orderOf g := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro h9
  have hg0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have h3 : 3 ∣ orderOf g := (by norm_num : (3 : ℕ) ∣ 9).trans h9
  have hcardH := card_H0_of hker hcard
  have hcard3 : (Nat.card rhoH0.range).factorization 3 = 7 := by
    rw [hcard]; exact N3.factorization_three
  -- primes of `o`
  have hdvd : orderOf g ∣ 3 ^ 20 * (2 ^ 14 * 5 ^ 2 * 7 * 11 * 13) := by
    have := Subgroup.orderOf_dvd_natCard H0 hg
    rwa [hcardH, show 3 ^ 13 * 2 * suzOrd = 3 ^ 20 * (2 ^ 14 * 5 ^ 2 * 7 * 11 * 13) by
      norm_num [suzOrd]] at this
  have hbad := noinvol_no_2B hno
  have hroot : ∀ p : ℕ, p.Prime → p ∣ orderOf g →
      g ^ (orderOf g / p) ∈ Subgroup.zpowers g ∧ orderOf (g ^ (orderOf g / p)) = p :=
    fun p hp hpd => by
      have ho := orderOf_pow_orderOf_div hg0 hpd
      exact ⟨Subgroup.npow_mem_zpowers _ _, ho⟩
  have hcop : Nat.Coprime (orderOf g) (2 ^ 14 * 5 ^ 2 * 7 * 11 * 13) := by
    apply Nat.coprime_of_dvd
    intro p hp hpo hpm
    rcases prime_dvd_cases5 hp hpm with e | e | e | e | e
    · subst e
      obtain ⟨-, ho⟩ := hroot 2 Nat.prime_two hpo
      exact hno _ ho (Commute.self_pow g _).symm.eq
    · subst e
      exact not_five_dvd_gen hker h2B zH0 hz2 hzρ aH0 haA haH hcls5 hg hgr hbad hpo
    · subst e; exact h7 hpo
    · subst e; exact h11 hpo
    · subst e
      -- `13`: an element of order 13 commutes with `u` of order 9
      obtain ⟨hzm, hzo⟩ := hroot 13 (by norm_num) hpo
      have huo : orderOf (g ^ (orderOf g / 9)) = 9 := orderOf_pow_orderOf_div hg0 h9
      have hum : g ^ (orderOf g / 9) ∈ Subgroup.zpowers g := Subgroup.npow_mem_zpowers _ _
      set u := g ^ (orderOf g / 9) with hu
      have huH : u ∈ H0 := H0.pow_mem hg _
      have hu3o : orderOf (u ^ 3) = 3 := by
        apply orderOf_eq_prime
        · rw [← pow_mul, show 3 * 3 = orderOf u by rw [huo]]; exact pow_orderOf_eq_one u
        · intro h1
          have := orderOf_dvd_of_pow_eq_one h1
          rw [huo] at this
          omega
      have hu3g : u ^ 3 ∈ Subgroup.zpowers g := Subgroup.pow_mem _ hum 3
      have hu3tb : u ^ 3 ∈ Subgroup.zpowers tbw :=
        mem_zpowers_of_order3 hg0 h3 hu3g htbw hu3o tbCommData.orderOf_z
      have hzH : g ^ (orderOf g / 13) ∈ H0 := H0.pow_mem hg _
      have hzc : g ^ (orderOf g / 13) ∈ Subgroup.centralizer {u} := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact ((Commute.pow_pow_self g (orderOf g / 9) (orderOf g / 13)).eq).symm
      have hdvd13 := Subgroup.orderOf_dvd_natCard (H0 ⊓ Subgroup.centralizer {u}) ⟨hzH, hzc⟩
      rw [hzo] at hdvd13
      exact hJ13 u huH huo hu3tb hdvd13
  have hdvd3 : orderOf g ∣ 3 ^ 20 := hcop.dvd_of_dvd_mul_right hdvd
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd3
  have ha2 : 2 ≤ a := by
    by_contra hlt
    push Not at hlt
    have : orderOf g ≤ 3 := by
      rw [ha]; calc 3 ^ a ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 3 := by norm_num
    have := Nat.le_of_dvd (orderOf_pos g) h9
    omega
  by_cases ha4 : 4 ≤ a
  · exact h81_of hker hcard3 g hg ⟨a, ha⟩ (by
      rw [ha]; calc 81 = 3 ^ 4 := by norm_num
        _ ∣ 3 ^ a := pow_dvd_pow 3 ha4)
  · have ha23 : a = 2 ∨ a = 3 := by omega
    rcases ha23 with rfl | rfl
    · -- `o = 9`
      have ho9 : orderOf g = 9 := by rw [ha]; norm_num
      have hg3o : orderOf (g ^ 3) = 3 := by
        apply orderOf_eq_prime
        · rw [← pow_mul, show 3 * 3 = orderOf g by rw [ho9]]; exact pow_orderOf_eq_one g
        · intro h1
          have := orderOf_dvd_of_pow_eq_one h1
          rw [ho9] at this
          omega
      have hg3tb : g ^ 3 ∈ Subgroup.zpowers tbw :=
        mem_zpowers_of_order3 hg0 h3 (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) 3) htbw hg3o
          tbCommData.orderOf_z
      obtain ⟨x, hx2, hxg⟩ := h9even g hg ho9 hg3tb
      exact hno x hx2 hxg
    · exact h27 (by rw [ha]; norm_num)

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1000000 in
/-- **X9** (`¬ 9 ∣ o`) for a candidate, modulo `X3root`, `h9even` and `hJ13`. -/
theorem x9'_of (hX3 : X3rootP) (hC : Subgroup.centralizer ({tbw} : Set Gmat) = H0)
    (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hcard : Nat.card rhoH0.range = 2 * 448345497600)
    (h2B : ∀ x : H0, orderOf x = 2 → mfix (rhoH0 x) ≠ 8 → IsConj xGmat (x : Gmat))
    (zH0 : H0) (hz2 : orderOf zH0 = 2) (hzρ : rhoH0 zH0 = -1)
    (aH0 : H0) (haA : IsConj t5A (aH0 : Gmat)) (haH : orderOf aH0 = 5)
    (hcls5 : ∀ A ∈ rhoH0.range, orderOf A = 5 → mfix A = 0 ∨
      (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 aH0 * h⁻¹))
    (h9even : ∀ g ∈ H0, orderOf g = 9 → g ^ 3 ∈ Subgroup.zpowers tbw →
      ∃ x : Gmat, orderOf x = 2 ∧ x * g = g * x)
    (hJ13 : ∀ u ∈ H0, orderOf u = 9 → u ^ 3 ∈ Subgroup.zpowers tbw →
      ¬ 13 ∣ Nat.card ↥(H0 ⊓ Subgroup.centralizer {u})) :
    ∀ g : Gmat, NoInvol g → ¬ GoodRoot g → ¬ 7 ∣ orderOf g → ¬ 11 ∣ orderOf g →
      orderOf g ≠ 27 → ¬ 9 ∣ orderOf g := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro g hno hgr h7 h11 h27 h9
  have hg0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have h3 : 3 ∣ orderOf g := (by norm_num : (3 : ℕ) ∣ 9).trans h9
  have hy3 : orderOf (g ^ (orderOf g / 3)) = 3 := orderOf_pow_orderOf_div hg0 h3
  have hyg : g ^ (orderOf g / 3) ∈ Subgroup.zpowers g := Subgroup.npow_mem_zpowers _ _
  obtain ⟨c, hc⟩ := isConj_iff.mp (root3_conj_tbw hX3 hgr hyg hy3)
  set y := g ^ (orderOf g / 3) with hy
  have e : tbw = c⁻¹ * y * c := by rw [← hc]; group
  have hg'H : c⁻¹ * g * c ∈ H0 := by
    rw [← hC, Subgroup.mem_centralizer_singleton_iff, e]
    calc c⁻¹ * g * c * (c⁻¹ * y * c) = c⁻¹ * (g * y) * c := by group
      _ = c⁻¹ * (y * g) * c := by rw [(Commute.self_pow g _).eq]
      _ = c⁻¹ * y * c * (c⁻¹ * g * c) := by group
  have hord : orderOf (c⁻¹ * g * c) = orderOf g := M3B.orderOf_conj_eq c g
  have htb : tbw ∈ Subgroup.zpowers (c⁻¹ * g * c) := by
    refine Subgroup.mem_zpowers_iff.mpr ⟨(orderOf g / 3 : ℕ), ?_⟩
    rw [zpow_natCast, conj_pow_inv, e]
  refine x9_main hker hcard h2B zH0 hz2 hzρ aH0 haA haH hcls5 h9even hJ13 hg'H htb
    (fun w hw hcom => hno (c * w * c⁻¹) ?_ ?_) (fun hgr' => hgr (goodRoot_conj hgr')) (by rwa [hord])
    (by rwa [hord]) (by rwa [hord]) (by rwa [hord])
  · rw [← hw]; exact orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective w
  · calc c * w * c⁻¹ * g = c * (w * (c⁻¹ * g * c)) * c⁻¹ := by group
      _ = c * ((c⁻¹ * g * c) * w) * c⁻¹ := by rw [hcom]
      _ = g * (c * w * c⁻¹) := by group

end CFSG.LeanEval.Ore.M
