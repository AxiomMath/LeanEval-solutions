module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.Asm1
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Cover104
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Cent13
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Orbit
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Gen104
public import LeanEval.Ore.Sporadic.Local.Cover
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterTwoA

/-!
# Assembly for the classes of order 104: data → Ore
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Monster.Tri CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance

theorem orderOf_eq_104 {G : Type*} [Group G] {g : G} (h104 : g ^ 104 = 1) (h8 : g ^ 8 ≠ 1)
    (h52 : g ^ 52 ≠ 1) : orderOf g = 104 := by
  have hd : orderOf g ∣ 104 := orderOf_dvd_of_pow_eq_one h104
  have hmem : orderOf g ∈ Nat.divisors 104 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
  have hdiv : Nat.divisors 104 = {1, 2, 4, 8, 13, 26, 52, 104} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have e8 : orderOf g ∣ 8 → False := fun h => h8 (orderOf_dvd_iff_pow_eq_one.1 h)
  have e52 : orderOf g ∣ 52 → False := fun h => h52 (orderOf_dvd_iff_pow_eq_one.1 h)
  rcases hmem with h | h | h | h | h | h | h | h
  · exact absurd (h ▸ (by norm_num : 1 ∣ 8)) e8
  · exact absurd (h ▸ (by norm_num : 2 ∣ 8)) e8
  · exact absurd (h ▸ (by norm_num : 4 ∣ 8)) e8
  · exact absurd (h ▸ (by norm_num : 8 ∣ 8)) e8
  · exact absurd (h ▸ (by norm_num : 13 ∣ 52)) e52
  · exact absurd (h ▸ (by norm_num : 26 ∣ 52)) e52
  · exact absurd (h ▸ (by norm_num : 52 ∣ 52)) e52
  · exact h

theorem mem_of_data_104 (G0 Cs N1 N2 N3 W E3 g1 Cg : Gmat)
    (hG0 : G0 ^ 104 = 1) (hCs : Cs * G0 ^ 52 * Cs⁻¹ = tGmat) (hG08 : G0 ^ 8 ≠ 1)
    (hN1 : N1 * G0 * N1⁻¹ = G0 ^ 35) (hN2 : N2 * G0 * N2⁻¹ = G0 ^ 75)
    (hN3 : N3 * G0 * N3⁻¹ = G0 ^ 63)
    (hW : W ^ 2 = 1) (hWx : W * G0 ^ 65 * W⁻¹ = G0 ^ 195) (hWy : W * G0 ^ 40 = G0 ^ 40 * W)
    (hE : E3 ^ 3 = 1) (hE1 : E3 ≠ 1) (hEs : E3 * G0 ^ 52 = G0 ^ 52 * E3)
    (hEy : E3 * G0 ^ 40 = G0 ^ 40 * E3)
    (hg1 : g1 ∈ commutatorSet Gmat) (hg1o : g1 ^ 104 = 1)
    (hCg : Cg * g1 ^ 52 * Cg⁻¹ = tGmat) (hg18 : g1 ^ 8 ≠ 1) :
    ∀ g : Gmat, orderOf g = 104 → (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) → g ∈ commutatorSet Gmat := by
  haveI : Finite Gmat := (generated_rational_group_finite_simple).2.2
  have htne : tGmat ≠ 1 := by
    intro h; have := orderOf_tGmat; rw [h, orderOf_one] at this; omega
  have hSt : G0 ^ 52 = Cs⁻¹ * tGmat * Cs := by rw [← hCs]; group
  have hG052 : G0 ^ 52 ≠ 1 := by
    intro h; apply htne; rw [← hCs, h]; group
  have hg152 : g1 ^ 52 ≠ 1 := by
    intro h; apply htne; rw [← hCg, h]; group
  have hG0o : orderOf G0 = 104 := orderOf_eq_104 hG0 hG08 hG052
  have hg1o' : orderOf g1 = 104 := orderOf_eq_104 hg1o hg18 hg152
  -- hypotheses of cover_104
  have hs2 : orderOf (G0 ^ 52) = 2 := by
    rw [hSt]
    have := orderOf_conj_eq Cs⁻¹ tGmat
    simpa [orderOf_tGmat] using this
  have hC : Nat.card (Subgroup.centralizer ({G0 ^ 52} : Set Gmat)) = 2 * monsterBabyOrder := by
    have h := natCard_centralizer_mulEquiv (MulAut.conj Cs) (G0 ^ 52)
    simp only [MulAut.conj_apply, hCs] at h
    rw [← h]; exact MonsterFiveGmat.natCard_centralizer_tGmat
  have h13 : ¬ 13 ^ 2 ∣ Nat.card (Subgroup.centralizer ({G0 ^ 52} : Set Gmat)) := by
    rw [hC]; norm_num [monsterBabyOrder]
  have oy0 : orderOf (G0 ^ 40) = 13 := by
    rw [orderOf_pow' _ (by norm_num), hG0o]; norm_num
  have hD : Nat.card (↥(Subgroup.centralizer ({G0 ^ 52} : Set Gmat) ⊓
      Subgroup.centralizer ({G0 ^ 40} : Set Gmat))) ≤ 936 := by
    have hx : orderOf (Cs * G0 ^ 40 * Cs⁻¹) = 13 := by rw [orderOf_conj_eq]; exact oy0
    have hxt : (Cs * G0 ^ 40 * Cs⁻¹) * tGmat = tGmat * (Cs * G0 ^ 40 * Cs⁻¹) := by
      rw [← hCs]
      have hc : G0 ^ 40 * G0 ^ 52 = G0 ^ 52 * G0 ^ 40 := ((Commute.refl G0).pow_pow 40 52).eq
      calc Cs * G0 ^ 40 * Cs⁻¹ * (Cs * G0 ^ 52 * Cs⁻¹) = Cs * (G0 ^ 40 * G0 ^ 52) * Cs⁻¹ := by group
        _ = Cs * (G0 ^ 52 * G0 ^ 40) * Cs⁻¹ := by rw [hc]
        _ = Cs * G0 ^ 52 * Cs⁻¹ * (Cs * G0 ^ 40 * Cs⁻¹) := by group
    have h1 := card_centralizer_tGmat_inf_le_13 hx hxt
    have h2 := CFSG.HardMathSupport.Dickson.BMRows.M11.card_centralizer_inf_map
      (MulAut.conj Cs) (G0 ^ 52) (G0 ^ 40)
    simp only [MulAut.conj_apply, hCs] at h2
    rw [← h2]; exact h1
  have hWx' : W * G0 ^ 65 * W⁻¹ = (G0 ^ 65) ^ 3 := by rw [← pow_mul]; exact hWx
  have hE3o : orderOf E3 = 3 := by
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime hE hE1
  have cover := cover_104 hG0o h13 hD hW hWx' hWy hE3o hEs hEy
  -- the witness
  set a := Cs⁻¹ * Cg with ha
  set h0 := a * g1 * a⁻¹ with hh0
  have hh0p : h0 ^ 52 = G0 ^ 52 := by
    rw [hh0, conj_pow, ha, hSt, ← hCg]; group
  have hh0o : orderOf h0 = 104 := by rw [hh0, orderOf_conj_eq]; exact hg1o'
  obtain ⟨k0, hk0c, hk0⟩ := cover h0 hh0o hh0p
  have hh0cs : h0 ∈ commutatorSet Gmat := by rw [hh0]; exact commutatorSet_conj_mem hg1 a
  have hwk0 : G0 ^ k0 ∈ commutatorSet Gmat := by
    obtain ⟨c, hc⟩ := isConj_iff.1 hk0
    apply mem_commutatorSet_of_conj c
    rw [hc]; exact hh0cs
  have hR : ∀ x ∈ [35, 75, 63], ∃ c : Gmat, c * G0 * c⁻¹ = G0 ^ x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨N1, hN1⟩
    · exact ⟨N2, hN2⟩
    · exact ⟨N3, hN3⟩
  have horb := mem_of_orbit hG0o [35, 75, 63] hR gen104 hk0c hwk0
  intro g hg hH
  obtain ⟨c, hc⟩ := exists_conj_pow_eq_tGmat (m := 52) (by norm_num) (by rw [hg]) hH
  set g1' := c * g * c⁻¹ with hg1'
  have hg1'o : orderOf g1' = 104 := by rw [hg1', orderOf_conj_eq]; exact hg
  set g2 := Cs⁻¹ * g1' * Cs⁻¹⁻¹ with hg2
  have hg2p : g2 ^ 52 = G0 ^ 52 := by
    rw [hg2, conj_pow, hc, hSt]; group
  have hg2o : orderOf g2 = 104 := by rw [hg2, orderOf_conj_eq]; exact hg1'o
  obtain ⟨k, hkc, hkconj⟩ := cover g2 hg2o hg2p
  have hmem : G0 ^ k ∈ commutatorSet Gmat := horb k hkc
  obtain ⟨c2, hc2⟩ := isConj_iff.1 hkconj
  have hg2cs : g2 ∈ commutatorSet Gmat := by rw [← hc2]; exact commutatorSet_conj_mem hmem c2
  have hg1'cs : g1' ∈ commutatorSet Gmat := by
    have := commutatorSet_conj_mem hg2cs Cs
    have e : Cs * g2 * Cs⁻¹ = g1' := by rw [hg2]; group
    rwa [e] at this
  exact mem_commutatorSet_of_conj c hg1'cs

end CFSG.LeanEval.Ore.M.NonReal
