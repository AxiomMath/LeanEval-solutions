module

public import LeanEval.Ore.Sporadic.M3B.P16.Hha2
public import LeanEval.Ore.Sporadic.M3B.Step5M

/-!
# P16 (3c): `|C(aH0) ⊓ C(tbw)| = 5 · |KH ⊓ C(tbw)|`, and `hHa`

From `C(aH0) = ⟨aH0⟩ × KH` (`hdec_KH`): `C(aH0) ⊓ C(tbw) = ⟨aH0⟩ × (KH ⊓ C(tbw))` since `aH0 ∈ C(tbw)`.
With `hdat_KH` (`|KH ⊓ C(tbw)| ∈ {29160, 544320}`), `card_H0_cent_aH0` and the `R`-data
`H2 : 3 ∣ |R ⊓ C(aR)|`, `H600 : 600 ≤ |R ⊓ C(aR)|`: `|H0 ⊓ C(aH0)| = 5 · 29160`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.B.Pinned CFSG.Monster.Generated
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Open

/-- `C(aH0) ⊓ C(tbw)` -/
@[expose] noncomputable def DH : Subgroup Gmat :=
  Subgroup.centralizer ({aH0} : Set Gmat) ⊓ Subgroup.centralizer ({tbw} : Set Gmat)

theorem aH0_mem_DH (hB : Bridge) : aH0 ∈ DH :=
  Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 rfl, (aH0_mem hB).2⟩

theorem zpowers_aH0_le_DH (hB : Bridge) : Subgroup.zpowers aH0 ≤ DH :=
  Subgroup.zpowers_le.2 (aH0_mem_DH hB)

theorem zpowers_inf_KH (hB : Bridge) {w : Gmat} (hw : w ∈ Subgroup.zpowers aH0) (hwK : w ∈ KH) :
    w = 1 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  by_contra hne
  have h5 : orderOf aH0 = 5 := orderOf_aH0 hB
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hdvd : orderOf w ∣ 5 := by
    rw [← h5]; exact orderOf_dvd_of_mem_zpowers hw
  have hw5 : orderOf w = 5 := by
    rcases (Nat.dvd_prime (by norm_num)).1 hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hne
    · exact h
  have hle : Subgroup.zpowers w ≤ Subgroup.zpowers aH0 := Subgroup.zpowers_le.2 hw
  have heq : Subgroup.zpowers w = Subgroup.zpowers aH0 := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [Nat.card_zpowers, Nat.card_zpowers, hw5, h5]
  have : aH0 ∈ Subgroup.zpowers w := by rw [heq]; exact Subgroup.mem_zpowers _
  exact aH0_not_mem_KH hB ((Subgroup.zpowers_le.2 hwK) this)

theorem card_DH (hB : Bridge)
    (h2A : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) = 2 * monsterBabyOrder) :
    Nat.card ↥DH = 5 * Nat.card ↥(KH ⊓ Subgroup.centralizer ({tbw} : Set Gmat)) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hdec := hdec_KH hB h2A
  have haD := aH0_mem_DH hB
  have hKD : ∀ k ∈ KH ⊓ Subgroup.centralizer ({tbw} : Set Gmat), k ∈ DH := fun k hk =>
    Subgroup.mem_inf.2 ⟨KH_le (Subgroup.mem_inf.1 hk).1, (Subgroup.mem_inf.1 hk).2⟩
  let f : ↥(Subgroup.zpowers aH0) × ↥(KH ⊓ Subgroup.centralizer ({tbw} : Set Gmat)) → ↥DH :=
    fun p => ⟨p.1.1 * p.2.1, DH.mul_mem (zpowers_aH0_le_DH hB p.1.2) (hKD _ p.2.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨k, hk⟩⟩ ⟨⟨u', hu'⟩, ⟨k', hk'⟩⟩ h
      have h1 : u * k = u' * k' := congrArg Subtype.val h
      have hw : u'⁻¹ * u = k' * k⁻¹ := by
        calc u'⁻¹ * u = u'⁻¹ * (u * k) * k⁻¹ := by group
          _ = u'⁻¹ * (u' * k') * k⁻¹ := by rw [h1]
          _ = k' * k⁻¹ := by group
      have hwz : u'⁻¹ * u ∈ Subgroup.zpowers aH0 :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ hu') hu
      have hwK : u'⁻¹ * u ∈ KH := by
        rw [hw]
        exact Subgroup.mul_mem _ (Subgroup.mem_inf.1 hk').1 (Subgroup.inv_mem _ (Subgroup.mem_inf.1 hk).1)
      have h1' := zpowers_inf_KH hB hwz hwK
      have huu : u = u' := by
        have := mul_eq_one_iff_eq_inv.1 (show u'⁻¹ * u = 1 from h1')
        simpa using this.symm
      subst huu
      have hkk : k = k' := by
        have := mul_left_cancel h1
        exact this
      subst hkk
      rfl
    · rintro ⟨g, hg⟩
      obtain ⟨hgA, hgT⟩ := Subgroup.mem_inf.1 hg
      obtain ⟨i, k, hkK, rfl⟩ := hdec g hgA
      have hai : aH0 ^ i ∈ Subgroup.zpowers aH0 := by
        rw [← zpow_natCast]; exact Subgroup.zpow_mem_zpowers _ _
      have haiD : aH0 ^ i ∈ DH := zpowers_aH0_le_DH hB hai
      have hkT : k ∈ Subgroup.centralizer ({tbw} : Set Gmat) := by
        have hgT' : aH0 ^ i * k ∈ Subgroup.centralizer ({tbw} : Set Gmat) := hgT
        have hai' : aH0 ^ i ∈ Subgroup.centralizer ({tbw} : Set Gmat) := (Subgroup.mem_inf.1 haiD).2
        have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hai') hgT'
        simpa using this
      exact ⟨(⟨aH0 ^ i, hai⟩, ⟨k, Subgroup.mem_inf.2 ⟨hkK, hkT⟩⟩), rfl⟩
  have := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_prod, Nat.card_zpowers, orderOf_aH0 hB] at this
  exact this.symm

/-- **`hHa`**: `|C_{H0}(aH0)| = 5 · 29160`, given the `R`-data `H2` (`3 ∣ |C_R(aR)|`) and `H600`
(`600 ≤ |C_R(aR)|`). -/
theorem hHa_H0 (hB : Bridge)
    (h2A : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) = 2 * monsterBabyOrder)
    (hN : ¬ 5 ∣ Nat.card rhoH0.ker) (hker : rhoH0.ker = QQ.subgroupOf H0)
    (H2 : 3 ∣ Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({aR hB} : Set (GL (Fin 12) (ZMod 3)))))
    (H600 : 600 ≤ Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({aR hB} : Set (GL (Fin 12) (ZMod 3))))) :
    Nat.card ↥(H0 ⊓ Subgroup.centralizer ({aH0} : Set Gmat)) = 5 * 29160 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  set c := Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({aR hB} : Set (GL (Fin 12) (ZMod 3)))) with hc
  have hH : Nat.card ↥(H0 ⊓ Subgroup.centralizer ({aH0} : Set Gmat)) = 3 ^ 5 * c :=
    card_H0_cent_aH0 hB hN hker
  have hle : (H0 ⊓ Subgroup.centralizer ({aH0} : Set Gmat) : Subgroup Gmat) ≤ DH :=
    fun g hg => Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).2, H0_le_C (Subgroup.mem_inf.1 hg).1⟩
  have hdvd : 3 ^ 5 * c ∣ Nat.card ↥DH := by
    rw [← hH]; exact Subgroup.card_dvd_of_le hle
  have hDH := card_DH hB h2A
  have hpos : 0 < c := by omega
  have hN' : Nat.card ↥(KH ⊓ Subgroup.centralizer ({tbw} : Set Gmat)) = 29160 := by
    rcases hdat_KH hB h2A with h | h
    · exact h
    · exfalso
      rw [hDH, h] at hdvd
      obtain ⟨c', hc'⟩ := H2
      have : 3 ^ 6 ∣ 5 * 544320 := by
        refine Dvd.dvd.trans ?_ hdvd
        exact ⟨c', by rw [hc']; ring⟩
      norm_num at this
  rw [hDH, hN'] at hdvd
  have hle2 : 3 ^ 5 * c ≤ 5 * 29160 := Nat.le_of_dvd (by norm_num) hdvd
  rw [hH]
  have : c = 600 := by omega
  rw [this]; norm_num

end CFSG.LeanEval.Ore.M3B
