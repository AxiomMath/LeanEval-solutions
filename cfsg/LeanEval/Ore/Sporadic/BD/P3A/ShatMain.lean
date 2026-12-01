module

public import LeanEval.Ore.Sporadic.BD.P3A.Decomp
public import LeanEval.Ore.Sporadic.BD.P3A.Split
public import LeanEval.Ore.Sporadic.BD.P3A.Restricted
public import CFSG.Monster.B.Fischer.Fi22Faithful
public import CFSG.Monster.B.TwoA.Amalgam.FischerNodesFi22

/-!
# P3A in `Shat`: the 3A centraliser, conditional on Ore for `fi22P` and the outer coset

For `w ∈ sphereThree v`, `s = clabelS v * clabelS w`, `Q = vStab v ⊓ vStab w`, `Q′ = cnGroup v w`
(simple, `≃* fi22P`): every element of `C(s)` is a commutator, given `Ore(fi22P)` and the commutator
property of `s^i q`, `q ∈ Q \ Q′`, `i = 0, 1`.
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- `Q′ = cnGroup v w ≃* fi22P`. -/
theorem cnGroup_mulEquiv_fi22P {v w : CVert} (hw : w ∈ sphereThree v) :
    Nonempty (↥(cnGroup v w) ≃* CFSG.Monster.B.Fischer.fi22P) := by
  obtain ⟨eF⟩ := native_three_transposition_group_nonempty_mulEquiv_Fi22 hw
  exact ⟨eF.trans CFSG.Monster.B.Fischer.fi22PermEquiv⟩

theorem P3A_Shat {v w : CVert} (hw : w ∈ sphereThree v)
    (hF : commutatorSet CFSG.Monster.B.Fischer.fi22P = Set.univ)
    (hout : ∀ q ∈ vStab v ⊓ vStab w, q ∉ cnGroup v w →
      q ∈ commutatorSet Shat ∧ clabelS v * clabelS w * q ∈ commutatorSet Shat) :
    ∀ g ∈ Subgroup.centralizer ({clabelS v * clabelS w} : Set Shat), g ∈ commutatorSet Shat := by
  obtain ⟨hs, hv, hQ, hdec⟩ := tabBThree_decomp hw
  obtain ⟨hHQ⟩ : Nonempty (cnGroup v w ≤ vStab v ⊓ vStab w) := by
    obtain ⟨θ₀, -, hTT⟩ := native_order_three_common_neighbor_three_transposition_group
    obtain ⟨h1, -⟩ := hTT v w hw
    exact ⟨h1⟩
  obtain ⟨e⟩ := cnGroup_mulEquiv_fi22P hw
  have hO : commutatorSet ↥(cnGroup v w) = Set.univ :=
    CFSG.LeanEval.Ore.commutatorSet_eq_univ_of_mulEquiv e hF
  refine CFSG.LeanEval.Ore.P3A.centralizer_subset_commutatorSet_idx2 hs hv
    (vStab v ⊓ vStab w) (cnGroup v w) hHQ ?_ ?_ hdec ?_ (fun q hq h => (hout q hq h).1)
    (fun q hq h => (hout q hq h).2)
  · intro k hk; exact ((hQ k hk).2).symm.eq
  · intro k hk; exact ((hQ k hk).1).symm.eq
  · intro k hk
    have : (⟨k, hk⟩ : ↥(cnGroup v w)) ∈ commutatorSet ↥(cnGroup v w) := hO ▸ Set.mem_univ _
    obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 this
    exact ⟨a, a.2, b, b.2, congrArg Subtype.val hab⟩

theorem P3A_Shat_restricted {v w : CVert} (hw : w ∈ sphereThree v)
    (hF : commutatorSet CFSG.Monster.B.Fischer.fi22P = Set.univ) (Z : Shat → Prop)
    (hout : ∀ q ∈ vStab v ⊓ vStab w, q ∉ cnGroup v w → ¬ 3 ∣ orderOf q →
      (orderOf q % 2 = 0 → ¬ Z (q ^ (orderOf q / 2))) →
      clabelS v * clabelS w * q ∈ commutatorSet Shat) :
    ∀ g ∈ Subgroup.centralizer ({clabelS v * clabelS w} : Set Shat),
      clabelS v * clabelS w ∈ Subgroup.zpowers g →
      (orderOf g % 2 = 0 → ¬ Z (g ^ (orderOf g / 2))) → g ∈ commutatorSet Shat := by
  obtain ⟨hs, hv, hQ, hdec⟩ := tabBThree_decomp hw
  obtain ⟨hHQ⟩ : Nonempty (cnGroup v w ≤ vStab v ⊓ vStab w) := by
    obtain ⟨θ₀, -, hTT⟩ := native_order_three_common_neighbor_three_transposition_group
    obtain ⟨h1, -⟩ := hTT v w hw
    exact ⟨h1⟩
  obtain ⟨e⟩ := cnGroup_mulEquiv_fi22P hw
  have hO : commutatorSet ↥(cnGroup v w) = Set.univ :=
    CFSG.LeanEval.Ore.commutatorSet_eq_univ_of_mulEquiv e hF
  have hsn : clabelS v * clabelS w ∉ vStab v ⊓ vStab w := by
    intro hm
    have hc := ((hQ _ hm).1).eq
    have h2 : (clabelS v * clabelS w) ^ 2 = 1 := by
      have hv' : clabelS v * (clabelS v * clabelS w) * (clabelS v)⁻¹ = (clabelS v * clabelS w)⁻¹ := hv
      have : (clabelS v * clabelS w) * clabelS v = clabelS v * (clabelS v * clabelS w) := hc
      have h3 : (clabelS v * clabelS w) = (clabelS v * clabelS w)⁻¹ := by
        rw [← hv', ← this]; group
      calc (clabelS v * clabelS w) ^ 2 = (clabelS v * clabelS w) * (clabelS v * clabelS w)⁻¹ := by
            rw [pow_two]; nth_rewrite 2 [h3]; rfl
        _ = 1 := mul_inv_cancel _
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hs] at this; omega
  exact CFSG.LeanEval.Ore.P3A.centralizer_subset_commutatorSet_restricted hs hv
    (vStab v ⊓ vStab w) (cnGroup v w) hHQ (fun k hk => ((hQ k hk).2).symm.eq) hsn
    (fun k hk => ((hQ k hk).1).symm.eq) hdec
    (fun k hk => by
      have : (⟨k, hk⟩ : ↥(cnGroup v w)) ∈ commutatorSet ↥(cnGroup v w) := hO ▸ Set.mem_univ _
      obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 this
      exact ⟨a, a.2, b, b.2, congrArg Subtype.val hab⟩) Z hout

end CFSG.HardMathSupport.Dickson.I271
