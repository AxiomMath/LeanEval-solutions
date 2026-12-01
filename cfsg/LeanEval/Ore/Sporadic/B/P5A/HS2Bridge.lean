module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Words
public import LeanEval.Ore.Sporadic.B.P5A.Pin
public import LeanEval.Ore.Sporadic.B.P5A.Pres
public import LeanEval.Ore.Sporadic.B.P5A.Pinned
public import LeanEval.Ore.Sporadic.B.P5A.HS2Iface
public import LeanEval.Ore.Sporadic.B.P5A.Card5A
public import LeanEval.Ore.Sporadic.B.P5ANc.Noncomm

/-!
# `HS2Cover` for concrete word representatives in `B`

`HS2Cover_of_words`: with `a0 = hs100A`, `b0 = hs100B`-type data and `u1 ∈ hs100R` realising the
action of `q0` on `E`, the representatives `(evalW hsAFive hsBFive q0 (v k)) ^ liftExp k` form an
`HS2Cover`, as soon as `evalW a0 b0 u1 (v k)` is a class cover of the outer coset of `hs100R`.
-/

@[expose] public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Dickson.I271 CFSG.RankThree.Native
open TauCeti.Sporadic (hsPresentation)

theorem HS2Cover_of_words (a0 b0 u1 : hs100R)
    (hrel : RelOK (a0 : Equiv.Perm (Fin 100)) (b0 : Equiv.Perm (Fin 100)))
    (ha1 : (a0 : Equiv.Perm (Fin 100)) ≠ 1) (ha : (a0 : Equiv.Perm (Fin 100)) ∈ hs100P)
    (hb : (b0 : Equiv.Perm (Fin 100)) ∈ hs100P) (w1 w2 : List Letter)
    (hB1 : q0B * hsAFive * q0B⁻¹ = evalW hsAFive hsBFive 1 w1)
    (hB2 : q0B * hsBFive * q0B⁻¹ = evalW hsAFive hsBFive 1 w2)
    (hR1 : u1 * a0 * u1⁻¹ = evalW a0 b0 1 w1) (hR2 : u1 * b0 * u1⁻¹ = evalW a0 b0 1 w2)
    (v : Fin 8 → List Letter) (hcert : HS2Cert (fun k => evalW a0 b0 u1 (v k))) :
    HS2Cover (fun k => (evalW hsAFive hsBFive q0B (v k)) ^ liftExp k) := by
  haveI : Finite NativeSporadic.B :=
    Nat.finite_of_card_ne_zero (by rw [CFSG.RankThree.OddKernel.card_B_eq]; norm_num)
  obtain ⟨haa, ha1B, hb5, has, hbs, hrelB⟩ := bFiveHS_parts
  obtain ⟨e, he1, he2⟩ := exists_equiv_of_relators (G := NativeSporadic.B)
    (G' := Equiv.Perm (Fin 100)) hsAFive hsBFive (a0 : Equiv.Perm (Fin 100))
    (b0 : Equiv.Perm (Fin 100)) hrelB ha1B hrel ha1
  obtain ⟨eE⟩ := EFiveA_equiv
  have hcl : Subgroup.closure ({(a0 : Equiv.Perm (Fin 100)), (b0 : Equiv.Perm (Fin 100))} :
      Set (Equiv.Perm (Fin 100))) = hs100P := by
    have hle : Subgroup.closure ({(a0 : Equiv.Perm (Fin 100)), (b0 : Equiv.Perm (Fin 100))} :
        Set (Equiv.Perm (Fin 100))) ≤ hs100P := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases hx with rfl | hx
      · exact ha
      · rw [Set.mem_singleton_iff.mp hx]; exact hb
    apply Subgroup.eq_of_le_of_card_ge hle
    have h1 : Nat.card ↥EFiveA = 44352000 := by
      rw [Nat.card_congr eE.toEquiv]; exact CFSG.Sporadic.HS.card_HS
    rw [card_hs100P, ← Nat.card_congr e.toEquiv]
    exact le_of_eq h1.symm
  let ψ0 : ↥EFiveA ≃* ↥hs100P := (show ↥EFiveA ≃* _ from e).trans (MulEquiv.subgroupCongr hcl)
  have hψa : (ψ0 ⟨hsAFive, hsAFive_mem⟩ : Equiv.Perm (Fin 100)) = a0 := by
    have := he1
    simp only [ψ0, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply]
    exact congrArg Subtype.val this
  have hψb : (ψ0 ⟨hsBFive, hsBFive_mem⟩ : Equiv.Perm (Fin 100)) = b0 := by
    have := he2
    simp only [ψ0, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply]
    exact congrArg Subtype.val this
  let eE0 : ↥EFiveA ≃* NativeSporadic.HS := ψ0.trans hs100Equiv.symm
  have hq0 : orderOf q0B = 14 := CFSG.LeanEval.Ore.P5AOrd.orderOf_gTwoM_pow_five
  obtain ⟨Φ', hs, hk, hc⟩ := exists_C_to_hs100R_of_order14' sFiveA q0B EFiveA eE0
    orderOf_sFiveA EFiveA_le (by rw [card_centralizer_sFiveA]) hq0 q0B_mem_C
    ⟨hsAFive, hsAFive_mem, CFSG.LeanEval.Ore.P5ANc.gTwoM_pow_seven_not_commute_hsAFive⟩
  have hc' : ∀ (c : Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B)) (x y : ↥EFiveA),
      (y : NativeSporadic.B) = c * x * (c : NativeSporadic.B)⁻¹ →
        (ψ0 y : Equiv.Perm (Fin 100)) = (Φ' c : Equiv.Perm (Fin 100)) *
          (ψ0 x : Equiv.Perm (Fin 100)) * (Φ' c : Equiv.Perm (Fin 100))⁻¹ := by
    intro c x y h
    have := hc c x y h
    simpa [eE0] using this
  obtain ⟨-, -, -, -, hcent, -, hnormal, -, -, hidx, -⟩ :=
    CTUC_HS_McL_full_automorphism_permutation_models.1
  have hΦa : Φ' ⟨hsAFive, hsAFive_mem_C⟩ = a0 :=
    Subtype.ext ((phi_eq_psi sFiveA EFiveA EFiveA_le hs100R hs100P hs100P_le_R hcent ψ0 Φ' hc'
      ⟨hsAFive, hsAFive_mem⟩).trans hψa)
  have hΦb : Φ' ⟨hsBFive, hsBFive_mem_C⟩ = b0 :=
    Subtype.ext ((phi_eq_psi sFiveA EFiveA EFiveA_le hs100R hs100P hs100P_le_R hcent ψ0 Φ' hc'
      ⟨hsBFive, hsBFive_mem⟩).trans hψb)
  have hcoe : ∀ (K : Subgroup (Equiv.Perm (Fin 100))) (x y z : K) (w : List Letter),
      ((evalW x y z w : K) : Equiv.Perm (Fin 100)) = evalW (x : Equiv.Perm (Fin 100)) y z w :=
    fun K x y z w => by simpa using map_evalW K.subtype x y z w
  have hR1' : (u1 : Equiv.Perm (Fin 100)) * a0 * (u1 : Equiv.Perm (Fin 100))⁻¹ =
      evalW (a0 : Equiv.Perm (Fin 100)) b0 1 w1 := by
    have := congrArg Subtype.val hR1
    rw [hcoe] at this
    simpa using this
  have hR2' : (u1 : Equiv.Perm (Fin 100)) * b0 * (u1 : Equiv.Perm (Fin 100))⁻¹ =
      evalW (a0 : Equiv.Perm (Fin 100)) b0 1 w2 := by
    have := congrArg Subtype.val hR2
    rw [hcoe] at this
    simpa using this
  have hΦq : Φ' ⟨q0B, q0B_mem_C⟩ = u1 :=
    pin_q sFiveA EFiveA hs100R hs100P hs100P_le_R hcent ψ0 Φ' hc' hsAFive hsBFive hsAFive_mem
      hsBFive_mem rfl ⟨q0B, q0B_mem_C⟩ u1 a0 b0 hψa hψb w1 w2 hB1 hB2 hR1' hR2'
  obtain ⟨hm, ho, hcv⟩ := hs2cover_of_words sFiveA EFiveA orderOf_sFiveA EFiveA_le hs100R hs100P
    hs100P_le_R hidx hnormal hcent ψ0 Φ' hs hk hc' hsAFive hsBFive q0B hsAFive_mem_C
    hsBFive_mem_C q0B_mem_C a0 b0 u1 hΦa hΦb hΦq v hcert.1 hcert.2.1 hcert.2.2
  exact ⟨hm, ho, hcv⟩

end CFSG.LeanEval.Ore.P5A
