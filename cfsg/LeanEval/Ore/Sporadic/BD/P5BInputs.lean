module

public import LeanEval.Ore.Sporadic.B5B.Link
public import LeanEval.Ore.Sporadic.B5B.WitAll
public import LeanEval.Ore.Sporadic.BD.B5B.Case25
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.No7Vpp
public import LeanEval.Ore.Sporadic.MLoc.C5B.Instance
public import LeanEval.Ore.Sporadic.B.Five.T5
public import LeanEval.Ore.Sporadic.BD.P5B.No25A
public import LeanEval.Ore.Sporadic.BD.P5B.No25B

/-!
# Baby Monster: the sorried residual inputs of `hodd5B` (5B covering)

Three facts remain: the `Gmat`-level commutator `Witness`, the `7`-freeness of `C(gz) ⊓ C(v″)` and
`NoOrderFifty B`.  Everything else of `hodd5B` is proved (`BD/Hodd5B.lean`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.P5B

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
open CFSG.LeanEval.Ore.M.C5B CFSG.LeanEval.Ore.M.C5B.Gmat CFSG.LeanEval.Ore.M.L5B
open CFSG.LeanEval.Ore.M.C5B.B5B
open CFSG.Monster.AxisCount CFSG.AGLEmbedding.Norton.MON5_7 CFSG.LeanEval.Ore.M.NonReal CFSG.Monster.Tri
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.Blueprint CFSG.Monster.B
  CFSG.LeanEval.Ore.BM
open CFSG.Monster.B.Pinned (zFive)

/-- **Witness** (`B5B/Defs.lean`): for every `1 ≤ k < 13`, `1 ≤ j < 5`, commuting-with-`v″ = gw c5_vpp`
elements `α, β` of `Gmat` with `⁅α,β⁆ = gz^j · repGm k` or `gz^j · repGm k · v″`.  Math route: finite
computation in `Gmat` (the Monster-type group of `C5B`) — 12·4 explicit pairs, found by random search
inside `C(v″)` (cf. `numerics/b5b-wit/CoverData.lean`), checked by a kernel-checkable permutation
certificate.  Subtask: regenerate the cover data (generator lost). -/
theorem witness_proved : Witness := witness_of_parts

/-- `7 ∤ |C(gz) ⊓ C(v″)|`, `v″ = gw c5_vpp`.  Proof (`MLoc/C5B/J/No7Vpp.lean`): `C(gz) = ⟨a,b⟩·Q` acts on
`Q/Z = 𝔽₅⁶`; an element of order `7` commuting with `v″` acts by a matrix of order dividing `7` commuting with
the matrix of `v″` (an involution `≠ ±1`), hence trivially (`7 ∣ 5⁶-1` only), so lies in the `5`-group `Q`. -/
theorem hnot7_Cvpp :
    ¬ 7 ∣ Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw Id.c5_vpp} : Set Gmat)) := by
  haveI : Finite Gmat := CFSG.LeanEval.Ore.M.C5B.finite_Gmat'
  exact CFSG.LeanEval.Ore.M.C5B.Gmat.not_seven_dvd_inf_gz_vpp
    CFSG.LeanEval.Ore.M.C5B.Gmat.card_centralizer_gz CFSG.LeanEval.Ore.M.C5B.Gmat.card_inf_gz_gw

/-- No element of order `25` of `B` centralises a `5A` element `sFiveA` (`C_B(sFiveA) = 5 × HS:2` has index-2
subgroup `⟨sFiveA⟩ × HS` and `HS` has no element of order `25`). -/
theorem no25_centralizer_sFiveA :
    ∀ w ∈ Subgroup.centralizer ({sFiveA} : Set CFSG.Blueprint.NativeSporadic.B), orderOf w ≠ 25 :=
  no25_centralizer_sFiveA'

/-- No involution of `B` commutes with an element `w` of order `25` lying in `C_B(zFive)`
(`C_B(zFive) = 5^{1+4}.2^{1+4}.A5`: an element of order 25 maps onto an element of order 5 of `A5`,
whose centraliser in `2^{1+4}` is the centre, acting as inversion on `5^{1+4}/Z`). -/
theorem no_involution_centralizes_25_zFive
    (w : CFSG.Blueprint.NativeSporadic.B) (hw : w ∈ Subgroup.centralizer ({zFive} : Set _))
    (hw25 : orderOf w = 25) (t : CFSG.Blueprint.NativeSporadic.B) (ht : orderOf t = 2)
    (hc : Commute t w) : False :=
  no_involution_centralizes_25_zFive' no25_centralizer_sFiveA w hw hw25 t ht hc

open CFSG.LeanEval.Ore.BFive CFSG.Blueprint.NativeSporadic in
/-- **`NoOrderFifty B`**: the Baby Monster has no element of order `50`.  An order-`50` element `y` gives
`w = y²` of order `25`, `t = y^25` an involution commuting with `w`, and `u = y^10 = w^5` of order `5`,
conjugate to `zFive^c` or `sFiveA^c` (`hT_5`); both cases are excluded by the sub-lemmas above. -/
theorem noOrderFifty_B : CFSG.LeanEval.Ore.B5B.NoOrderFifty CFSG.Blueprint.NativeSporadic.B := by
  intro y hy
  have hu5 : orderOf (y ^ 10) = 5 := by
    rw [orderOf_pow_of_dvd (by norm_num) (by rw [hy]; norm_num), hy]
  obtain ⟨s, ⟨c, hc, hs⟩, hconj⟩ := hT_5 _ hu5
  obtain ⟨g, hg⟩ := isConj_iff.1 hconj
  set y' : B := g⁻¹ * y * g with hy'
  have hy'o : orderOf y' = 50 := by
    have : y' = (MulAut.conj g⁻¹) y := by simp [hy', MulAut.conj_apply]
    rw [this, MulEquiv.orderOf_eq, hy]
  have hy'10 : y' ^ 10 = s := by
    have : y' ^ 10 = g⁻¹ * y ^ 10 * g⁻¹⁻¹ := by rw [hy', ← conj_pow]; simp
    rw [this, ← hg]; group
  clear_value y'
  have hw : orderOf (y' ^ 2) = 25 := by
    rw [orderOf_pow_of_dvd (by norm_num) (by rw [hy'o]; norm_num), hy'o]
  have ht : orderOf (y' ^ 25) = 2 := by
    rw [orderOf_pow_of_dvd (by norm_num) (by rw [hy'o]; norm_num), hy'o]
  have hcomm : Commute (y' ^ 2) s := by rw [← hy'10]; exact Commute.pow_pow_self y' 2 10
  rcases hs with hs | hs
  · subst hs
    have h5 : zFive ^ 5 = 1 := by
      rw [← (CFSG.RankThree.Native.bFiveRel).orderOf_z]; exact pow_orderOf_eq_one _
    have hmem : y' ^ 2 ∈ Subgroup.centralizer ({zFive ^ c} : Set B) :=
      Subgroup.mem_centralizer_iff.2 fun h hh => by
        rw [Set.mem_singleton_iff.1 hh]; exact hcomm.symm.eq
    rw [centralizer_pow_eq_of_coprime_five h5
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hc).symm] at hmem
    exact no_involution_centralizes_25_zFive _ hmem hw _ ht (Commute.pow_pow_self y' 25 2)
  · subst hs
    have h5 : sFiveA ^ 5 = 1 := by
      rw [← orderOf_sFiveA]; exact pow_orderOf_eq_one _
    have hmem : y' ^ 2 ∈ Subgroup.centralizer ({sFiveA ^ c} : Set B) :=
      Subgroup.mem_centralizer_iff.2 fun h hh => by
        rw [Set.mem_singleton_iff.1 hh]; exact hcomm.symm.eq
    rw [centralizer_pow_eq_of_coprime_five h5
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hc).symm] at hmem
    exact no25_centralizer_sFiveA _ hmem hw

end CFSG.LeanEval.Ore.BD.P5B
