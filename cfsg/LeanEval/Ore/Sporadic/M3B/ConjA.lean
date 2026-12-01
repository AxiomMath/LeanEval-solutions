module

public import LeanEval.Ore.Sporadic.M3B.ConjW
public import LeanEval.Ore.Sporadic.M3B.IdA.Main
public import LeanEval.Ore.Sporadic.M3B.FixDataA
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterTwoA

/-!
# M3B: an element `aH0 ∈ H0` of order 5, inverted by the 2A involution `uH0`

`aH0 = tbb₂⁻¹ uH0 tbb₂ uH0`, a product of the two involutions `uH0` and `tbb₂⁻¹ uH0 tbb₂`, so inverted
by `uH0`.  `ρ aH0 = aMat` has a 4-dimensional fixed space (it lies over `5B_Suz`).  It is in `5A` of
`M` as soon as `uH0` is a `2A` involution (`InvertedByTwoA`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.YGroups.Y443 CFSG.Monster.AxisCount CFSG.Monster.Generated
  CFSG.Monster.B.Pinned CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Open
  CFSG.Applications.LeanEval.Ore.Sporadic.M3B

/-- `aH0 = tbb₂⁻¹ * uH0 * tbb₂ * uH0` -/
@[expose] noncomputable def aH0 : Gmat := tbb₂⁻¹ * uH0 * tbb₂ * uH0

theorem tbb₂_comm : tbb₂⁻¹ * tbw * tbb₂ = tbw := by
  have h : tbb₂⁻¹ * tbw * tbb₂ = tbw ^ 1 := isAct_b₂.2
  rwa [pow_one] at h

theorem tbb₂_memH0 : tbb₂ ∈ tbL ⊓ Subgroup.centralizer ({tbw} : Set Gmat) := by
  refine Subgroup.mem_inf.2 ⟨tbb₂_mem, ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  subst hh
  calc tbw * tbb₂ = tbb₂ * (tbb₂⁻¹ * tbw * tbb₂) := by group
    _ = tbb₂ * tbw := by rw [tbb₂_comm]

theorem aH0_mem (hB : Bridge) : aH0 ∈ tbL ⊓ Subgroup.centralizer ({tbw} : Set Gmat) := by
  have hu := uH0_mem hB
  have hb := tbb₂_memH0
  set S := tbL ⊓ Subgroup.centralizer ({tbw} : Set Gmat)
  exact S.mul_mem (S.mul_mem (S.mul_mem (S.inv_mem hb) hu) hb) hu

theorem gw_uN : gw uN = uH0 := by
  show gw (zN ++ wN) = wH0 * zH0
  rw [gw_append]; rfl

theorem gw_b2N (hB : Bridge) : gw b2N = tbb₂ := by
  rw [← hB.b2]; rfl

theorem gw_bi2N (hB : Bridge) : gw bi2N = tbb₂⁻¹ := by
  have h : wordLin (b2N ++ bi2N) = wordLin [] := (IdA.conja_eq).1
  have h' : gw (b2N ++ bi2N) = gw [] := Subtype.ext h
  rw [gw_append, gw_nil, gw_b2N hB] at h'
  exact eq_inv_of_mul_eq_one_left h'

/-- the word `aWord` evaluates to `aH0` (`gw` reverses products) -/
theorem gw_aWord (hB : Bridge) : gw aWord = aH0 := by
  simp only [aWord, gw_append, gw_uN, gw_b2N hB, gw_bi2N hB, aH0, mul_assoc]

theorem aH0_pow_five (hB : Bridge) : aH0 ^ 5 = 1 := by
  have h : wordLin (powL 5 aWord) = wordLin [] := (IdA.conja_eq).2
  have h' : gw (powL 5 aWord) = gw [] := Subtype.ext h
  rwa [tb_gw_powL, gw_aWord hB, gw_nil] at h'

theorem actMat_aH0 (hB : Bridge) : CommData.actMat 3 tbq tbw tbM aH0 = aMat := by
  have hb : tbb₂ ∈ tbL := tbb₂_mem
  have hu : uH0 ∈ tbL := (uH0_mem hB).1
  have hbi : CommData.actMat 3 tbq tbw tbM tbb₂⁻¹ = tbYMat ^ 65 :=
    actMat_inv' hb (by rw [actMat_b₂]; exact tbYMat_pow65)
  rw [aH0, actMat_mul' (tbL.mul_mem (tbL.mul_mem (tbL.inv_mem hb) hu) hb) hu,
    actMat_mul' (tbL.mul_mem (tbL.inv_mem hb) hu) hb, actMat_mul' (tbL.inv_mem hb) hu, hbi,
    actMat_uH0 hB, actMat_b₂]
  simp [aMat]

theorem aH0_ne_one (hB : Bridge) : aH0 ≠ 1 := by
  intro h
  have := actMat_aH0 hB
  rw [h, tbCommData.actMat_one] at this
  exact aMat_ne_one this.symm

theorem orderOf_aH0 (hB : Bridge) : orderOf aH0 = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime (aH0_pow_five hB) (aH0_ne_one hB)

theorem uH0_inv : uH0⁻¹ = uH0 := inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact uH0_sq)

theorem uH0_conj_aH0 : uH0 * aH0 * uH0⁻¹ = aH0⁻¹ := by
  have hsq : uH0 * uH0 = 1 := by rw [← pow_two]; exact uH0_sq
  simp only [aH0, mul_inv_rev, inv_inv, uH0_inv, mul_assoc, hsq, mul_one]

/-- `aH0` is inverted by the involution `uH0`; it is `InvertedByTwoA` once `uH0` is a `2A` involution -/
theorem aH0_invertedByTwoA (hB : Bridge) (h2A : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) =
    2 * monsterBabyOrder) : InvertedByTwoA aH0 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨uH0, orderOf_eq_prime uH0_sq (uH0_ne_one hB), h2A, uH0_conj_aH0⟩

theorem fixdim_aH0 (hB : Bridge) :
    Module.finrank (ZMod 3) (LinearMap.ker (Matrix.toLin'
      (CommData.actMat 3 tbq tbw tbM aH0 - 1 : Matrix (Fin 12) (Fin 12) (ZMod 3)))) = 4 := by
  rw [actMat_aH0 hB]; exact fixdim_a

end CFSG.LeanEval.Ore.M3B
