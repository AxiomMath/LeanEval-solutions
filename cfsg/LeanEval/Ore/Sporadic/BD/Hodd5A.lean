module

public import LeanEval.Ore.Sporadic.BD.P5AInputs
public import LeanEval.Ore.Sporadic.BD.Two
public import LeanEval.Ore.Sporadic.B.P5A.HS2WCert

/-!
# Baby Monster: `hodd5A` from `P5A.hodd5A_of_words2`

Same statement as `BD.hodd5A`, modulo the residual lemmas of `BD/P5AInputs.lean`.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Dickson.BMRows
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Monster.B.Pinned
  CFSG.LeanEval.Ore.P5A CFSG.RankThree.Native CFSG.HardMathSupport.Dickson.I271

private theorem two_B_root' {g : B} (k : ℕ) (h : IsConj (g ^ k) zB) : g ∈ commutatorSet B :=
  mem_commutatorSet_of_pow_conj hzB
    (fun g hg => Sporadic.B.Extra.hKB_all hrep ⟨g, hg⟩) k h

/-- P5A: covering at `sFiveA`, `C = 5 × HS:2` (same statement as `BD.hodd5A`). -/
theorem hodd5A_proved : ∀ g ∈ Subgroup.centralizer ({sFiveA} : Set B), sFiveA ∈ Subgroup.zpowers g →
    ¬ 3 ∣ orderOf g → g ∈ commutatorSet B := by
  obtain ⟨rW, hrW1, hrW2, hrW3, hrW4⟩ := hs100R_outer_cert_words
  have key : ∀ (x y z : Equiv.Perm (Fin 100)) (hx : x ∈ hs100R) (hy : y ∈ hs100R)
      (hz : z ∈ hs100R) (w : List Letter),
      ((evalW (⟨x, hx⟩ : hs100R) ⟨y, hy⟩ ⟨z, hz⟩ w : hs100R) : Equiv.Perm (Fin 100)) =
        evalW x y z w := fun x y z hx hy hz w => by
    simpa using map_evalW hs100R.subtype ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ w
  have hA := hs100P_le_R hs100A_mem_P
  have hB := hs100P_le_R hs100B_mem_P
  have h1 : (⟨u1, u1_outer.1⟩ : hs100R) * ⟨hs100A, hA⟩ * ⟨u1, u1_outer.1⟩⁻¹ =
      evalW (⟨hs100A, hA⟩ : hs100R) ⟨hs100B, hB⟩ 1 w1Letters :=
    Subtype.ext (by
      have e := u1_conj_A
      rw [← key hs100A hs100B 1 hA hB (one_mem _)] at e; exact e)
  have h2 : (⟨u1, u1_outer.1⟩ : hs100R) * ⟨hs100B, hB⟩ * ⟨u1, u1_outer.1⟩⁻¹ =
      evalW (⟨hs100A, hA⟩ : hs100R) ⟨hs100B, hB⟩ 1 w2Letters :=
    Subtype.ext (by
      have e := u1_conj_B
      rw [← key hs100A hs100B 1 hA hB (one_mem _)] at e; exact e)
  exact hodd5A_of_words2
    (⟨hs100A, hs100P_le_R hs100A_mem_P⟩ : hs100R) ⟨hs100B, hs100P_le_R hs100B_mem_P⟩
    ⟨u1, u1_outer.1⟩ hs100_relators hs100A_ne_one hs100A_mem_P hs100B_mem_P
    w1Letters w2Letters q0B_conj_hsAFive q0B_conj_hsBFive h1 h2
    rW ⟨hrW2, hrW3, hrW4⟩ (fun k => vWords.getD k [])
    (fun k => ⟨1, by
      apply Subtype.ext
      rw [one_mul, inv_one, mul_one, key hs100A hs100B u1 hA hB u1_outer.1, hrW1]⟩)
    zB (fun g ⟨k, hk⟩ => two_B_root' k hk) P5A_outer_wit2_vWords

end CFSG.LeanEval.Ore.BD
