module

public import CFSG.YGroups.Y443.Native.EdgeNoncomm
public import CFSG.Milestones.FAM_M_simplicity
public import Mathlib.Tactic.Group

/-!
# Words for the Monster: pair lists in the Y443 letters

An element of `MonsterY443Derived` (≅ `Carrier .M`) is written as a list of letter pairs
`(a, b)` (`a, b < 12`), standing for `∏ y443T a * y443T b`. Its image under `fM` is the corpus
dense word `pairsWord ps`, so identities between such elements reduce to `wordLin` identities,
which the corpus kernel evaluator (`Certificates/Kernel/KDense`) certifies.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.MWord

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Generated CFSG.YGroups CFSG.YGroups.Y443
  CFSG.YGroups.Y443.EdgeNoncomm CFSG.Open CFSG.Monster.Griess

attribute [local instance] commutatorElement

/-- the element of `MonsterY443Derived` given by a list of letter pairs -/
@[expose] noncomputable def mElt (ps : List (ℕ × ℕ)) : MonsterY443Derived :=
  (ps.map fun p => y443T (y443GenOfLetter p.1) * y443T (y443GenOfLetter p.2)).prod

/-- inverse pair list -/
@[expose] def pinv (ps : List (ℕ × ℕ)) : List (ℕ × ℕ) := (ps.map Prod.swap).reverse

/-- pair list of the commutator `⁅mElt a, mElt b⁆` -/
@[expose] def pcomm (a b : List (ℕ × ℕ)) : List (ℕ × ℕ) := a ++ b ++ pinv a ++ pinv b

theorem mElt_nil : mElt [] = 1 := rfl

theorem mElt_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    mElt (p :: ps) = y443T (y443GenOfLetter p.1) * y443T (y443GenOfLetter p.2) * mElt ps := by
  simp [mElt]

theorem mElt_append (ps qs : List (ℕ × ℕ)) : mElt (ps ++ qs) = mElt ps * mElt qs := by
  simp [mElt]

theorem pair_inv (s r : MonsterY443Gen) : (y443T s * y443T r)⁻¹ = y443T r * y443T s := by
  rw [y443T_mul_eq, y443T_mul_eq, mul_inv_rev, inv_inv]

theorem mElt_pinv (ps : List (ℕ × ℕ)) : mElt (pinv ps) = (mElt ps)⁻¹ := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [pinv, List.map_cons, List.reverse_cons, ← pinv, mElt_append, ih, mElt_cons, mElt_cons,
      mElt_nil, mul_one, mul_inv_rev, pair_inv]
    rfl

theorem comm_mElt (a b : List (ℕ × ℕ)) : ⁅mElt a, mElt b⁆ = mElt (pcomm a b) := by
  rw [commutatorElement_def, pcomm, mElt_append, mElt_append, mElt_append, mElt_pinv, mElt_pinv]

theorem fM_mElt (ps : List (ℕ × ℕ)) : fM (mElt ps) = pairsProd ps := by
  rw [mElt, map_list_prod, List.map_map, pairsProd]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  show fM (y443T (y443GenOfLetter p.1) * y443T (y443GenOfLetter p.2)) =
    (agS (y443GenOfLetter p.1))⁻¹ * agS (y443GenOfLetter p.2)
  rw [y443T_mul_eq, map_mul, map_inv, fM_axS, fM_axS]

theorem fM_injective : Function.Injective fM := by
  haveI := CFSG.Milestones.fam_m_simplicity
  rcases (fM.normal_ker).eq_bot_or_eq_top with h | h
  · exact (MonoidHom.ker_eq_bot_iff fM).1 h
  · exact absurd h fM_ker_ne_top

/-- letters are in range -/
@[expose] def PairsOK (ps : List (ℕ × ℕ)) : Prop := ∀ p ∈ ps, p.1 < 12 ∧ p.2 < 12

instance (ps : List (ℕ × ℕ)) : Decidable (PairsOK ps) :=
  inferInstanceAs (Decidable (∀ p ∈ ps, p.1 < 12 ∧ p.2 < 12))

theorem coe_fM_mElt {ps : List (ℕ × ℕ)} (h : PairsOK ps) :
    ((fM (mElt ps) : Gmat) : SpaceB ≃ₗ[ℚ] SpaceB) = wordLin (pairsWord ps) := by
  rw [fM_mElt]; exact coe_pairsProd h

/-- an identity of dense words gives an identity in `MonsterY443Derived` -/
theorem mElt_eq_of_wordLin {ps qs : List (ℕ × ℕ)} (hp : PairsOK ps) (hq : PairsOK qs)
    (h : wordLin (pairsWord ps) = wordLin (pairsWord qs)) : mElt ps = mElt qs := by
  apply fM_injective
  apply Subtype.ext
  rw [coe_fM_mElt hp, coe_fM_mElt hq, h]

/-- commutator witness from a dense word identity -/
theorem mElt_mem_commutatorSet {a b g : List (ℕ × ℕ)} (hab : PairsOK (pcomm a b))
    (hg : PairsOK g) (h : wordLin (pairsWord (pcomm a b)) = wordLin (pairsWord g)) :
    mElt g ∈ commutatorSet MonsterY443Derived := by
  rw [← mElt_eq_of_wordLin hab hg h, ← comm_mElt]
  exact ⟨mElt a, mElt b, rfl⟩

/-- commutator witness for dense words: `wx, wy` with inverse words `wxi, wyi`
(as produced by `tools/mm_drive.comm_spec`) -/
theorem wordLin_mem_commutatorSet {wx wy wxi wyi wg : List Native.Gen}
    (hx : wordLin (wx ++ wxi) = 1) (hy : wordLin (wy ++ wyi) = 1)
    (h : wordLin (wx ++ wy ++ wxi ++ wyi) = wordLin wg) :
    (⟨wordLin wg, wordLin_mem_Gmat wg⟩ : Gmat) ∈ commutatorSet Gmat := by
  have ex : wordLin wxi = (wordLin wx)⁻¹ := by
    rw [wordLin_append] at hx; exact eq_inv_of_mul_eq_one_left hx
  have ey : wordLin wyi = (wordLin wy)⁻¹ := by
    rw [wordLin_append] at hy; exact eq_inv_of_mul_eq_one_left hy
  refine ⟨⟨(wordLin wyi), wordLin_mem_Gmat _⟩, ⟨wordLin wxi, wordLin_mem_Gmat _⟩, ?_⟩
  apply Subtype.ext
  simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
  rw [← h, wordLin_append, wordLin_append, wordLin_append, ex, ey]
  group

end CFSG.LeanEval.Ore.MWord
