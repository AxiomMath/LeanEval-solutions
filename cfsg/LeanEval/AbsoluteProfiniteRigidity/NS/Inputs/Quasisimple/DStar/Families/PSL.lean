module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.SL2.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeA.Leaf
import CFSG.Adapters.ProjectiveSpecialLinear

/-!
# `δ*`: the leaf for the tag `PSL` (node `qs-dstar-asm`)

`PSL₂(K)` (`|K| ≥ 5`, `≠ 9`) from `DStarSL2.dstarLeaf_sl2` and `PSL_n(K)`, `n ≥ 3` from
`DStar.TypeA.typeA_leaf`; the finitely many remaining groups have order at most `4^9 = 2^18`.
-/

public section

namespace NikolovSegal.Quasisimple.DStarFam

universe u

open Subgroup NikolovSegal.KeyThm Matrix
open scoped MatrixGroups commutatorElement

/-- `|PSL_n(K)| ≤ |K|^(n²)`. -/
theorem card_psl_le (n : ℕ) (K : Type) [Field K] [Finite K] :
    Nat.card PSL(n, K) ≤ Nat.card K ^ (n * n) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have h1 : Nat.card PSL(n, K) ≤ Nat.card (SpecialLinearGroup (Fin n) K) :=
    Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)
  have h2 : Nat.card (SpecialLinearGroup (Fin n) K) ≤ Nat.card (Matrix (Fin n) (Fin n) K) :=
    Nat.card_le_card_of_injective (fun g => (g : Matrix (Fin n) (Fin n) K)) Subtype.val_injective
  refine h1.trans (h2.trans_eq ?_)
  simp [Nat.card_eq_fintype_card, Matrix, Fintype.card_fun, ← pow_mul, mul_comm]

theorem tagLeaf_PSL : TagLeaf.{u} .PSL := by
  refine ⟨1, 2 ^ 18, fun X _ n p f hm S _ _ hq e hN => ?_⟩
  obtain ⟨hp, hf, hn2, -, -⟩ := hm.1
  obtain ⟨-, hcl | ⟨h0, -⟩⟩ := hm
  swap
  · omega
  obtain ⟨-, K, _, _, hK, ⟨eX⟩⟩ := hcl
  have eXP : X ≃* PSL(n, K) :=
    eX.trans (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj n K).symm
  have e' : S ⧸ center S ≃* PSL(n, K) := e.trans eXP
  rw [Nat.card_congr eXP.toEquiv] at hN
  have hbig := card_psl_le n K
  haveI : Fintype K := Fintype.ofFinite K
  have hK2 : 2 ≤ Nat.card K := Finite.one_lt_card
  have hcardK : Fintype.card K = Nat.card K := (Nat.card_eq_fintype_card).symm
  by_cases hn : n = 2
  · subst hn
    by_cases hsmall : Nat.card K < 5 ∨ Nat.card K = 9
    · exfalso
      have h9 : Nat.card K ≤ 9 := by omega
      have : Nat.card K ^ (2 * 2) ≤ 9 ^ (2 * 2) := Nat.pow_le_pow_left h9 _
      omega
    · push Not at hsmall
      exact DStarSL2.dstarLeaf_sl2 hq (by omega) (by omega) e'
  · have hn3 : 3 ≤ n := by omega
    by_cases hr : DStar.TypeA.GoodRange n K
    · haveI : Group.IsPerfect S := ⟨hq.1⟩
      obtain ⟨a, b, h1, h2⟩ := DStar.TypeA.typeA_leaf hr (inferInstance) e'
      exact centralCommGen_one_of_zpowers h1 h2
    · exfalso
      unfold DStar.TypeA.GoodRange at hr
      push Not at hr
      obtain ⟨h5, h6⟩ := hr
      have hn4 : n ≤ 4 := by omega
      have hKle : Nat.card K ^ (n * n) ≤ 2 ^ 18 := by
        rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl
        · have : Nat.card K ≤ 4 := by
            by_contra hc
            have := h6 hn3 (by omega)
            omega
          calc Nat.card K ^ (3 * 3) ≤ 4 ^ (3 * 3) := Nat.pow_le_pow_left this _
            _ = 2 ^ 18 := by norm_num
        · have : Nat.card K ≤ 2 := by
            by_contra hc
            have := h6 hn3 (by omega)
            omega
          calc Nat.card K ^ (4 * 4) ≤ 2 ^ (4 * 4) := Nat.pow_le_pow_left this _
            _ ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega

end NikolovSegal.Quasisimple.DStarFam
