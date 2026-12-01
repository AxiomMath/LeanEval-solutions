module

public import LeanEval.Ore.Sporadic.HNW.WitA
public import LeanEval.Ore.Sporadic.HND.Inputs

/-!
# HN: commutator witnesses (HN-W, `HNW/WitA`) transferred to the permutation model

`hnwA_*` says `evalWord abg w ∈ commutatorSet JH` for the representative words of 13 of the 27
fixed-point-free classes.  Here `w` is translated to the `ℕ`-letters of `repW` (`1 ↦ 0 = a0`, `2 ↦ 2 = a1`,
`-2 ↦ 3 = a1⁻¹`) and sent through `jEquivP : JH ≃* PH`.
-/

public section

namespace CFSG.LeanEval.Ore.HND

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore.HNCls Ore.HNFix
open CFSG.LeanEval.Ore.HNW

set_option maxRecDepth 100000

/-- integer letters of `evalWord` to the `ℕ`-letters of `wordPerm` -/
@[expose] def toNatL (l : ℤ) : ℕ := if l = 1 then 0 else if l = 2 then 2 else 3

theorem coe_jEquivP_aJ : ((jEquivP aJ : PH) : Equiv.Perm X) = a0 :=
  Equiv.ext fun i => Fin.ext (by rw [jEquivP_apply, aJ_smul, a0_apply])

theorem coe_jEquivP_bJ : ((jEquivP bJ : PH) : Equiv.Perm X) = a1 :=
  Equiv.ext fun i => Fin.ext (by rw [jEquivP_apply, bJ_smul, a1_apply])

theorem coe_jEquivP_evalWord (w : List ℤ) (hw : ∀ l ∈ w, l = 1 ∨ l = 2 ∨ l = -2) :
    ((jEquivP (evalWord CFSG.LeanEval.Ore.HNData.abg w) : PH) : Equiv.Perm X)
      = wordPerm (w.map toNatL) := by
  induction w with
  | nil => simp [evalWord, wordPerm]
  | cons l w ih =>
    have ih' := ih fun l' h => hw l' (List.mem_cons_of_mem _ h)
    have hcons : ∀ (n : ℕ) (v : List ℕ), wordPerm (n :: v) = letter n * wordPerm v := by
      intro n v; unfold wordPerm; rw [List.map_cons, List.prod_cons]
    have hl : ((jEquivP (letterVal CFSG.LeanEval.Ore.HNData.abg l) : PH) : Equiv.Perm X)
        = letter (toNatL l) := by
      rcases hw l (List.mem_cons_self ..) with rfl | rfl | rfl
      · simp [letterVal, toNatL, letter, CFSG.LeanEval.Ore.HNData.abg, coe_jEquivP_aJ]
      · simp [letterVal, toNatL, letter, CFSG.LeanEval.Ore.HNData.abg, coe_jEquivP_bJ]
      · simp [letterVal, toNatL, letter, CFSG.LeanEval.Ore.HNData.abg, coe_jEquivP_bJ]
    rw [evalWord_cons, map_mul, Subgroup.coe_mul, ih', List.map_cons, hcons, hl]

theorem comm_of_wit {w : List ℤ} (hw : ∀ l ∈ w, l = 1 ∨ l = 2 ∨ l = -2) {i : Fin 54}
    (h : w.map toNatL = repW i)
    (hc : evalWord CFSG.LeanEval.Ore.HNData.abg w ∈ commutatorSet JH) : repP i ∈ commutatorSet PH := by
  obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 hc
  refine mem_commutatorSet_iff.2 ⟨jEquivP a, jEquivP b, ?_⟩
  rw [← map_commutatorElement, hab]
  apply Subtype.ext
  rw [coe_jEquivP_evalWord w hw, h]
  rfl

theorem comm_4c : repP ⟨7, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_4c

theorem comm_10c : repP ⟨22, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_10c

theorem comm_10d : repP ⟨23, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_10d

theorem comm_10e : repP ⟨24, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_10e

theorem comm_10g : repP ⟨26, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_10g

theorem comm_10h : repP ⟨27, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_10h

theorem comm_12c : repP ⟨31, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_12c

theorem comm_20a : repP ⟨38, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_20a

theorem comm_20b : repP ⟨39, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_20b

theorem comm_20d : repP ⟨41, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, 2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_20d

theorem comm_20e : repP ⟨42, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_20e

theorem comm_30b : repP ⟨48, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_30b

theorem comm_30c : repP ⟨49, by norm_num⟩ ∈ commutatorSet PH :=
  comm_of_wit (w := [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1]) (by decide) (by decide +kernel) hnwA_30c

end CFSG.LeanEval.Ore.HND
