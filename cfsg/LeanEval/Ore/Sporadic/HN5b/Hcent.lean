module

public import LeanEval.Ore.Sporadic.HN5b.OFinal
public import LeanEval.Ore.Sporadic.HND.Inputs
public import LeanEval.Ore.Sporadic.HND.Comm13

/-!
# HN-5b: `HND.hcent_5b`, in the statement of `HND/Inputs2.lean`
-/

public section

namespace CFSG.LeanEval.Ore.HND

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls

theorem repW_nine : repW ⟨9, by norm_num⟩ = HN5b.rep5bw := by decide +kernel

theorem cTab_nine : cTab ⟨9, by norm_num⟩ = 500000 := by decide +kernel

theorem coe_jEquivP_letter (l : ℕ) : ((jEquivP (HN5b.letterJ l) : PH) : Equiv.Perm X) = Ore.HNFix.letter l := by
  rcases l with _ | _ | _ | _ | l
  · exact coe_jEquivP_aJ
  · simp [HN5b.letterJ, Ore.HNFix.letter, coe_jEquivP_aJ]
  · exact coe_jEquivP_bJ
  · simp [HN5b.letterJ, Ore.HNFix.letter, coe_jEquivP_bJ]
  · simp [HN5b.letterJ, Ore.HNFix.letter]

theorem wordPH_ev (w : List ℕ) : wordPH w = jEquivP (HN5b.ev w) := by
  apply Subtype.ext
  rw [coe_wordPH]
  unfold Ore.HNFix.wordPerm HN5b.ev
  induction w with
  | nil => simp
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Subgroup.coe_mul]
    rw [coe_jEquivP_letter, ih]

theorem card_cent_transport (g : JH) :
    Nat.card (Subgroup.centralizer ({jEquivP g} : Set PH)) = Nat.card (Subgroup.centralizer ({g} : Set JH)) := by
  refine Nat.card_congr (Equiv.subtypeEquiv jEquivP.symm.toEquiv (fun x => ?_))
  obtain ⟨y, rfl⟩ := jEquivP.surjective x
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, MulEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, MulEquiv.symm_apply_apply]
  rw [← map_mul, ← map_mul]
  exact jEquivP.injective.eq_iff

/-- **`HND.hcent_5b`**: `|C(5b)| ≤ c`, in the statement of `HND.Inputs
public import LeanEval.Ore.Sporadic.HND.Comm13.lean`. -/
theorem hcent_5b' : Nat.card (Subgroup.centralizer {repP ⟨9, by norm_num⟩}) ≤ cTab ⟨9, by norm_num⟩ := by
  rw [cTab_nine, repP, repW_nine, wordPH_ev, card_cent_transport]
  exact HN5b.cent_5b_JH

end CFSG.LeanEval.Ore.HND
