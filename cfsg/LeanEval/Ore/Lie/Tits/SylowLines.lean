module

public import LeanEval.Ore.Lie.Tits.FinSub
public import Certificates.Kernel.SporSch.Tits.Syl8117
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Tits group: fixed-line checker

`line_all`: if the Boolean check `lineChk k W c` succeeds, every nontrivial element of the
subgroup given by the table has exactly `c` fixed lines.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Tits.Sylow

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KS.SporSch
open CFSG.Sporadic.Schreier.Tits CFSG.Monster.B.Co2.Native CFSG.Certificates.Native
open CertificateChecks.KernelSpor CertificateChecks.KernelSporSch
open CertificateChecks.KernelSporSch.TitsSyl CFSG.KC.PkPow

/-- every nontrivial index has exactly `c` fixed lines. -/
@[expose] noncomputable def lineChk (k : Nat) (W : List (List Int)) (c : Nat) : Bool :=
  allN k (fun i => Bool.rec (motive := fun _ => Bool)
    (bAnd(lettersK (nat_lit 13) (nthW W i), Nat.beq (nfix 2925 12 (wS (nthW W i))) c)) true
    (Nat.beq i 0))

theorem line_all {k : Nat} {W : List (List Int)} {c : Nat} (h : lineChk k W c = true) :
    ∀ i < k, i ≠ 0 → Nat.card {l : Fin 2925 //
      titsDLineAct ⟨wordIn 13 titsT (nthW W i), wordIn_titsT_mem_titsD _⟩ l = l} = c := by
  intro i hi hi0
  have := allN_spec h i hi
  have hb : Nat.beq i 0 = false := by
    cases hh : Nat.beq i 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hh) hi0
  rw [hb] at this
  obtain ⟨hl, hn⟩ := (bAnd_iff _ _).1 this
  rw [titsDLineAct_word, Nat.card_eq_fintype_card, card_fix_nfix (repS hl)]
  exact Nat.eq_of_beq_eq_true hn

end CFSG.LeanEval.Ore.Tits.Sylow
