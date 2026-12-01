module

public import Certificates.Kernel.Sporadic.Co3.C
public import CFSG.Certificates.Kernel.Spor.RawOrbHead
public import CFSG.Sporadic.Schreier.Co3Order
public import LeanEval.Ore.Sporadic.Cert
public import LeanEval.Ore.Sporadic.Co3.Search

/-!
# Co3: packed codes of the generators and of words

The four letters `0,1,2,3` are `g0, g0⁻¹, g1, g1⁻¹` (`g_k = co3GenPerm k`); `gen9` are their packed
codes taken from the corpus's `Co3C.S`, `Co3C.SI`.
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

open CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb CFSG.KC.Enum CFSG.Sporadic.Schreier.Co3
  CFSG.LeanEval.Ore.Sporadic CertificateChecks.KernelSpor.Co3C

theorem prep_gen (j : Nat) (hj : j < 14) :
    PRep 276 9 (S j) (co3StrongPerm j) ∧ PRep 276 9 (SI j) (co3StrongPerm j)⁻¹ :=
  prep_PS binds perm hj

/-- The four letters `g0, g0⁻¹, g1, g1⁻¹`. -/
@[expose] noncomputable def lt (k : Nat) : Equiv.Perm (Fin 276) :=
  match k with
  | 0 => co3GenPerm 0
  | 1 => (co3GenPerm 0)⁻¹
  | 2 => co3GenPerm 1
  | _ => (co3GenPerm 1)⁻¹

theorem lt_mem (k : Nat) : lt k ∈ co3P := by
  have h0 := co3GenPerm_mem 0 (by norm_num)
  have h1 := co3GenPerm_mem 1 (by norm_num)
  unfold lt
  split
  · exact h0
  · exact inv_mem h0
  · exact h1
  · exact inv_mem h1

/-- Packed codes of the four letters. -/
@[expose] noncomputable def gen9 (k : Nat) : Nat :=
  match k with
  | 0 => S 0
  | 1 => SI 0
  | 2 => S 1
  | _ => SI 1

theorem gen9_pr (k : Nat) : PR (gen9 k) (lt k) := by
  have h0 := prep_gen 0 (by norm_num)
  have h1 := prep_gen 1 (by norm_num)
  unfold gen9 lt
  split
  · exact h0.1
  · exact h0.2
  · exact h1.1
  · exact h1.2

/-- Packed code of the word `w` (left to right). -/
@[expose] noncomputable def ev9 (w : List Nat) : Nat :=
  w.foldl (fun acc k => mc acc (gen9 (k % 4))) idC

theorem ev9_pr (w : List Nat) : PR (ev9 w) (ev lt w) := by
  unfold ev9 ev
  suffices h : ∀ (w : List Nat) (a : Nat) (A : Equiv.Perm (Fin 276)), PR a A →
      PR (w.foldl (fun acc k => mc acc (gen9 (k % 4))) a) (w.foldl (fun acc k => acc * lt (k % 4)) A) by
    exact h w idC 1 idC_pr
  intro w
  induction w with
  | nil => intro a A h; exact h
  | cons k w ih => intro a A h; exact ih _ _ (mc_pr h (gen9_pr _))

end CFSG.LeanEval.Ore.Co3S
