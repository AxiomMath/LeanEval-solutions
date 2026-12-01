module

public import CFSG.ClassicalInvolution.SmallCases.Sporadic.J3
public import LeanEval.Ore.Sporadic.J3.Main

/-!
# J3: every element of the permutation model `P3` is a commutator

`P3 = CFSG.ClassicalInvolution.J3Groups.P ≤ Perm (Fin 20520)`, `|P3| = 50232960`
(`J3Proof.card_P3`).  The proof is a class-partition certificate (`J3/Main.lean`): 20 non-identity
classes, each represented by an explicit commutator `⁅t_{k₁} s_{j₁}, t_{k₂} s_{j₂}⁆` (elements of the
corpus two-level chain `P = ⋃ t_k s_j`), with *exact* kernel-checked centraliser orders from the
regular-pair count `J3/RegCount.lean`, pairwise non-conjugacy by orders and transporter counts.
-/

public section

namespace CFSG.LeanEval.Ore.J3

open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.J3Proof

theorem J3_commutatorSet : commutatorSet P3 = Set.univ :=
  CertificateChecks.KernelSpor.J3CGlue.J3_commutatorSet

end CFSG.LeanEval.Ore.J3
