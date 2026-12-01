module

public import LeanEval.Ore.Sporadic.J4.Loc.E23Basic
public import CFSG.LocalAnalysis.EvenSporadicStandard.J4Std.Data11J
public import CFSG.Sporadic.J4.QTProof
public import CFSG.Sporadic.J4.QT2AMod
import CFSG.Certificates.Kernel.Common.Harness

/-!
# J4-P, `p = 11` (class 11B): the commutator witness for `pJ · u0J`

`pJ ∈ Hj` has order 11 and `u0J ∈ E` is the involution commuting with it.  GAP (inside the faithful
permutation action of `Hj` on its orbit of size 15180) gave `x y = (pJ · u0J) y x` with explicit
words `x, y` in the letters of `Hj`; checked here on the `112 × 112` matrices.
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open CFSG.KC.J4Q CFSG.KD.J4Q CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native CFSG.Sporadic.J4.QT
open CFSG.Sporadic.J4.QT2 CertificateChecks.KernelJ4Q Matrix
open CFSG.EvenSporadicStandard.J4Std.Data11

/-- the word for `x` -/
@[expose] def w22x : List Int :=
  [2, 2, 2, 1, 3, 2, 2, 3, 3, 2, 1, 3, 3, 2, 3, 3, 3, 2, 2, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 2]

/-- the word for `y` -/
@[expose] def w22y : List Int :=
  [1, 3, -1, 3, 1, 3, 2, 2, 2, 3, 3, 1, 2, 2, 3, -1, 2, 1, 1, 3, 3, 1, 2, 2, 3, -1, 2, 1,
    1, 3, 3, 1, 2, 2, 3, -1, 2, 1, 1, 3, 3, 1, 2, 2, 3, -1, 2, 1, 1, 2, 2, 3, 3, 1, 2, 2, 3,
    -1, 2, 1, 1, 2, 2, 1, 3, -2, -2, -2, -3, 1, 2, 1, 1, -3, -2, 1, -2, 1, 2, 3, 1, -3, -1,
    -3, 1, 1, 2, 1, 3, 1, -2, 1, 3, -1, 3, -2, 3, 2, -1, -1, -2, -3, -2, -2, -3, -2, -2, -2,
    -1, -3, 2, -1, -3, -3, -2, 1, 3, 1, 2, -1, 3, 2, 1, 1, 2, -3, 1, -3, 2, -1, 2, 1, 2, 3,
    1, -3, 1, 1, 3, 1, 2, 3, 1, 1, 2, -3, 1, -3, 2, -1, 2, 1, 2, 3, 1, -3, 1, 1, 3, 1, 2, 3,
    1]

/-- the word for `u0J = η_1843` (bits 0, 1, 4, 5, 8, 9, 10 of `uJ`) -/
@[expose] def w22u : List Int := ([0, 1, 4, 5, 8, 9, 10].map uWord).flatten

@[expose] def w22xRows : Array V2 := wordRows (locMats ()) (locInvs ()) w22x
@[expose] def w22yRows : Array V2 := wordRows (locMats ()) (locInvs ()) w22y
@[expose] def w22uRows : Array V2 := wordRows (locMats ()) (locInvs ()) w22u
@[expose] def w22pRows : Array V2 := wordRows (locMats ()) (locInvs ()) pWord

@[expose] def chkW22 : Bool :=
  eqRows (mulRows w22xRows w22yRows)
    (mulRows (mulRows w22pRows w22uRows) (mulRows w22yRows w22xRows))

theorem w22x_enc : WfA w22xRows ∧
    encR w22xRows = wordJ c rm one [L0, L1, L2] [L0i, L1i, L2i] w22x :=
  enc_wordRows hK loc_gens loc_invs w22x
theorem w22y_enc : WfA w22yRows ∧
    encR w22yRows = wordJ c rm one [L0, L1, L2] [L0i, L1i, L2i] w22y :=
  enc_wordRows hK loc_gens loc_invs w22y
theorem w22u_enc : WfA w22uRows ∧
    encR w22uRows = wordJ c rm one [L0, L1, L2] [L0i, L1i, L2i] w22u :=
  enc_wordRows hK loc_gens loc_invs w22u
theorem w22p_enc : WfA w22pRows ∧
    encR w22pRows = wordJ c rm one [L0, L1, L2] [L0i, L1i, L2i] pWord :=
  enc_wordRows hK loc_gens loc_invs pWord

theorem chkW22_true : chkW22 = true := by
  unfold chkW22
  rw [eqRows_of (mul_enc hK w22x_enc w22y_enc)
    (mul_enc hK (mul_enc hK w22p_enc w22u_enc) (mul_enc hK w22y_enc w22x_enc))]
  quickRfl

theorem u0J_eq : u0J = wordProd xJ w22u := by
  have e : eta uJ 11 u0Mask = uJ 0 * uJ 1 * uJ 4 * uJ 5 * uJ 8 * uJ 9 * uJ 10 := by
    have e0 : eta uJ 0 1843 = 1 := rfl
    simp only [eta_succ, e0, u0Mask]
    simp [Nat.testBit]
  have h : wordProd xJ w22u = uJ 0 * uJ 1 * uJ 4 * uJ 5 * uJ 8 * uJ 9 * uJ 10 := by
    simp only [w22u, List.map, List.flatten, List.append_nil, List.append_eq,
      CFSG.Sporadic.J4.QT2A.wordProd_append, uJ, mul_assoc]
  rw [u0J, e, h]

theorem w22_comm :
    wordProd xJ w22x * wordProd xJ w22y =
      (pJ * u0J) * (wordProd xJ w22y * wordProd xJ w22x) := by
  have hM := CFSG.Sporadic.J4.j4Facts.mat
  have h := chkW22_true
  unfold chkW22 at h
  have e := congrArg rowsMatrix (eqRows_iff.1 h)
  simp only [rowsMatrix_mulRows] at e
  unfold w22xRows w22yRows w22uRows w22pRows at e
  rw [← Mx_wordProd hM w22x, ← Mx_wordProd hM w22y, ← Mx_wordProd hM w22u,
    ← Mx_wordProd hM pWord] at e
  apply Mx_injective
  rw [u0J_eq]
  simpa only [map_mul, pJ] using e

end CFSG.LeanEval.Ore.J4P
