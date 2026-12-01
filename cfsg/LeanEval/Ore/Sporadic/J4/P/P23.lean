module

public import LeanEval.Ore.Sporadic.J4.Loc.E23
public import LeanEval.Ore.Sporadic.Criteria
public import CFSG.Sporadic.J4.QTProof

/-!
# J4-P, `p = 23`: every element of `C(x23)` with `x23 ∈ ⟨g⟩` is a commutator

`C(x23) = ⟨x23⟩` and `n · x23 = x23² · n` for an explicit `n ∈ Hj` (kernel-checked in the
`112 × 112` matrices), hence `g ~ g²` and `g` is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open CFSG.KC.J4Q CFSG.KD.J4Q CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native CFSG.Sporadic.J4.QT
open CFSG.Sporadic.J4.QT2 CertificateChecks.KernelJ4Q CFSG.LeanEval.Ore.J4Loc Matrix

/-- a GAP word of `M24` normalising the image of `x23`, as a word in the letters of `Hj` -/
@[expose] def n23base : List Int :=
  [3, -1, 3, 1, 1, 1, -3, -3, 1, 1, 1, 1, 2, 2, 1, -3, 2, -1, -3, -3, 1, 3, 1, 2, -1, -3, -1, 2,
    -1, -1, -1, 2, -1, -1, 2, -3, 2, -1, -3, -2, 3, 2, 1, -3, -3, -3, -2, -3, 1, 1, 1, -2, -1]

/-- the normalising word: an element `η_179` of `E` times the inverse of `n23base` -/
@[expose] def n23Word : List Int :=
  ([0, 1, 4, 5, 7].map uWord).flatten ++ invWord n23base

@[expose] def n23Rows : Array V2 := wordRows (locMats ()) (locInvs ()) n23Word

@[expose] def chkN23 : Bool :=
  eqRows (mulRows n23Rows x23Rows) (mulRows (powRows x23Rows 2) n23Rows)

theorem n23_enc : WfA n23Rows ∧
    encR n23Rows = wordJ c rm one [L0, L1, L2] [L0i, L1i, L2i] n23Word :=
  enc_wordRows hK loc_gens loc_invs n23Word

theorem chkN23_true : chkN23 = true := by
  unfold chkN23
  rw [eqRows_of (mul_enc hK n23_enc x23_enc) (mul_enc hK (pow_enc hK x23_enc 2) n23_enc)]
  quickRfl

/-- the normalising element -/
@[expose] noncomputable def n23 : J := wordProd xJ n23Word

theorem n23_mul : n23 * x23 = x23 ^ 2 * n23 := by
  have hM := CFSG.Sporadic.J4.j4Facts.mat
  have h := chkN23_true
  unfold chkN23 at h
  have e := congrArg rowsMatrix (eqRows_iff.1 h)
  simp only [rowsMatrix_mulRows, rowsMatrix_powRows] at e
  unfold n23Rows x23Rows at e
  rw [← Mx_wordProd hM n23Word, ← Mx_wordProd hM [1]] at e
  apply Mx_injective
  simpa only [map_mul, map_pow, n23, x23] using e

theorem n23_conj : n23 * x23 * n23⁻¹ = x23 ^ 2 := by
  rw [n23_mul]; group

/-- **J4-P, p = 23.** -/
theorem J4_P23 : ∀ g ∈ Subgroup.centralizer ({x23} : Set J), x23 ∈ Subgroup.zpowers g →
    (∀ q, q.Prime → q ≠ 2 → q < 23 → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  intro g hg _ _
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  have hle : Subgroup.zpowers x23 ≤ Subgroup.centralizer ({x23} : Set J) := by
    rw [Subgroup.zpowers_le]
    exact Subgroup.mem_centralizer_iff.2 fun y hy => by rw [Set.mem_singleton_iff.1 hy]
  have hcard : Nat.card (Subgroup.centralizer ({x23} : Set J)) ≤ Nat.card (Subgroup.zpowers x23) := by
    rw [J4_card_centralizer_x23, Nat.card_zpowers, orderOf_x23]
  have heq := Subgroup.eq_of_le_of_card_ge hle hcard
  rw [← heq] at hg
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  refine mem_commutatorSet_of_conj_sq' n23 ?_ (orderOf_pos _)
  have h1 : n23 * x23 ^ k * n23⁻¹ = (n23 * x23 * n23⁻¹) ^ k := conj_zpow.symm
  rw [h1, n23_conj, ← zpow_natCast x23 2, ← zpow_natCast (x23 ^ k) 2, ← _root_.zpow_mul,
    ← _root_.zpow_mul, mul_comm]

end CFSG.LeanEval.Ore.J4P
