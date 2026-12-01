module

public import LeanEval.Ore.Sporadic.HNE.Conv

/-!
# Traces of packed engine matrices
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open Matrix CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNW
  CFSG.KS.SporSch.LyM

/-- the sum of the first `n` diagonal entries of the packed matrix `X` -/
@[expose] def trD : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, X => trD n X + entN 1729 13 X n n

theorem sum_trD (X : ℕ) : ∀ n, ∑ i ∈ Finset.range n, (entN 1729 13 X i i : ZMod 5) = (trD n X : ZMod 5)
  | 0 => by simp [trD]
  | n + 1 => by rw [Finset.sum_range_succ, sum_trD X n, trD, Nat.cast_add]

theorem trace_toMat (X : ℕ) :
    Matrix.trace (toMat 5 133 (unpackL 133 13 1729 X)) = (trD 133 X : ZMod 5) := by
  rw [← sum_trD X 133, ← Fin.sum_univ_eq_sum_range (fun i => (entN 1729 13 X i i : ZMod 5)) 133,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, toMat, Matrix.of_apply]
  rw [unpackL_get i.2 i.2]
  rfl

theorem trace_matJ {X : ℕ} {g : JH} (h : PR X g) : Matrix.trace (matJ g) = (trD 133 X : ZMod 5) := by
  rw [← h.2, trace_toMat]

/-- conjugate elements have the same trace -/
theorem trace_matJ_conj {g h : JH} (c : JH) (hc : c * g * c⁻¹ = h) :
    Matrix.trace (matJ h) = Matrix.trace (matJ g) := by
  rw [← hc]
  have e : matJ (c * g * c⁻¹) = matJ c * matJ g * matJ c⁻¹ := rfl
  have h1 : matJ c⁻¹ * matJ c = 1 := by
    have := congrArg matJ (inv_mul_cancel c)
    exact this
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- conjugate elements have the same trace -/
theorem trace_matJ_isConj {g h : JH} (hc : IsConj g h) :
    Matrix.trace (matJ g) = Matrix.trace (matJ h) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  exact (trace_matJ_conj c hc).symm

end CFSG.LeanEval.Ore.HNE
