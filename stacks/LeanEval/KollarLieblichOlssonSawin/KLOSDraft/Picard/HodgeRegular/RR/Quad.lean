module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

/-!
# Evaluation of a quadratic polynomial in two variables
-/

@[expose] public noncomputable section

namespace KLOS.HodgeRR

open MvPolynomial

/-- The coefficient of `x₀ⁱ x₁ʲ`. -/
def qc (q : MvPolynomial (Fin 2) ℚ) (i j : ℕ) : ℚ :=
  q.coeff (Finsupp.single 0 i + Finsupp.single 1 j)

theorem eval_quad (q : MvPolynomial (Fin 2) ℚ) (hq : q.totalDegree ≤ 2) (x : Fin 2 → ℚ) :
    eval x q = qc q 0 0 + qc q 1 0 * x 0 + qc q 0 1 * x 1 + qc q 2 0 * x 0 ^ 2
      + qc q 1 1 * x 0 * x 1 + qc q 0 2 * x 1 ^ 2 := by
  classical
  let T : Finset (ℕ × ℕ) := (Finset.range 3 ×ˢ Finset.range 3).filter fun t => t.1 + t.2 ≤ 2
  let g : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun t => Finsupp.single 0 t.1 + Finsupp.single 1 t.2
  have ginj : Function.Injective g := by
    intro a b h
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    simp [g] at h0 h1
    exact Prod.ext h0 h1
  have hsub : q.support ⊆ T.image g := by
    intro m hm
    have hd := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
    simp only [Fin.sum_univ_two] at hd
    rw [Finset.mem_image]
    refine ⟨(m 0, m 1), ?_, ?_⟩
    · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · ext i; fin_cases i <;> simp [g]
  rw [MvPolynomial.eval_eq', Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.notMem_support_iff.1 hm]; simp), Finset.sum_image (fun a _ b _ h => ginj h)]
  have : T = {(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)} := by
    ext ⟨i, j⟩
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [this]
  simp [g, qc, Fin.prod_univ_two, Finsupp.single_apply]
  ring

end KLOS.HodgeRR
end
