module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Jordan.Form
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Jordan's theorem for finite subgroups of `GL_d(ℂ)`

We average the standard Hermitian form over the group and apply
`exists_abelian_normal_index_le_form`.

Blueprint node: T1, input `Jordan` (`BLUEPRINT.md`, section "NS and the T1 overlay"); used by `Quasirandom.lean`.

Reference: C. Jordan, *Mémoire sur les équations différentielles linéaires à intégrale algébrique*, J. reine angew. Math. 84 (1878); Curtis–Reiner, *Representation theory of finite groups and associative algebras*, §36; our own development, no external source copied.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.Jordan

open scoped ComplexConjugate

section Average

variable {V : Type*} {G : Type*} [Group G] [Fintype G] {n : ℕ}

/-- The averaged standard Hermitian form on `Fin n → ℂ`. -/
noncomputable def avgForm (ρ : G →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))) (x y : Fin n → ℂ) : ℂ :=
  ∑ g : G, ∑ i, conj (ρ g x i) * ρ g y i

variable (ρ : G →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)))

/-- The averaged form is conjugate-symmetric. -/
lemma avgForm_symm (x y : Fin n → ℂ) : conj (avgForm ρ y x) = avgForm ρ x y := by
  simp [avgForm, map_sum, mul_comm]

/-- Real part of the averaged form on the diagonal, as a sum of squared absolute values. -/
lemma avgForm_re_self (x : Fin n → ℂ) :
    (avgForm ρ x x).re = ∑ g : G, ∑ i, ((ρ g x i).re ^ 2 + (ρ g x i).im ^ 2) := by
  simp [avgForm, Complex.re_sum, Complex.mul_re, sq]

/-- The averaged form has nonnegative real part on the diagonal. -/
lemma avgForm_re_nonneg (x : Fin n → ℂ) : 0 ≤ (avgForm ρ x x).re := by
  rw [avgForm_re_self]; positivity

/-- The averaged form is additive in the first argument. -/
lemma avgForm_add_left (x y z : Fin n → ℂ) :
    avgForm ρ (x + y) z = avgForm ρ x z + avgForm ρ y z := by
  simp [avgForm, ← Finset.sum_add_distrib, add_mul]

/-- The averaged form is conjugate-linear in the first argument. -/
lemma avgForm_smul_left (x y : Fin n → ℂ) (r : ℂ) :
    avgForm ρ (r • x) y = conj r * avgForm ρ x y := by
  simp [avgForm, Finset.mul_sum, mul_assoc]

/-- The averaged form is definite: `B(x, x) = 0` implies `x = 0`. -/
lemma avgForm_definite (x : Fin n → ℂ) (h : avgForm ρ x x = 0) : x = 0 := by
  have h0 : (avgForm ρ x x).re = 0 := by rw [h]; rfl
  rw [avgForm_re_self] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => by positivity)).1 h0 1 (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h1
  funext i
  have := h2 i (Finset.mem_univ _)
  simp at this
  apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (x i).re, sq_nonneg (x i).im]

/-- The averaged form is invariant under the group action. -/
lemma avgForm_invariant (h : G) (x y : Fin n → ℂ) :
    avgForm ρ (ρ h x) (ρ h y) = avgForm ρ x y := by
  unfold avgForm
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  simp

end Average

end NikolovSegal.KeyThm.T1.Jordan
