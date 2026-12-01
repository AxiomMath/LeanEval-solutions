module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.MvPolynomial.Equiv

set_option maxSynthPendingDepth 3

/-!
# Change of basis for polynomials in coordinates (helper for `IsGeneric.inter`)
-/

@[expose] public noncomputable section

namespace KLOS.Lsim

open MvPolynomial

variable {k : Type*} [Field k] {σ σ' : Type*} [Fintype σ] [Fintype σ'] [DecidableEq σ]
  [DecidableEq σ']

/-- Substitution of a linear change of coordinates `F` into a polynomial. -/
def substLin (F : (σ → k) →ₗ[k] (σ' → k)) : MvPolynomial σ' k →ₐ[k] MvPolynomial σ k :=
  aeval fun j' => ∑ l, C (F (Pi.single l 1) j') * X l

lemma linear_apply_eq (F : (σ → k) →ₗ[k] (σ' → k)) (x : σ → k) (j' : σ') :
    F x j' = ∑ l, x l * F (Pi.single l 1) j' := by
  have e : ∀ l, (fun j => if l = j then (1 : k) else 0) = (Pi.single l 1 : σ → k) := by
    intro l; ext j; simp [Pi.single_apply, eq_comm]
  conv_lhs => rw [pi_eq_sum_univ x]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]

lemma eval_substLin (F : (σ → k) →ₗ[k] (σ' → k)) (x : σ → k) (P : MvPolynomial σ' k) :
    eval x (substLin F P) = eval (F x) P := by
  have : (eval x).comp (substLin F).toRingHom = eval (F x) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [substLin]
    · intro j'
      simp [substLin, linear_apply_eq F x j', Finset.sum_apply, mul_comm]
  exact RingHom.congr_fun this P

lemma substLin_injective (F : (σ → k) →ₗ[k] (σ' → k)) (G : (σ' → k) →ₗ[k] (σ → k))
    (h : ∀ y, F (G y) = y) : Function.Injective (substLin F) := by
  have key : (substLin G).comp (substLin F) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro j'
    simp only [AlgHom.comp_apply, substLin, aeval_X, map_sum, map_mul, aeval_C, AlgHom.id_apply]
    have hj : ∀ l, ∑ x, F (Pi.single x 1) j' * G (Pi.single l 1) x = (Pi.single l 1 : σ' → k) j' := by
      intro l
      have := linear_apply_eq F (G (Pi.single l 1)) j'
      rw [h] at this
      rw [this]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ x, (algebraMap k (MvPolynomial σ' k)) (F (Pi.single x 1) j') *
        (C (G (Pi.single l 1) x) * X l) = C ((Pi.single l 1 : σ' → k) j') * X l := by
      intro l
      rw [← hj l, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, ← mul_assoc]
      rfl
    simp only [this]
    rw [Finset.sum_eq_single j']
    · simp
    · intro l _ hl
      simp [Pi.single_apply, hl]
    · simp
  intro P Q hPQ
  have := congrArg (substLin G) hPQ
  have h1 := AlgHom.congr_fun key P
  have h2 := AlgHom.congr_fun key Q
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at h1 h2
  rw [← h1, ← h2, hPQ]

lemma exists_poly_of_basis {V : Type*} [AddCommGroup V] [Module k V] (bb : Module.Basis σ k V)
    (bb' : Module.Basis σ' k V) (P' : MvPolynomial σ' k) (hP' : P' ≠ 0) :
    ∃ Q : MvPolynomial σ k, Q ≠ 0 ∧ ∀ v, eval (bb.repr v) Q = eval (bb'.repr v) P' := by
  let F : (σ → k) →ₗ[k] (σ' → k) := bb'.equivFun.toLinearMap ∘ₗ bb.equivFun.symm.toLinearMap
  let G : (σ' → k) →ₗ[k] (σ → k) := bb.equivFun.toLinearMap ∘ₗ bb'.equivFun.symm.toLinearMap
  have h : ∀ y, F (G y) = y := by
    intro y
    simp only [F, G, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply]
  refine ⟨substLin F P', fun h0 => hP' (substLin_injective F G h (by simpa using h0)), fun v => ?_⟩
  rw [eval_substLin]
  congr 1
  simp [F]

end KLOS.Lsim

end
