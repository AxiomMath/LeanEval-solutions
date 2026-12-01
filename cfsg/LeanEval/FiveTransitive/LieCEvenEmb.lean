module

public import LeanEval.FiveTransitive.LieCEven
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

/-! `SL₂(L) ↪ Sp(2n, K)` for a finite separable field extension `L/K` of degree `n`
(restriction of scalars with the form `Tr(v₀ w₁ - v₁ w₀)`). -/

namespace CFSG.Applications.LeanEval.FiveTransitive.DX

open Matrix Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] {n : ℕ}

/-- A `K`-basis of `L`. -/
@[expose] noncomputable def bL (hn : finrank K L = n) : Basis (Fin n) K L :=
  Module.finBasisOfFinrankEq K L hn

theorem trace_mul_eq_sum (hn : finrank K L = n) (a b : L) :
    Algebra.trace K L (a * b) = ∑ i, (bL hn).repr a i * (bL hn).traceDual.repr b i := by
  conv_lhs => rw [← (bL hn).sum_repr a, ← (bL hn).traceDual.sum_repr b]
  rw [Finset.sum_mul_sum, map_sum]
  simp_rw [map_sum, smul_mul_smul_comm, map_smul, Module.Basis.trace_mul_traceDual, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp


/-- The `K`-linear coordinate map for the symplectic basis `((b_i, 0), (0, b'_i))`. -/
@[expose] noncomputable def PhiL (hn : finrank K L = n) : (Fin 2 → L) ≃ₗ[K] (Fin n ⊕ Fin n → K) :=
  ((LinearEquiv.finTwoArrow K L).trans (LinearEquiv.prodCongr (bL hn).equivFun (bL hn).traceDual.equivFun)).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) K K).symm

theorem PhiL_inl (hn : finrank K L = n) (v : Fin 2 → L) (i : Fin n) :
    PhiL hn v (Sum.inl i) = (bL hn).repr (v 0) i := rfl

theorem PhiL_inr (hn : finrank K L = n) (v : Fin 2 → L) (i : Fin n) :
    PhiL hn v (Sum.inr i) = (bL hn).traceDual.repr (v 1) i := rfl

theorem PhiL_eq (hn : finrank K L = n) (v : Fin 2 → L) :
    PhiL hn v = Sum.elim (fun i => (bL hn).repr (v 0) i) (fun i => (bL hn).traceDual.repr (v 1) i) := by
  funext z; rcases z with i | i <;> rfl

theorem trace_form_eq (hn : finrank K L = n) (v w : Fin 2 → L) :
    Algebra.trace K L (v 0 * w 1 - v 1 * w 0) =
      PhiL hn v ⬝ᵥ (Jsp n K *ᵥ PhiL hn w) := by
  rw [map_sub, trace_mul_eq_sum hn, mul_comm (v 1) (w 0), trace_mul_eq_sum hn, PhiL_eq hn v, PhiL_eq hn w,
    Jsp, Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
    Matrix.one_mulVec, Matrix.neg_mulVec, zero_add, add_zero, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib, Function.comp_apply]
  rw [sub_eq_add_neg]
  congr 2
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)


/-- `SL₂(L)` acting on `L²`, viewed as `K`-linear automorphisms. -/
@[expose] noncomputable def rhoL : Matrix.SpecialLinearGroup (Fin 2) L →* ((Fin 2 → L) ≃ₗ[K] (Fin 2 → L)) where
  toFun γ := (Matrix.SpecialLinearGroup.toLin' γ).restrictScalars K
  map_one' := by ext v i; simp
  map_mul' a b := by ext v i; simp

theorem rhoL_apply (γ : Matrix.SpecialLinearGroup (Fin 2) L) (v : Fin 2 → L) :
    rhoL (K := K) γ v = (γ : Matrix (Fin 2) (Fin 2) L) *ᵥ v := rfl

theorem form_invariant (γ : Matrix.SpecialLinearGroup (Fin 2) L) (v w : Fin 2 → L) :
    (rhoL (K := K) γ v) 0 * (rhoL (K := K) γ w) 1 - (rhoL (K := K) γ v) 1 * (rhoL (K := K) γ w) 0 =
      v 0 * w 1 - v 1 * w 0 := by
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  simp only [rhoL_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * hdet

/-- The embedding `SL₂(L) → GL_{2n}(K)`. -/
@[expose] noncomputable def LamL (hn : finrank K L = n) :
    Matrix.SpecialLinearGroup (Fin 2) L →* GL (Fin n ⊕ Fin n) K :=
  (XiG (K := K) (ι := Fin n ⊕ Fin n)).toMonoidHom.comp
    { toFun := fun γ => (PhiL hn).symm.trans ((rhoL γ).trans (PhiL hn))
      map_one' := by ext v; simp
      map_mul' := fun a b => by ext v; simp }

theorem LamL_mulVec (hn : finrank K L = n) (γ : Matrix.SpecialLinearGroup (Fin 2) L)
    (u : Fin n ⊕ Fin n → K) :
    ((LamL hn γ : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K) *ᵥ u =
      PhiL hn (rhoL (K := K) γ ((PhiL hn).symm u)) := by
  show (Units.val (XiG (K := K) (ι := Fin n ⊕ Fin n) _)) *ᵥ u = _
  rw [XiG_mulVec]; rfl

theorem LamL_gram (hn : finrank K L = n) (γ : Matrix.SpecialLinearGroup (Fin 2) L) :
    ((LamL hn γ : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K)ᵀ * Jsp n K *
      ((LamL hn γ : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K) = Jsp n K := by
  refine gram_of_bil _ ?_
  intro v w
  have h := trace_form_eq hn ((PhiL hn).symm v) ((PhiL hn).symm w)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  rw [LamL_mulVec, LamL_mulVec, ← h, ← trace_form_eq, form_invariant]

theorem LamL_injective (hn : finrank K L = n) : Function.Injective (LamL (K := K) hn) := by
  rw [injective_iff_map_eq_one]
  intro γ hγ
  have h1 : ∀ v : Fin 2 → L, (γ : Matrix (Fin 2) (Fin 2) L) *ᵥ v = v := by
    intro v
    have := LamL_mulVec hn γ (PhiL hn v)
    rw [hγ] at this
    simp only [Units.val_one, Matrix.one_mulVec, LinearEquiv.symm_apply_apply] at this
    exact (PhiL hn).injective (by rw [← rhoL_apply (K := K)]; exact this.symm)
  ext i j
  have := congrFun (h1 (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply] using this

end CFSG.Applications.LeanEval.FiveTransitive.DX
