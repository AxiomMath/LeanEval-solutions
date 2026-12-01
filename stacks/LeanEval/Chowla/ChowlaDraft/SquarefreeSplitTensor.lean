module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FiniteCharacterCRT

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Split tensor algebra of a separable polynomial

Base change of polynomial quotients, evaluation and CRT isomorphisms, and the identification of the quotient of a separable monic split polynomial with a product of copies of the field via its distinct roots.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped TensorProduct
noncomputable section

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- Base change of a polynomial quotient, with coefficients reduced through the tensor unit. -/
def adjoinRootBaseChange (P : F[X]) :
    E ⊗[F] AdjoinRoot P ≃ₐ[E] AdjoinRoot (P.map (algebraMap F E)) :=
  (AdjoinRoot.tensorAlgEquiv P
    (P.map (Algebra.TensorProduct.includeRight : F →ₐ[F] E ⊗[F] F).toRingHom) rfl).trans
    (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid F E E) _ _ (by
      apply Associated.of_eq
      rw [Polynomial.map_map]
      congr 1
      ext x
      simp [Algebra.TensorProduct.rid_tmul, Algebra.smul_def]))

/-- The base-change map sends `1 ⊗ root P` to the root of the image of `P` over the extension. -/
@[simp] theorem adjoinRootBaseChange_root (P : F[X]) :
    adjoinRootBaseChange F E P (1 ⊗ₜ[F] AdjoinRoot.root P) =
      AdjoinRoot.root (P.map (algebraMap F E)) := by
  unfold adjoinRootBaseChange
  rw [AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root]
  have h : (P.map (Algebra.TensorProduct.includeRight : F →ₐ[F] E ⊗[F] F).toRingHom).map
      (Algebra.TensorProduct.rid F E E).toRingEquiv.toRingHom = P.map (algebraMap F E) := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp [Algebra.TensorProduct.rid_tmul, Algebra.smul_def]
  convert! AdjoinRoot.map_root (Algebra.TensorProduct.rid F E E).toRingEquiv.toRingHom
    _ _ h.symm.dvd using 1

/-- Evaluation identifies a linear polynomial quotient with its coefficient field. -/
def adjoinRootLinearEquiv (a : E) : AdjoinRoot (X - C a) ≃ₐ[E] E := by
  refine AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (X - C a) (AlgHom.id E E) a (by simp))
    (Algebra.ofId E _) ?_ ?_
  · ext
  · ext
    have h := AdjoinRoot.eval₂_root (X - C a)
    simp only [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at h
    simpa [AdjoinRoot.algebraMap_eq] using h.symm

/-- The linear-quotient equivalence sends the class of `P` to its evaluation `P.eval a`. -/
@[simp] theorem adjoinRootLinearEquiv_mk (a : E) (P : E[X]) :
    adjoinRootLinearEquiv E a (AdjoinRoot.mk (X - C a) P) = P.eval a := by
  simp [adjoinRootLinearEquiv, Polynomial.eval₂_id]

/-- CRT followed by evaluation at distinct roots is an actual split algebra equivalence. -/
def adjoinRootProductEquiv {ι : Type*} [Fintype ι] (α : ι → E)
    (hα : Function.Injective α) :
    AdjoinRoot (∏ i, (X - C (α i))) ≃ₐ[E] (ι → E) := by
  let e : AdjoinRoot (∏ i, (X - C (α i))) ≃+* (ι → E) :=
    (polynomialQuotientFiniteCRT (Polynomial.pairwise_coprime_X_sub_C hα)).trans
      (RingEquiv.piCongrRight (fun i => (adjoinRootLinearEquiv E (α i)).toRingEquiv))
  exact AlgEquiv.ofRingEquiv (f := e) (by
    intro c
    ext i
    change adjoinRootLinearEquiv E (α i)
      (polynomialQuotientFiniteCRT (Polynomial.pairwise_coprime_X_sub_C hα)
        (Ideal.Quotient.mk _ (C c)) i) = c
    rw [polynomialQuotientFiniteCRT_mk]
    convert! adjoinRootLinearEquiv_mk E (α i) (C c) using 1
    exact eval_C.symm)

/-- The CRT product equivalence sends the class of `P` to its evaluation `P.eval (α i)` in each coordinate. -/
@[simp] theorem adjoinRootProductEquiv_mk {ι : Type*} [Fintype ι] (α : ι → E)
    (hα : Function.Injective α) (P : E[X]) (i : ι) :
    adjoinRootProductEquiv E α hα (AdjoinRoot.mk _ P) i = P.eval (α i) := by
  change adjoinRootLinearEquiv E (α i)
    (polynomialQuotientFiniteCRT (Polynomial.pairwise_coprime_X_sub_C hα)
      (Ideal.Quotient.mk _ P) i) = P.eval (α i)
  rw [polynomialQuotientFiniteCRT_mk]
  exact adjoinRootLinearEquiv_mk E (α i) P

/-- The quotient of any polynomial with a specified distinct-root factorization splits by evaluation. -/
def adjoinRootSplitEquiv {ι : Type*} [Fintype ι] (P : E[X]) (α : ι → E)
    (hα : Function.Injective α) (hP : P = ∏ i, (X - C (α i))) :
    AdjoinRoot P ≃ₐ[E] (ι → E) :=
  (AdjoinRoot.algEquivOfAssociated E P _ (Associated.of_eq hP)).trans
    (adjoinRootProductEquiv E α hα)

/-- The split equivalence sends the adjoined root to the tuple of roots `α`. -/
@[simp] theorem adjoinRootSplitEquiv_root {ι : Type*} [Fintype ι] (P : E[X])
    (α : ι → E) (hα : Function.Injective α) (hP : P = ∏ i, (X - C (α i))) :
    adjoinRootSplitEquiv E P α hα hP (AdjoinRoot.root P) = α := by
  unfold adjoinRootSplitEquiv
  rw [AlgEquiv.trans_apply, AdjoinRoot.algEquivOfAssociated_root]
  ext i
  simpa only [eval_X, AdjoinRoot.mk_X] using adjoinRootProductEquiv_mk E α hα X i

/-- A separable monic split polynomial has a distinct enumeration of all of its roots. -/
theorem exists_distinct_root_factorization (P : E[X]) (hP : P.Monic)
    (hsep : P.Separable) (hsplit : P.Splits) :
    ∃ α : Fin P.natDegree → E, Function.Injective α ∧ P = ∏ i, (X - C (α i)) := by
  classical
  let s := P.roots.toFinset
  have hs : Fintype.card s = P.natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      hsplit.natDegree_eq_card_roots]
  let e : Fin P.natDegree ≃ s := (Fintype.equivFinOfCardEq hs).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
  rw [e.prod_comp (fun a : s => X - C (a : E))]
  change P = ∏ a : s, (X - C (a : E))
  rw [Finset.prod_coe_sort s (fun a => X - C a)]
  rw [hsplit.eq_prod_roots_of_monic hP]
  change _ = (s.val.map (fun a => X - C a)).prod
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hsep)]

/-- The actual split tensor algebra and its root coordinates, derived from separability and splitting. -/
theorem exists_split_adjoinRoot_tensor (P : F[X]) (hP : P.Monic)
    (hsep : P.Separable) (hsplit : (P.map (algebraMap F E)).Splits) :
    ∃ α : Fin P.natDegree → E, Function.Injective α ∧
      P.map (algebraMap F E) = ∏ i, (X - C (α i)) ∧
      ∃ e : E ⊗[F] AdjoinRoot P ≃ₐ[E] (Fin P.natDegree → E),
        e (1 ⊗ₜ[F] AdjoinRoot.root P) = α ∧
        ∀ x : E, e (x ⊗ₜ[F] (1 : AdjoinRoot P)) = fun _ => x := by
  have h := exists_distinct_root_factorization E (P.map (algebraMap F E))
    (hP.map _) hsep.map hsplit
  rw [Polynomial.natDegree_map] at h
  obtain ⟨α, hα, hfact⟩ := h
  let e := (adjoinRootBaseChange F E P).trans
    (adjoinRootSplitEquiv E _ α hα hfact)
  refine ⟨α, hα, hfact, e, ?_, ?_⟩
  · simp [e]
  · intro x
    exact e.commutes x

end
end ChowlaAndTwinPrimeOverFqT
