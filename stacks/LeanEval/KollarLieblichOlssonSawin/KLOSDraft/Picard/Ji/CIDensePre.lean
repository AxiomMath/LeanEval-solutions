module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs

set_option maxSynthPendingDepth 3

/-!
# Dense sets and linear maps

Preliminary for the complete-intersection density argument in Ji's theorem. Over an infinite
field, if `D` is a dense set (in the sense of `IsDenseSet`) in the range of a linear map
`r : E → F` from a finite-dimensional space, then its preimage under `r` is dense in `E`.

## Main results
* `KLOS.Ji.CIA.isDenseSet_preimage_range` : the preimage of a dense subset of `range r` is dense.
-/

@[expose] public noncomputable section

namespace KLOS.Ji.CIA

open MvPolynomial in
private lemma exists_partial {k : Type*} [Field k] [Infinite k] {m d : ℕ}
    (G : MvPolynomial (Fin m ⊕ Fin d) k) (hG : G ≠ 0) :
    ∃ κ : Fin d → k, ∃ G' : MvPolynomial (Fin m) k, G' ≠ 0 ∧
      ∀ x : Fin m → k, eval x G' = eval (Sum.elim x κ) G := by
  have key : ∀ κ : Fin d → k, ∀ x : Fin m → k, ∀ G : MvPolynomial (Fin m ⊕ Fin d) k,
      eval x (aeval (Sum.elim (fun i => (X i : MvPolynomial (Fin m) k)) (fun j => C (κ j))) G)
        = eval (Sum.elim x κ) G := by
    intro κ x G
    induction G using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, eval_C, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => rcases i with i | j <;> simp only [map_mul, hp, aeval_X, eval_X, Sum.elim_inl, Sum.elim_inr, eval_C]
  by_contra hcon
  apply hG
  apply MvPolynomial.funext
  intro y
  have h1 := fun κ => not_exists.mp (not_exists.mp hcon κ)
  have := h1 (fun j => y (Sum.inr j)) (aeval (Sum.elim (fun i => (X i : MvPolynomial (Fin m) k)) (fun j => C (y (Sum.inr j)))) G)
  have h0 : aeval (Sum.elim (fun i => (X i : MvPolynomial (Fin m) k)) (fun j => C (y (Sum.inr j)))) G = 0 := by
    by_contra hne
    exact this ⟨hne, fun x => key _ x G⟩
  have := key (fun j => y (Sum.inr j)) (fun i => y (Sum.inl i)) G
  rw [h0] at this
  have hy : Sum.elim (fun i => y (Sum.inl i)) (fun j => y (Sum.inr j)) = y := by
    ext (i | j) <;> rfl
  rw [hy] at this
  simpa using this.symm

theorem isDenseSet_preimage_range {k : Type*} [Field k] {E F : Type*} [AddCommGroup E]
    [Module k E] [AddCommGroup F]
    [Module k F] [Infinite k] [FiniteDimensional k E] (r : E →ₗ[k] F)
    {D : Set (LinearMap.range r)} (hD : IsDenseSet (k := k) D) :
    IsDenseSet (k := k) {e : E | (⟨r e, LinearMap.mem_range_self r e⟩ : LinearMap.range r) ∈ D} := by
  classical
  intro n b P hP
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective r.rangeRestrict
    (LinearMap.range_rangeRestrict r)
  have hrs : ∀ w, r (s w) = (w : F) := fun w => by
    have := congrArg (fun f => f w) hs
    simpa [LinearMap.rangeRestrict] using congrArg Subtype.val this
  have hs' : ∀ w, r.rangeRestrict (s w) = w := fun w => by
    exact congrArg (fun f => f w) hs
  have hker : ∀ u : LinearMap.ker r, r.rangeRestrict u = 0 := fun u =>
    Subtype.ext (by simpa using u.2)
  let eqv : E ≃ₗ[k] LinearMap.range r × LinearMap.ker r :=
    LinearEquiv.ofLinear
      (LinearMap.prod r.rangeRestrict
        (LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ r.rangeRestrict) (fun e => by
          simp [hrs])))
      (s.coprod (LinearMap.ker r).subtype)
      (by
        ext w <;> simp [hrs, hs', hker])
      (by
        ext e; simp)
  let bp := (Module.finBasis k (LinearMap.range r)).prod (Module.finBasis k (LinearMap.ker r))
  let b' : Module.Basis _ k E := bp.map eqv.symm
  obtain ⟨G, hG, hGe⟩ := KLOS.Lsim.exists_poly_of_basis b' b P hP
  obtain ⟨κ, G', hG', hG'e⟩ := exists_partial G hG
  obtain ⟨w, hwD, hw⟩ := hD _ (Module.finBasis k (LinearMap.range r)) G' hG'
  set u := (Module.finBasis k (LinearMap.ker r)).equivFun.symm κ with hu
  have he : eqv (eqv.symm (w, u)) = (w, u) := eqv.apply_symm_apply _
  have h1 : r.rangeRestrict (eqv.symm (w, u)) = w := by
    have := congrArg Prod.fst he
    simpa [eqv] using this
  refine ⟨eqv.symm (w, u), ?_, ?_⟩
  · have : (⟨r (eqv.symm (w, u)), LinearMap.mem_range_self r _⟩ : LinearMap.range r) = w :=
      Subtype.ext (congrArg Subtype.val h1)
    simpa only [Set.mem_setOf_eq, this] using hwD
  · rw [← hGe]
    have hrepr : b'.repr (eqv.symm (w, u)) = bp.repr (w, u) := by
      simp [b', he]
    rw [hrepr]
    have hκ : ∀ j, (Module.finBasis k (LinearMap.ker r)).repr u j = κ j := fun j =>
      congrFun ((Module.finBasis k (LinearMap.ker r)).equivFun.apply_symm_apply κ) j
    have : ⇑(bp.repr (w, u)) = Sum.elim (fun i => (Module.finBasis k (LinearMap.range r)).repr w i) κ := by
      ext (i | j)
      · simp [bp]
      · simpa [bp] using hκ j
    rw [this, ← hG'e]
    exact hw

end KLOS.Ji.CIA
