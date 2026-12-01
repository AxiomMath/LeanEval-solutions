module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Defs
public import Mathlib.RingTheory.Polynomial.GaussLemma

set_option maxSynthPendingDepth 3

/-!
# Basic facts about one-variable Hilbert sets (`IsHilbertSet`)
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

/-- A polynomial vanishing exactly outside a given finite set (up to the bad set). -/
theorem exists_poly_avoiding_basic {k : Type*} [Field k] (S : Set k) (hS : S.Finite) :
    ∃ g : Polynomial k, g ≠ 0 ∧ ∀ c : k, g.eval c ≠ 0 → c ∉ S := by
  classical
  refine ⟨∏ x ∈ hS.toFinset, (X - C x), ?_, fun c hc hcS => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun x _ => X_sub_C_ne_zero x
  · apply hc
    rw [eval_prod]
    exact Finset.prod_eq_zero (hS.mem_toFinset.2 hcS) (by simp)

/-- In characteristic `0` separability in the definition of `IsHilbertSet` is automatic. -/
theorem isHilbertSet_mk' {k : Type*} [Field k] [CharZero k] {H : Set k} {m : ℕ}
    (f : Fin m → (Polynomial k)[X]) (g : Polynomial k) (hg : g ≠ 0)
    (hf : ∀ i, Irreducible (f i) ∧ 0 < (f i).natDegree)
    (hH : {a : k | g.eval a ≠ 0 ∧ ∀ i, Irreducible ((f i).map (Polynomial.evalRingHom a))} ⊆ H) :
    IsHilbertSet H := by
  refine ⟨m, f, g, hg, fun i => ⟨(hf i).1, (hf i).2, ?_⟩, hH⟩
  exact (((hf i).1.isPrimitive (hf i).2.ne').irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc k)).1 (hf i).1 |>.separable

/-- Variant of `isHilbertSet_mk'` where the `f_i` are only irreducible over `k(T)` (not
necessarily primitive). -/
theorem isHilbertSet_of_frac {k : Type*} [Field k] [CharZero k] {H : Set k} {m : ℕ}
    (f : Fin m → (Polynomial k)[X]) (g : Polynomial k) (hg : g ≠ 0)
    (hf : ∀ i, Irreducible ((f i).map (algebraMap (Polynomial k) (RatFunc k))) ∧
      0 < (f i).natDegree)
    (hH : {a : k | g.eval a ≠ 0 ∧ ∀ i, Irreducible ((f i).map (Polynomial.evalRingHom a))} ⊆ H) :
    IsHilbertSet H := by
  classical
  have hf0 : ∀ i, f i ≠ 0 := fun i h => by
    have := (hf i).2; rw [h] at this; simp at this
  have hcont : ∀ i, (f i).content ≠ 0 := fun i => by
    rw [Ne, Polynomial.content_eq_zero_iff]; exact hf0 i
  have hdecomp : ∀ i, f i = C (f i).content * (f i).primPart := fun i =>
    (f i).eq_C_content_mul_primPart
  have hprim : ∀ i, (f i).primPart.IsPrimitive := fun i => (f i).isPrimitive_primPart
  have hdeg : ∀ i, (f i).primPart.natDegree = (f i).natDegree := fun i =>
    Polynomial.natDegree_primPart _
  have hirrF : ∀ i, Irreducible ((f i).primPart.map (algebraMap (Polynomial k) (RatFunc k))) := by
    intro i
    have hu : IsUnit (algebraMap (Polynomial k) (RatFunc k) (f i).content) :=
      IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hcont i))
    have h := (hf i).1
    rw [hdecomp i, Polynomial.map_mul, Polynomial.map_C] at h
    exact (irreducible_isUnit_mul (isUnit_C.mpr hu)).mp h
  refine isHilbertSet_mk' (fun i => (f i).primPart) (g * ∏ i, (f i).content)
    (mul_ne_zero hg (Finset.prod_ne_zero_iff.2 fun i _ => hcont i))
    (fun i => ⟨((hprim i).irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).2
      (hirrF i), (hdeg i).symm ▸ (hf i).2⟩) ?_
  rintro c ⟨hc, hci⟩
  rw [Polynomial.eval_mul, Polynomial.eval_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at hc
  refine hH ⟨hc.1, fun i => ?_⟩
  have hu : IsUnit ((f i).content.eval c) := IsUnit.mk0 _ (hc.2 i (Finset.mem_univ _))
  have e : (f i).map (Polynomial.evalRingHom c) =
      C ((f i).content.eval c) * (f i).primPart.map (Polynomial.evalRingHom c) := by
    conv_lhs => rw [hdecomp i]
    simp [Polynomial.map_mul]
  rw [e]
  exact (irreducible_isUnit_mul (isUnit_C.mpr hu)).mpr (hci i)

theorem eval_map_equiv_symm {F F' : Type*} [Field F] [Field F'] (e : F ≃+* F') (p : F'[X]) (a : F) :
    (p.map (e.symm : F' →+* F)).eval a = e.symm (p.eval (e a)) := by
  have := Polynomial.hom_eval₂ p (RingHom.id F') (e.symm : F' →+* F) (e a)
  have h2 : (e.symm : F' →+* F) (e a) = a := e.symm_apply_apply a
  rw [h2, RingHom.comp_id] at this
  rw [Polynomial.eval_map]
  exact this.symm

/-- Hilbert sets are transported along field isomorphisms. -/
theorem IsHilbertSet.preimage_ringEquiv {F F' : Type*} [Field F] [Field F'] [CharZero F]
    (e : F ≃+* F') {H' : Set F'} (h : IsHilbertSet H') : IsHilbertSet (e ⁻¹' H') := by
  obtain ⟨m, f, g, hg, hf, hsub⟩ := h
  have e1 : ∀ x : (Polynomial F')[X], (Polynomial.mapEquiv (Polynomial.mapEquiv e.symm)) x =
      x.map (mapRingHom (e.symm : F' →+* F)) := fun x => rfl
  refine isHilbertSet_mk' (fun i => (f i).map (mapRingHom (e.symm : F' →+* F)))
    (g.map (e.symm : F' →+* F)) ((Polynomial.map_ne_zero_iff e.symm.injective).2 hg)
    (fun i => ⟨?_, ?_⟩) ?_
  · rw [← e1]; exact (hf i).1.map _
  · rw [natDegree_map_eq_of_injective (Polynomial.map_injective _ e.symm.injective)]
    exact (hf i).2.1
  · intro a ⟨ha, hai⟩
    refine hsub ⟨?_, fun i => ?_⟩
    · intro h0
      apply ha
      rw [eval_map_equiv_symm, h0, map_zero]
    · have h1 : ((f i).map (mapRingHom (e.symm : F' →+* F))).map (evalRingHom a) =
          ((f i).map (evalRingHom (e a))).map (e.symm : F' →+* F) := by
        ext j
        simp [coeff_map, eval_map_equiv_symm]
      have h2 := hai i
      rw [h1] at h2
      have h3 : Irreducible (Polynomial.mapEquiv e.symm ((f i).map (evalRingHom (e a)))) := h2
      exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.symm).toMulEquiv).mp h3

end KLOS.Descent

end
