module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# D1 node FIN, helper: automorphisms of an algebraically closed field

A transcendental element `x` of an algebraically closed field `k` of characteristic `0` can be moved to `x + a` by a field automorphism (`exists_ringEquiv_add`), using a transcendence basis. Used in `TwoCharacters.lean` to show characters are algebraic (BMRS Prop. 4.1, Lemma 4.6(ii)).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open MvPolynomial in
/-- If `x` is transcendental over `ℚ` in an algebraically closed field `k` of characteristic `0`, some automorphism of `k` sends `x` to `x + a`. -/
theorem exists_ringEquiv_add (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (x : k)
    (hx : Transcendental ℚ x) (a : ℤ) : ∃ σ : k ≃+* k, σ x = x + a := by
  have hind : AlgebraicIndepOn ℚ id ({x} : Set k) := by
    exact (algebraicIndependent_unique_type_iff (x := fun i : ({x} : Set k) => id (i : k))).mpr hx
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hind
  have hx0 : x ∈ t := hxt rfl
  classical
  let x0 : t := ⟨x, hx0⟩
  let f : t → MvPolynomial t ℚ := fun y => X y + if y = x0 then C (a : ℚ) else 0
  let g : t → MvPolynomial t ℚ := fun y => X y - if y = x0 then C (a : ℚ) else 0
  let τ : MvPolynomial t ℚ ≃ₐ[ℚ] MvPolynomial t ℚ :=
    AlgEquiv.ofAlgHom (aeval f) (aeval g)
      (by ext y; by_cases h : y = x0 <;> simp [f, g, h])
      (by ext y; by_cases h : y = x0 <;> simp [f, g, h])
  have hB := IsAlgClosed.isAlgClosure_of_transcendence_basis (R := ℚ) _ ht
  let ι := ht.1.aevalEquiv
  let e : Algebra.adjoin ℚ (Set.range ((↑) : t → k)) ≃ₐ[ℚ] Algebra.adjoin ℚ (Set.range ((↑) : t → k)) :=
    (ι.symm.trans τ).trans ι
  refine ⟨IsAlgClosure.equivOfEquiv k k e.toRingEquiv, ?_⟩
  have hxB : x = algebraMap _ k (ι (X x0)) := by simp [ι, x0]
  rw [hxB, IsAlgClosure.equivOfEquiv_algebraMap]
  simp [e, τ, f, ι, x0]

end AbsoluteProfiniteRigidity.Submission.D1
