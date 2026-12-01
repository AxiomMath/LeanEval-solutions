module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.TensorFields

set_option maxSynthPendingDepth 3

/-!
# Extension of a prime ideal along an extension of an algebraically closed field
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u

namespace KLOS.Chow.N1.Calc.BaseChange

theorem tensor_ext_isPrime (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (T : Type u) [Field T]
    [Algebra Ω T] (A : Type u) [CommRing A] [Algebra Ω A] (P : Ideal A) [P.IsPrime] :
    (P.map (algebraMap A (A ⊗[Ω] T))).IsPrime := by
  have e := Algebra.TensorProduct.quotientTensorEquiv (R := Ω) Ω T A P
  haveI : IsDomain ((A ⧸ P) ⊗[Ω] T) := isDomain_tensor_of_isDomain Ω (A ⧸ P) T
  haveI : IsDomain ((A ⊗[Ω] T) ⧸ P.map (algebraMap A (A ⊗[Ω] T))) :=
    e.symm.toMulEquiv.isDomain _
  exact (Ideal.Quotient.isDomain_iff_prime _).1 this

theorem tensor_ext_comap (Ω : Type u) [Field Ω] (T : Type u) [Field T]
    [Algebra Ω T] (A : Type u) [CommRing A] [Algebra Ω A] (P : Ideal A) :
    (P.map (algebraMap A (A ⊗[Ω] T))).comap (algebraMap A (A ⊗[Ω] T)) = P := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro x hx
  let e := Algebra.TensorProduct.quotientTensorEquiv (R := Ω) Ω T A P
  have h1 : e (Ideal.Quotient.mk P x ⊗ₜ[Ω] 1) = 0 := by
    have : e (Ideal.Quotient.mk P x ⊗ₜ[Ω] 1) =
        Ideal.Quotient.mk (P.map (algebraMap A (A ⊗[Ω] T))) (x ⊗ₜ[Ω] 1) := by
      first | rfl | simp [e]
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have h2 : Ideal.Quotient.mk P x ⊗ₜ[Ω] (1 : T) = 0 := e.injective (by rw [h1, map_zero])
  have h3 : Ideal.Quotient.mk P x = 0 := by
    have := Algebra.TensorProduct.includeLeft_injective (R := Ω) (S := Ω) (A := A ⧸ P) (B := T)
      (algebraMap Ω T).injective
    exact this (by simpa using h2)
  exact Ideal.Quotient.eq_zero_iff_mem.1 h3

section MvPoly

variable {σ : Type} (Ω Ω' : Type u) [Field Ω] [Field Ω'] [Algebra Ω Ω']

/-- `MvPolynomial σ Ω ⊗[Ω] Ω' ≃ MvPolynomial σ Ω'` is compatible with `map`. -/
theorem mvPoly_equiv_comp :
    ∃ ε : (MvPolynomial σ Ω ⊗[Ω] Ω') ≃+* MvPolynomial σ Ω',
      MvPolynomial.map (algebraMap Ω Ω') = (ε : _ →+* _).comp (algebraMap (MvPolynomial σ Ω)
          (MvPolynomial σ Ω ⊗[Ω] Ω')) := by
  refine ⟨(Algebra.TensorProduct.comm Ω (MvPolynomial σ Ω) Ω').toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv Ω Ω').toRingEquiv, RingHom.ext fun p => ?_⟩
  simp [Algebra.TensorProduct.algebraMap_apply, MvPolynomial.algebraTensorAlgEquiv_tmul]

theorem map_isPrime [IsAlgClosed Ω] (P : Ideal (MvPolynomial σ Ω)) [P.IsPrime] :
    (P.map (MvPolynomial.map (algebraMap Ω Ω'))).IsPrime := by
  obtain ⟨ε, h3⟩ := mvPoly_equiv_comp (σ := σ) Ω Ω'
  have h1 := tensor_ext_isPrime Ω Ω' (MvPolynomial σ Ω) P
  have h2 : P.map (MvPolynomial.map (algebraMap Ω Ω')) =
      (P.map (algebraMap (MvPolynomial σ Ω) (MvPolynomial σ Ω ⊗[Ω] Ω'))).map (ε : _ →+* _) := by
    rw [Ideal.map_map, ← h3]
  rw [h2]
  exact Ideal.map_isPrime_of_equiv ε

theorem map_comap (P : Ideal (MvPolynomial σ Ω)) :
    (P.map (MvPolynomial.map (algebraMap Ω Ω'))).comap (MvPolynomial.map (algebraMap Ω Ω')) =
      P := by
  obtain ⟨ε, h3⟩ := mvPoly_equiv_comp (σ := σ) Ω Ω'
  have h2 : P.map (MvPolynomial.map (algebraMap Ω Ω')) =
      (P.map (algebraMap (MvPolynomial σ Ω) (MvPolynomial σ Ω ⊗[Ω] Ω'))).map (ε : _ →+* _) := by
    rw [Ideal.map_map, ← h3]
  ext x
  have hx : MvPolynomial.map (algebraMap Ω Ω') x =
      ε (algebraMap (MvPolynomial σ Ω) (MvPolynomial σ Ω ⊗[Ω] Ω') x) := by
    rw [h3]; rfl
  rw [Ideal.mem_comap, h2, hx]
  have h4 : ε (algebraMap (MvPolynomial σ Ω) (MvPolynomial σ Ω ⊗[Ω] Ω') x) ∈
      (P.map (algebraMap (MvPolynomial σ Ω) (MvPolynomial σ Ω ⊗[Ω] Ω'))).map (ε : _ →+* _) ↔
      algebraMap (MvPolynomial σ Ω) (MvPolynomial σ Ω ⊗[Ω] Ω') x ∈
        P.map (algebraMap (MvPolynomial σ Ω) (MvPolynomial σ Ω ⊗[Ω] Ω')) := by
    exact (Ideal.mem_map_of_equiv ε _).trans
      ⟨fun ⟨y, hy, hyx⟩ => ε.injective hyx ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  rw [h4]
  exact SetLike.ext_iff.1 (tensor_ext_comap Ω Ω' _ P) x

end MvPoly

end KLOS.Chow.N1.Calc.BaseChange

end
