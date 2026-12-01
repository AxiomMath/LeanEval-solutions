module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: points of a faithfully flat finite algebra over a field, with Galois residue field
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace KLOS.Neron.Spec.R2.L6

/-- A finite extension of a characteristic-zero field embeds in a finite Galois extension. -/
theorem exists_galois_closure {L F : Type u} [Field L] [CharZero L] [Field F] [Algebra L F]
    [FiniteDimensional L F] :
    ∃ (N : Type u) (_ : Field N) (_ : Algebra L N) (_ : FiniteDimensional L N)
      (_ : IsGalois L N), Nonempty (F →ₐ[L] N) := by
  let AC := AlgebraicClosure F
  let f : F →ₐ[L] AC := IsScalarTower.toAlgHom L F AC
  haveI : Algebra.IsSeparable L F := Algebra.IsSeparable.of_integral _ _
  let N := IntermediateField.normalClosure L F AC
  haveI : IsGalois L N := ⟨⟩
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(IntermediateField.inclusion (AlgHom.fieldRange_le_normalClosure f)).comp f.rangeRestrict⟩⟩

/-- A finite faithfully flat `R`-algebra `B` has a point with values in a finite Galois extension
of any field `L` receiving `R` (characteristic `0`). -/
theorem exists_galois_point {R B L : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Module.FaithfullyFlat R B] [Field L] [CharZero L] (ψR : R →+* L) :
    ∃ (L'' : Type u) (_ : Field L'') (_ : Algebra L L'') (_ : FiniteDimensional L L'')
      (_ : IsGalois L L'') (β : B →+* L''),
      β.comp (algebraMap R B) = (algebraMap L L'').comp ψR := by
  letI : Algebra R L := ψR.toAlgebra
  haveI : Nontrivial (L ⊗[R] B) := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (L ⊗[R] B)
  haveI : m.IsMaximal := hm
  letI : Field ((L ⊗[R] B) ⧸ m) := Ideal.Quotient.field m
  haveI : Module.Finite L ((L ⊗[R] B) ⧸ m) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ L m).toLinearMap
      (Ideal.Quotient.mk_surjective)
  obtain ⟨N, _, _, _, _, ⟨ρ⟩⟩ := exists_galois_closure (L := L) (F := (L ⊗[R] B) ⧸ m)
  let g : B →ₐ[R] (L ⊗[R] B) := Algebra.TensorProduct.includeRight
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance,
    (ρ.toRingHom.comp (Ideal.Quotient.mk m)).comp g.toRingHom, ?_⟩
  ext r
  simp
  exact ρ.commutes (ψR r)

/-- Two field extensions `M/L`, `L''/L` with `L''/L` finite have a common field extension `L₃`,
finite over `M`. -/
theorem exists_compositum {L M N : Type u} [Field L] [Field M] [Field N] [Algebra L M]
    [Algebra L N] [Module.Finite L N] :
    ∃ (L₃ : Type u) (_ : Field L₃) (a : M →+* L₃) (b : N →+* L₃),
      a.comp (algebraMap L M) = b.comp (algebraMap L N) ∧
      @Module.Finite M L₃ _ _ a.toAlgebra.toModule := by
  haveI : Nontrivial (M ⊗[L] N) := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (M ⊗[L] N)
  haveI : m.IsMaximal := hm
  letI : Field ((M ⊗[L] N) ⧸ m) := Ideal.Quotient.field m
  let a : M →+* (M ⊗[L] N) ⧸ m :=
    (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeLeftRingHom)
  let b : N →+* (M ⊗[L] N) ⧸ m :=
    (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight (R := L) (A := M) (B := N)).toRingHom
  refine ⟨(M ⊗[L] N) ⧸ m, inferInstance, a, b, ?_, ?_⟩
  · ext x
    simp [a, b, Algebra.TensorProduct.includeLeftRingHom]
  · have e : a.toAlgebra = (Ideal.Quotient.algebra M : Algebra M ((M ⊗[L] N) ⧸ m)) :=
      Algebra.algebra_ext _ _ (fun _ => rfl)
    rw [e]
    haveI : Module.Finite M (M ⊗[L] N) := inferInstance
    exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ M m).toLinearMap
      Ideal.Quotient.mk_surjective

end KLOS.Neron.Spec.R2.L6

end
