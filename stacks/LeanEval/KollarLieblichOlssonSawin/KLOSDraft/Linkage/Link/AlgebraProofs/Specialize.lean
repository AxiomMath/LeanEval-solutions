module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Specialisation of two distinct elements of a field to a number field (Nullstellensatz)
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Link.Spec

theorem exists_field_quotient (R : Type u) [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
    [Nontrivial R] :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra ℚ F) (_ : Module.Finite ℚ F) (θ : R →ₐ[ℚ] F),
      Function.Surjective θ := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  letI : Field (R ⧸ M) := Ideal.Quotient.field M
  haveI : Algebra.FiniteType ℚ (R ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ M) Ideal.Quotient.mk_surjective
  haveI : Module.Finite ℚ (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ M)
  exact ⟨R ⧸ M, inferInstance, inferInstance, inferInstance, Ideal.Quotient.mkₐ ℚ M,
    Ideal.Quotient.mk_surjective⟩

theorem exists_numberField (L : Type u) [Field L] [CharZero L] (a b : L) (hab : a ≠ b) :
    ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (a' b' : F), a' ≠ b' ∧
      ∀ (m : ℕ) (c : Fin m → ℚ) (p q : Fin m → ℕ),
        (∏ i, (a - (c i : L)) ^ p i) * (∏ i, (b - (c i : L)) ^ q i) =
          (∏ i, (b - (c i : L)) ^ p i) * (∏ i, (a - (c i : L)) ^ q i) →
        (∏ i, (a' - (c i : F)) ^ p i) * (∏ i, (b' - (c i : F)) ^ q i) =
          (∏ i, (b' - (c i : F)) ^ p i) * (∏ i, (a' - (c i : F)) ^ q i) := by
  classical
  let A0 : Subalgebra ℚ L := Algebra.adjoin ℚ {a, b, (a - b)⁻¹}
  haveI : Algebra.FiniteType ℚ A0 := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨{a, b, (a - b)⁻¹}, by simp [A0]⟩
  obtain ⟨F, hF, hAlg, hfin, θ, hθ⟩ := exists_field_quotient A0
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have e : hAlg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst e
  have ha : a ∈ A0 := Algebra.subset_adjoin (by simp)
  have hb : b ∈ A0 := Algebra.subset_adjoin (by simp)
  have hab' : (a - b)⁻¹ ∈ A0 := Algebra.subset_adjoin (by simp)
  refine ⟨F, hF, ⟨⟩, θ ⟨a, ha⟩, θ ⟨b, hb⟩, ?_, ?_⟩
  · intro h
    have h1 : θ (⟨a, ha⟩ - ⟨b, hb⟩) = 0 := by rw [map_sub, h, sub_self]
    have h2 : (⟨a, ha⟩ - ⟨b, hb⟩ : A0) * ⟨(a - b)⁻¹, hab'⟩ = 1 := by
      apply Subtype.ext
      simp [mul_inv_cancel₀ (sub_ne_zero.2 hab)]
    have := congrArg θ h2
    rw [map_mul, h1, zero_mul, map_one] at this
    exact zero_ne_one this
  · intro m c p q h
    have h' : ((∏ i, (⟨a, ha⟩ - (algebraMap ℚ A0 (c i))) ^ p i) * (∏ i, (⟨b, hb⟩ - (algebraMap ℚ A0 (c i))) ^ q i) : A0) =
        (∏ i, (⟨b, hb⟩ - (algebraMap ℚ A0 (c i))) ^ p i) * (∏ i, (⟨a, ha⟩ - (algebraMap ℚ A0 (c i))) ^ q i) := by
      apply Subtype.ext
      simpa using h
    have := congrArg θ h'
    simpa [map_prod, map_pow, map_sub, map_mul, map_ratCast] using this

end KLOS.Link.Spec

end
