module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.NoetherNormalization

set_option maxSynthPendingDepth 3

/-!
# Uncountably many maximal ideals (algebraic input of N-U3)

A finitely generated domain over an uncountable field which is not a field has uncountably many
maximal ideals (Noether normalization and lying over).
-/

@[expose] public noncomputable section

open MvPolynomial

universe u

namespace KLOS.Pcore

theorem not_countable_maximal {k B : Type u} [Field k] [Uncountable k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (hB : ¬ IsField B) :
    ¬ Set.Countable {M : Ideal B | M.IsMaximal} := by
  intro hc
  obtain ⟨s, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg k B
  letI : Algebra (MvPolynomial (Fin s) k) B := g.toRingHom.toAlgebra
  haveI : Module.Finite (MvPolynomial (Fin s) k) B := hgfin
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) B := inferInstance
  have hs : s ≠ 0 := by
    rintro rfl
    have hF : IsField (MvPolynomial (Fin 0) k) :=
      (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingEquiv.toMulEquiv.isField (Field.toIsField k)
    exact hB (isField_of_isIntegral_of_isField' hF)
  let i0 : Fin s := ⟨0, Nat.pos_of_ne_zero hs⟩
  let φ : k → (MvPolynomial (Fin s) k →ₐ[k] k) := fun a => aeval (fun j => if j = i0 then a else 0)
  have hφsurj : ∀ a, Function.Surjective (φ a) := fun a b => ⟨C b, by simp [φ]⟩
  have hmax : ∀ a, (RingHom.ker (φ a)).IsMaximal := fun a =>
    RingHom.ker_isMaximal_of_surjective _ (hφsurj a)
  have hker : RingHom.ker (algebraMap (MvPolynomial (Fin s) k) B) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hginj
  have hex : ∀ a, ∃ Q : Ideal B, Q.IsMaximal ∧
      Q.comap (algebraMap (MvPolynomial (Fin s) k) B) = RingHom.ker (φ a) := fun a => by
    haveI := hmax a
    exact Ideal.exists_ideal_over_maximal_of_isIntegral _ (by rw [hker]; exact bot_le)
  choose Q hQmax hQc using hex
  have hinj : Function.Injective Q := by
    intro a b hab
    have h1 : X i0 - C a ∈ RingHom.ker (φ a) := by simp [φ, RingHom.mem_ker]
    rw [← hQc a, hab, hQc b, RingHom.mem_ker] at h1
    simpa [φ, sub_eq_zero, eq_comm] using h1
  have hcu : (Set.univ : Set k).Countable :=
    Set.MapsTo.countable_of_injOn (f := Q) (t := {M : Ideal B | M.IsMaximal})
      (fun a _ => hQmax a) hinj.injOn hc
  exact not_countable (Set.countable_univ_iff.mp hcu)

end KLOS.Pcore

end
