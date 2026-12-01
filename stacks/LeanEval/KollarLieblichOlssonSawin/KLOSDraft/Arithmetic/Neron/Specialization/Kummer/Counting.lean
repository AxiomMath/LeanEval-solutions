module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.KummerParts

set_option maxSynthPendingDepth 3

/-!
# Counting lemma for the Kummer ring (reduction of homomorphisms is bijective)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.KR

variable {A : Type u} [CommRing A]

/-- `A`-algebra homs `C → L` are the ring homs extending `algebraMap A L`. -/
def algHomEquiv (C : Type u) [CommRing C] [Algebra A C] (L : Type u) [CommRing L] [Algebra A L] :
    (C →ₐ[A] L) ≃ {ρ : C →+* L // ρ.comp (algebraMap A C) = algebraMap A L} where
  toFun φ := ⟨φ.toRingHom, RingHom.ext fun a => φ.commutes a⟩
  invFun ρ := { ρ.1 with commutes' := fun a => congrArg (fun g => g a) ρ.2 }
  left_inv φ := by ext; rfl
  right_inv ρ := by ext; rfl

/-- If `C` is finite étale of rank `r` over a domain `A` and has exactly `r` homomorphisms to a
domain `B`, then reducing along `q : B → L` (`L` a field) is a bijection `Hom(C, B) → Hom(C, L)`. -/
theorem reduction_bijective [IsDomain A] (C : Type u) [CommRing C] [Algebra A C]
    [Module.Finite A C] [Algebra.Etale A C] {B : Type u} [CommRing B] [IsDomain B] [Algebra A B]
    (hcard : Nat.card (C →ₐ[A] B) = Module.finrank A C) {L : Type u} [Field L] [Algebra A L]
    (q : B →ₐ[A] L) : Function.Bijective (fun φ : C →ₐ[A] B => q.comp φ) := by
  have hfin : Finite (C →ₐ[A] L) :=
    haveI := finite_homs (A := A) C L (algebraMap A L)
    Finite.of_equiv _ (algHomEquiv C L).symm
  have hle : Nat.card (C →ₐ[A] L) ≤ Module.finrank A C := by
    rw [Nat.card_congr (algHomEquiv C L)]
    exact card_homs_le_finrank C L (algebraMap A L)
  have hinj : Function.Injective (fun φ : C →ₐ[A] B => q.comp φ) := by
    intro f g h
    exact algHom_eq_of_comp_eq C f g L q.toRingHom (by
      have := congrArg AlgHom.toRingHom h
      simp only [AlgHom.comp_toRingHom] at this
      exact this)
  exact hinj.bijective_of_nat_card_le (hcard ▸ hle)

end KLOS.Neron.Spec.KR

end
