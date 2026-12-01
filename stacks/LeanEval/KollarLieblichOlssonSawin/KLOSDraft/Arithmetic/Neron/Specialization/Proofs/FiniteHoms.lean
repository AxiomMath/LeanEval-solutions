module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Finiteness of extensions of a homomorphism to a field

If `C` is a finite `A`-algebra and `ψ : A → L` a ring map to a field, then there are only
finitely many ring maps `C → L` extending `ψ`.

## Main results
* `KLOS.Neron.Spec.Proofs.finite_homs` : the set of extensions `ρ : C →+* L` of `ψ` is finite.
-/

@[expose] public noncomputable section

namespace KLOS.Neron.Spec.Proofs

theorem finite_homs {A : Type*} [CommRing A] (C : Type*) [CommRing C] [Algebra A C]
    [Module.Finite A C] (L : Type*) [Field L] (ψ : A →+* L) :
    Finite {ρ : C →+* L // ρ.comp (algebraMap A C) = ψ} := by
  letI : Algebra A L := ψ.toAlgebra
  have hli := linearIndependent_toLinearMap A C L
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := C)
  haveI : Module.Finite L (C →ₗ[A] L) := by
    let φ : (C →ₗ[A] L) →ₗ[L] (s → L) :=
      { toFun := fun f x => f x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine Module.Finite.of_injective φ fun f g h => ?_
    exact LinearMap.ext_on hs fun x hx => congrFun h ⟨x, hx⟩
  haveI := hli.finite
  have hc : ∀ (ρ : {ρ : C →+* L // ρ.comp (algebraMap A C) = ψ}) (a : A),
      ρ.1 (algebraMap A C a) = algebraMap A L a := fun ρ a => congrArg (fun g => g a) ρ.2
  let f : {ρ : C →+* L // ρ.comp (algebraMap A C) = ψ} → (C →ₐ[A] L) := fun ρ =>
    { ρ.1 with commutes' := hc ρ }
  refine Finite.of_injective f fun ρ σ h => Subtype.ext (RingHom.ext fun x => ?_)
  exact congrArg (fun g : C →ₐ[A] L => g x) h

end KLOS.Neron.Spec.Proofs

end
