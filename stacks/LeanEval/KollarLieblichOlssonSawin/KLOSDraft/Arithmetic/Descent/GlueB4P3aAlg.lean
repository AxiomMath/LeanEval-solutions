module

public import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine
public import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P3a: algebra of trivialising sections and their pullbacks
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct ChangeOfRings

universe u

namespace KLOS.Descent.Glue

theorem bijective_tmul_of_bijective_smul {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (a : M) (h : Function.Bijective fun c : A => c • a) :
    Function.Bijective fun t : B => t ⊗ₜ[A] a := by
  let ℓ : A ≃ₗ[A] M := LinearEquiv.ofBijective (LinearMap.toSpanSingleton A M a) h
  let e : B ≃ₗ[B] B ⊗[A] M :=
    (TensorProduct.AlgebraTensorModule.rid A B B).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) ℓ)
  have : (fun t : B => t ⊗ₜ[A] a) = e := by
    funext t
    have hℓ : ℓ 1 = a := (one_smul A a :)
    simp [e, hℓ]
  rw [this]
  exact e.bijective

theorem bijective_mul_right_of_mul_eq_one {R : Type*} [CommRing R] (w w' : R) (h : w * w' = 1) :
    Function.Bijective fun c : R => c * w :=
  ⟨fun x y hxy => by
    have := congrArg (· * w') hxy
    simpa [mul_assoc, h] using this,
   fun y => ⟨y * w', by simp [mul_assoc, mul_comm w' w, h]⟩⟩

/-- the pullback of a section, with the type `Γ(f^*F, V)` visible to instance search. -/
abbrev pbSec {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) {U : X.Opens} (V : Y.Opens)
    (hVU : V ≤ f ⁻¹ᵁ U) (a : Γ(F, U)) : Γ((Scheme.Modules.pullback f).obj F, V) :=
  Scheme.Modules.pullbackSection f F U V hVU a

/-- **Pulling back a basis of the sections over an affine open.** -/
theorem bijective_smul_pullbackSection {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules)
    [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (a : Γ(F, U)) (h : Function.Bijective fun c : Γ(X, U) => c • a) :
    Function.Bijective fun t : Γ(Y, V) =>
      t • pbSec f F V hVU a := by
  letI : Algebra Γ(X, U) Γ(Y, V) := (f.appLE U V hVU).hom.toAlgebra
  have h1 : Function.Bijective fun t : Γ(Y, V) => t ⊗ₜ[Γ(X, U)] a :=
    bijective_tmul_of_bijective_smul a h
  have h2 : Function.Bijective (affinePullbackSectionsBaseChangeIso f F hU hV hVU).hom :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have h1' : Function.Bijective fun t : Γ(Y, V) =>
      (t ⊗ₜ[Γ(X, U), (f.appLE U V hVU).hom] a :
        ((ModuleCat.extendScalars (f.appLE U V hVU).hom).obj (ModuleCat.of Γ(X, U) Γ(F, U)))) := h1
  have key : ∀ t : Γ(Y, V),
      (affinePullbackSectionsBaseChangeIso f F hU hV hVU).hom
        (t ⊗ₜ[Γ(X, U), (f.appLE U V hVU).hom] a) = t • pbSec f F V hVU a := fun t => by
    rw [affinePullbackSectionsBaseChangeIso_tmul, affinePullbackSectionsBaseChangeIso_one_tmul]
  have : (fun t : Γ(Y, V) => t • pbSec f F V hVU a) =
      (affinePullbackSectionsBaseChangeIso f F hU hV hVU).hom ∘ fun t : Γ(Y, V) =>
        (t ⊗ₜ[Γ(X, U), (f.appLE U V hVU).hom] a :
          ((ModuleCat.extendScalars (f.appLE U V hVU).hom).obj
            (ModuleCat.of Γ(X, U) Γ(F, U)))) := funext fun t => (key t).symm
  rw [this]
  exact h2.comp h1'

end KLOS.Descent.Glue

end
