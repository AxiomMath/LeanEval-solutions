module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField

set_option maxSynthPendingDepth 3

/-!
# Separable closure of `k` in residue fields, along morphisms of `k`-schemes

For a `k`-scheme `f : X ⟶ Spec k` the residue field `κ(x)` is a `k`-algebra
(`resAlg f x`, the structure used in Stacks 054Q, `geometricallyIrreducible_tfae_functionField`).
For `h : A ⟶ X` the residue field map `κ(h a) → κ(a)` is a `k`-algebra homomorphism, so triviality of
the separable closure of `k` passes along it.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.FreshPair

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The `k`-algebra structure on the residue field of a `k`-scheme. -/
@[instance_reducible]
def resAlg (f : X ⟶ Spec (.of k)) (x : X) : Algebra k (X.residueField x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra

/-- The residue field map of a morphism of `k`-schemes is `k`-linear. -/
def residueAlgHom (f : X ⟶ Spec (.of k)) {A : Scheme.{u}} (h : A ⟶ X) (a : A) :
    @AlgHom k (X.residueField (h a)) (A.residueField a) _ _ _ (resAlg f (h a))
      (resAlg (h ≫ f) a) := by
  letI := resAlg f (h a)
  letI := resAlg (h ≫ f) a
  exact { (h.residueFieldMap a).hom with
    commutes' := fun r => by
      have := Scheme.Γevaluation_naturality_apply h a
        (f.appTop ((Scheme.ΓSpecIso (.of k)).inv r))
      exact this }

theorem residueAlgHom_injective (f : X ⟶ Spec (.of k)) {A : Scheme.{u}} (h : A ⟶ X) (a : A) :
    Function.Injective (residueAlgHom f h a) :=
  (h.residueFieldMap a).hom.injective

theorem separableClosure_residue_down (f : X ⟶ Spec (.of k)) {A : Scheme.{u}} (h : A ⟶ X) (a : A)
    (x : X) (e : h a = x)
    (hA : @separableClosure k (A.residueField a) _ _ (resAlg (h ≫ f) a) = ⊥) :
    @separableClosure k (X.residueField x) _ _ (resAlg f x) = ⊥ := by
  subst e
  letI := resAlg f (h a)
  letI := resAlg (h ≫ f) a
  rw [eq_bot_iff]
  intro y hy
  have hsep : IsSeparable k y := (mem_separableClosure_iff.1 hy)
  have hsep' : IsSeparable k (residueAlgHom f h a y) :=
    IsSeparable.map (residueAlgHom f h a) (residueAlgHom_injective f h a) hsep
  have hmem : residueAlgHom f h a y ∈ separableClosure k (A.residueField a) :=
    mem_separableClosure_iff.2 hsep'
  rw [hA] at hmem
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 hmem
  refine Algebra.mem_bot.2 ⟨c, ?_⟩
  apply residueAlgHom_injective f h a
  rw [← hc]
  exact (residueAlgHom f h a).commutes c

theorem separableClosure_residue_up (f : X ⟶ Spec (.of k)) {A : Scheme.{u}} (h : A ⟶ X) (a : A)
    (hs : Function.Surjective (h.residueFieldMap a).hom) (x : X) (e : h a = x)
    (hX : @separableClosure k (X.residueField x) _ _ (resAlg f x) = ⊥) :
    @separableClosure k (A.residueField a) _ _ (resAlg (h ≫ f) a) = ⊥ := by
  subst e
  letI := resAlg f (h a)
  letI := resAlg (h ≫ f) a
  rw [eq_bot_iff]
  intro y hy
  have hsep : IsSeparable k y := (mem_separableClosure_iff.1 hy)
  obtain ⟨z, rfl⟩ := hs y
  have hsz : IsSeparable k z := (isSeparable_map_iff (residueAlgHom f h a) (residueAlgHom_injective f h a)).1 hsep
  have hmem : z ∈ separableClosure k (X.residueField (h a)) := mem_separableClosure_iff.2 hsz
  rw [hX] at hmem
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 hmem
  refine Algebra.mem_bot.2 ⟨c, ?_⟩
  rw [← hc]
  exact ((residueAlgHom f h a).commutes c).symm

theorem residueFieldMap_surjective_of_stalk {A : Scheme.{u}} (h : A ⟶ X) (a : A)
    (hs : Function.Surjective (h.stalkMap a).hom) : Function.Surjective (h.residueFieldMap a).hom := by
  intro y
  obtain ⟨s, rfl⟩ := A.residue_surjective a y
  obtain ⟨t, rfl⟩ := hs s
  refine ⟨X.residue (h a) t, ?_⟩
  have := Scheme.residue_residueFieldMap h a
  exact congrArg (fun φ => φ.hom t) this

end KLOS.FreshPair

end
