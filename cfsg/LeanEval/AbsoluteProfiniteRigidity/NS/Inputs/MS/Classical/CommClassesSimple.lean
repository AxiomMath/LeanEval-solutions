module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.CommClassesKey
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.CommClassesBlock

/-!
# Simple modules: the commutant is a field, Schur's lemma for `IsLin`
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.CommClasses

open Module

variable {R : Type} [Ring R] {K : Type} [Field K]

/-- The `K`-space of `K`-linear maps `M → N` commuting with `R`. -/
def linHom (K : Type) [Field K] (R : Type) [Ring R] (M N : Type) [AddCommGroup M] [Module K M]
    [Module R M] [AddCommGroup N] [Module K N] [Module R N] [SMulCommClass R K N] :
    Submodule K (M →ₗ[K] N) where
  carrier := {f | IsLin R f}
  zero_mem' := fun r m => by simp
  add_mem' {f g} hf hg := fun r m => by simp [hf r m, hg r m]
  smul_mem' c f hf := fun r m => by simp [hf r m, (smul_comm r c (f m)).symm]


variable {A : Type} [AddCommGroup A] [Module K A] [Module R A] [SMulCommClass R K A]

/-- The commutant of `R` in `End_K A`, as a subalgebra. -/
def linSubalg (R : Type) [Ring R] {K : Type} [Field K] (A : Type) [AddCommGroup A] [Module K A]
    [Module R A] [SMulCommClass R K A] : Subalgebra K (Module.End K A) where
  carrier := {f | IsLin R f}
  add_mem' {f g} hf hg := (linHom K R A A).add_mem hf hg
  zero_mem' := (linHom K R A A).zero_mem
  mul_mem' {f g} hf hg := fun r m => by
    show f (g (r • m)) = r • f (g m)
    rw [show g (r • m) = r • g m from hg r m]; exact hf r _
  one_mem' := fun r m => rfl
  algebraMap_mem' c := fun r m => by
    show c • (r • m) = r • (c • m)
    exact (smul_comm r c m).symm

theorem mem_linSubalg {f : Module.End K A} : f ∈ linSubalg (K := K) R A ↔ IsLin R f := Iff.rfl

/-- An `R`-linear map `K`-linear between simple modules is zero or bijective. -/
theorem isLin_bijective_or_eq_zero {B : Type} [AddCommGroup B] [Module K B] [Module R B]
    [SMulCommClass R K B] [IsSimpleModule R A] [IsSimpleModule R B] (f : B →ₗ[K] A)
    (hf : IsLin R f) : Function.Bijective f ∨ f = 0 := by
  let g : B →ₗ[R] A := { toFun := f, map_add' := f.map_add, map_smul' := hf }
  rcases LinearMap.bijective_or_eq_zero g with h | h
  · exact Or.inl h
  · right; ext x; exact congrArg (fun k => k x) h

theorem isField_linSubalg [Finite K] [Module.Finite K A] [IsSimpleModule R A] :
    IsField (linSubalg (K := K) R A) := by
  haveI : Nontrivial A := IsSimpleModule.nontrivial R A
  haveI : Finite A := Module.finite_of_finite K
  haveI : Finite (Module.End K A) := Module.finite_of_finite K
  haveI : Finite (linSubalg (K := K) R A) := Finite.of_injective _ Subtype.val_injective
  haveI : NoZeroDivisors (linSubalg (K := K) R A) := by
    refine ⟨fun {a b} hab => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    have ha' : (a : Module.End K A) ≠ 0 := fun h => ha (Subtype.ext h)
    have hb' : (b : Module.End K A) ≠ 0 := fun h => hb (Subtype.ext h)
    rcases isLin_bijective_or_eq_zero (R := R) (K := K) (A := A) (a : Module.End K A) a.2 with h | h
    · have : (a : Module.End K A) * b = 0 := congrArg Subtype.val hab
      apply hb'
      ext x
      have := congrArg (fun k => k x) this
      exact h.1 (by simpa using this)
    · exact ha' h
  haveI : IsDomain (linSubalg (K := K) R A) := { }
  exact Finite.isDomain_to_isField _


theorem finrank_linSubalg : finrank K (linSubalg (K := K) R A) = finrank K (linHom K R A A) := rfl

/-- Simple modules with the same `K`-dimension and the same commutant dimension are related by a
`K`-isomorphism intertwining the linearity predicates. -/
theorem exists_conj_simple [Finite K] {R' : Type} [Ring R'] {A' : Type} [AddCommGroup A']
    [Module K A'] [Module R' A'] [SMulCommClass R' K A']
    [Module.Finite K A] [IsSimpleModule R A] [Module.Finite K A'] [IsSimpleModule R' A']
    (hd : finrank K A = finrank K A') (he : finrank K (linHom K R A A) = finrank K (linHom K R' A' A')) :
    ∃ ψ : A ≃ₗ[K] A', ∀ h : A →ₗ[K] A,
      IsLin R h ↔ IsLin R' (ψ.toLinearMap ∘ₗ h ∘ₗ ψ.symm.toLinearMap) := by
  obtain ⟨ψ, hψ⟩ := exists_conj_field_subalgebra K A A' (linSubalg (K := K) R A)
    (linSubalg (K := K) R' A') isField_linSubalg isField_linSubalg
    (by rw [finrank_linSubalg, finrank_linSubalg]; exact he) hd
  exact ⟨ψ, fun h => hψ h⟩

/-- Between non-isomorphic simple modules, the only linear map is zero. -/
theorem isLin_iff_eq_zero_of_not_iso {B : Type} [AddCommGroup B] [Module K B] [Module R B]
    [SMulCommClass R K B] [IsSimpleModule R A] [IsSimpleModule R B]
    (hne : ¬ Nonempty (B ≃ₗ[R] A)) (f : B →ₗ[K] A) : IsLin R f ↔ f = 0 := by
  constructor
  · intro hf
    rcases isLin_bijective_or_eq_zero (R := R) (K := K) f hf with h | h
    · exfalso; apply hne
      exact ⟨{ LinearEquiv.ofBijective
        ({ toFun := f, map_add' := f.map_add, map_smul' := hf } : B →ₗ[R] A) h with }⟩
    · exact h
  · rintro rfl r m; simp

theorem isLin_conj_not_iso {R' : Type} [Ring R'] {A B A' B' : Type} [AddCommGroup A] [Module K A]
    [Module R A] [SMulCommClass R K A] [AddCommGroup B] [Module K B] [Module R B]
    [SMulCommClass R K B] [AddCommGroup A'] [Module K A'] [Module R' A'] [SMulCommClass R' K A']
    [AddCommGroup B'] [Module K B'] [Module R' B'] [SMulCommClass R' K B']
    [IsSimpleModule R A] [IsSimpleModule R B] [IsSimpleModule R' A'] [IsSimpleModule R' B']
    (hne : ¬ Nonempty (B ≃ₗ[R] A)) (hne' : ¬ Nonempty (B' ≃ₗ[R'] A'))
    (ψA : A ≃ₗ[K] A') (ψB : B ≃ₗ[K] B') (h : B →ₗ[K] A) :
    IsLin R h ↔ IsLin R' (ψA.toLinearMap ∘ₗ h ∘ₗ ψB.symm.toLinearMap) := by
  rw [isLin_iff_eq_zero_of_not_iso hne, isLin_iff_eq_zero_of_not_iso hne']
  constructor
  · rintro rfl; ext; simp
  · intro h0
    ext x
    have := congrArg (fun k => k (ψB x)) h0
    simpa using this

end NikolovSegal.MS.PSL.CommClasses
