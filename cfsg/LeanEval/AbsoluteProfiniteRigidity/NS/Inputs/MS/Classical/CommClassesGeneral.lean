module

public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Dimension counts for semisimple modules over a field-algebra

General lemmas used for `simpleData_mem_dataSet`.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.CommClasses.General

open Module

variable (K : Type*) {R V : Type*} [Field K] [Ring R] [Algebra K R] [AddCommGroup V]
  [Module K V] [Module R V] [IsScalarTower K R V]

open Classical in
theorem finrank_end_dvd (T : Submodule R V) [IsSimpleModule R T] [Module.Finite K V] :
    finrank K (T →ₗ[R] T) ∣ finrank K T := by
  letI : DivisionRing (Module.End R T) := inferInstance
  have := Module.finrank_mul_finrank K (Module.End R T) T
  exact ⟨_, this.symm⟩

/-- `K`-linear equivalence `Hom_R(T, Fin m → T) ≃ (Fin m → End_R T)`. -/
def homPiEquiv (T : Type*) [AddCommGroup T] [Module K T] [Module R T] [IsScalarTower K R T]
    (m : ℕ) : (T →ₗ[R] (Fin m → T)) ≃ₗ[K] (Fin m → (T →ₗ[R] T)) where
  toFun f i := LinearMap.proj i ∘ₗ f
  invFun g := LinearMap.pi g
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp
  left_inv f := by ext; simp
  right_inv g := by ext; simp

/-- Postcomposition identification `Hom_R(T, V) ≃ Hom_R(T, c)` when all maps land in `c`. -/
def homCodEquiv (T : Type*) [AddCommGroup T] [Module K T] [Module R T] [IsScalarTower K R T]
    (c : Submodule R V) (h : ∀ f : T →ₗ[R] V, ∀ t, f t ∈ c) :
    (T →ₗ[R] V) ≃ₗ[K] (T →ₗ[R] c) where
  toFun f := LinearMap.codRestrict c f (h f)
  invFun g := c.subtype ∘ₗ g
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp
  left_inv f := by ext; simp
  right_inv g := by ext; simp

/-- Postcomposition with a linear equivalence, `K`-linearly. -/
def homCongrRight {T N N' : Type*} [AddCommGroup T] [Module K T] [Module R T] [IsScalarTower K R T]
    [AddCommGroup N] [Module K N] [Module R N] [IsScalarTower K R N]
    [AddCommGroup N'] [Module K N'] [Module R N'] [IsScalarTower K R N']
    (e : N ≃ₗ[R] N') : (T →ₗ[R] N) ≃ₗ[K] (T →ₗ[R] N') where
  toFun f := (e : N →ₗ[R] N') ∘ₗ f
  invFun g := (e.symm : N' →ₗ[R] N) ∘ₗ g
  map_add' f g := by ext; simp
  map_smul' a f := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, RingHom.id_apply]
    rw [← algebraMap_smul R a (f x), map_smul, algebraMap_smul]
  left_inv f := by ext; simp
  right_inv g := by ext; simp

instance finite_hom {T N : Type*} [AddCommGroup T] [Module K T] [Module R T]
    [IsScalarTower K R T] [AddCommGroup N] [Module K N] [Module R N] [IsScalarTower K R N]
    [Module.Finite K T] [Module.Finite K N] : Module.Finite K (T →ₗ[R] N) :=
  Module.Finite.of_injective
    ({ toFun := fun f => f.restrictScalars K
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (T →ₗ[R] N) →ₗ[K] (T →ₗ[K] N))
    (fun f g h => by ext x; exact LinearMap.congr_fun h x)

instance finite_submodule (T : Submodule R V) [Module.Finite K V] : Module.Finite K T :=
  Module.Finite.of_injective (T.subtype.restrictScalars K) T.injective_subtype

theorem exists_mult [Module.Finite K V] [IsSemisimpleModule R V] (T : Submodule R V)
    [IsSimpleModule R T] :
    ∃ m : ℕ, finrank K (isotypicComponent R V T) = m * finrank K T ∧
      finrank K (T →ₗ[R] V) = m * finrank K (T →ₗ[R] T) := by
  haveI : Module.Finite R V := Module.Finite.of_restrictScalars_finite K R V
  obtain ⟨m, ⟨e⟩⟩ := (IsIsotypicOfType.isotypicComponent R V (S := T)).linearEquiv_fun
  refine ⟨m, ?_, ?_⟩
  · rw [(e.restrictScalars K).finrank_eq, Module.finrank_pi_fintype]
    simp
  · have h : ∀ f : T →ₗ[R] V, ∀ t, f t ∈ isotypicComponent R V T := by
      intro f t
      rcases f.injective_or_eq_zero with inj | h0
      · exact (le_sSup (s := {m : Submodule R V | Nonempty (m ≃ₗ[R] T)})
          ⟨.symm <| .ofInjective f inj⟩ : LinearMap.range f ≤ _) ⟨t, rfl⟩
      · simp [h0]
    rw [(homCodEquiv K T _ h).finrank_eq, (homCongrRight K e).finrank_eq,
      (homPiEquiv K T m).finrank_eq, Module.finrank_pi_fintype]
    simp

/-- The dimensions of the isotypic components of a semisimple module add up. -/
theorem sum_finrank_isotypicComponents [Module.Finite K V] [IsSemisimpleModule R V]
    [DecidableEq (isotypicComponents R V)] [Fintype (isotypicComponents R V)] :
    ∑ c : isotypicComponents R V, finrank K c.1 = finrank K V := by
  have hind : iSupIndep (fun c : isotypicComponents R V => c.1) :=
    (sSupIndep_iff _).mp (sSupIndep_isotypicComponents R V)
  have htop : ⨆ c : isotypicComponents R V, c.1 = ⊤ :=
    (sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents R V)
  have hI := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let e := LinearEquiv.ofBijective
    (DirectSum.coeLinearMap (fun c : isotypicComponents R V => c.1)) hI
  rw [← (e.restrictScalars K).finrank_eq, Module.finrank_directSum]

/-- Precomposition with a linear equivalence, `K`-linearly. -/
def homCongrLeft {T T' N : Type*} [AddCommGroup T] [Module K T] [Module R T] [IsScalarTower K R T]
    [AddCommGroup T'] [Module K T'] [Module R T'] [IsScalarTower K R T']
    [AddCommGroup N] [Module K N] [Module R N] [IsScalarTower K R N]
    (e : T ≃ₗ[R] T') : (T →ₗ[R] N) ≃ₗ[K] (T' →ₗ[R] N) where
  toFun f := f ∘ₗ (e.symm : T' →ₗ[R] T)
  invFun g := g ∘ₗ (e : T →ₗ[R] T')
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp
  left_inv f := by ext; simp
  right_inv g := by ext; simp

/-- Isomorphic modules have the same dimension, endomorphism dimension and Hom dimension. -/
theorem finrank_congr {T T' N : Type*} [AddCommGroup T] [Module K T] [Module R T]
    [IsScalarTower K R T] [AddCommGroup T'] [Module K T'] [Module R T'] [IsScalarTower K R T']
    [AddCommGroup N] [Module K N] [Module R N] [IsScalarTower K R N]
    (e : T ≃ₗ[R] T') :
    finrank K T = finrank K T' ∧ finrank K (T →ₗ[R] T) = finrank K (T' →ₗ[R] T') ∧
      finrank K (T →ₗ[R] N) = finrank K (T' →ₗ[R] N) :=
  ⟨(e.restrictScalars K).finrank_eq,
   ((homCongrRight K e).trans (homCongrLeft K e)).finrank_eq,
   (homCongrLeft K e).finrank_eq⟩

theorem triple_facts [Module.Finite K V] [IsSemisimpleModule R V] (T : Submodule R V)
    [IsSimpleModule R T] :
    0 < finrank K T ∧ 0 < finrank K (T →ₗ[R] T) ∧ finrank K (T →ₗ[R] T) ∣ finrank K T ∧
      ∃ m : ℕ, 0 < m ∧ finrank K (isotypicComponent R V T) = m * finrank K T ∧
        finrank K (T →ₗ[R] V) = m * finrank K (T →ₗ[R] T) := by
  haveI : Nontrivial T := IsSimpleModule.nontrivial R T
  have hd : 0 < finrank K T := Module.finrank_pos
  have he : 0 < finrank K (T →ₗ[R] T) := Module.finrank_pos
  haveI : Nontrivial (T →ₗ[R] V) :=
    ⟨⟨T.subtype, 0, fun h => by
      obtain ⟨x, hx⟩ := exists_ne (0 : T)
      exact hx (Subtype.ext (LinearMap.congr_fun h x))⟩⟩
  have hh : 0 < finrank K (T →ₗ[R] V) := Module.finrank_pos
  obtain ⟨m, h1, h2⟩ := exists_mult K T
  refine ⟨hd, he, finrank_end_dvd K T, m, ?_, h1, h2⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at h2; omega
  · exact hm

end NikolovSegal.MS.PSL.CommClasses.General
