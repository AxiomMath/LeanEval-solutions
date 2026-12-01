module

public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Noetherian.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.CommClassesSimple

/-!
# Structure of semisimple modules: `V ≅ Π_{(c,a)} T_c`
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.CommClasses

open Module

variable (R : Type) [Ring R] (V : Type) [AddCommGroup V] [Module R V]

/-- A decomposition of a module `V` as a product of copies of pairwise non-isomorphic simple
submodules `T c`, each occurring `μ c` times, such that every simple submodule is isomorphic to
some `T c`. -/
structure Decomp where
  /-- the set of isomorphism classes -/
  C : Type
  [fin : Fintype C]
  /-- representatives -/
  T : C → Submodule R V
  simple : ∀ c, IsSimpleModule R (T c)
  /-- multiplicities -/
  μ : C → ℕ
  θ : V ≃ₗ[R] (Π x : (Σ c, Fin (μ c)), T x.1)
  noniso : ∀ c c', Nonempty (T c ≃ₗ[R] T c') → c = c'
  cover : ∀ U : Submodule R V, IsSimpleModule R U → ∃ c, Nonempty (U ≃ₗ[R] T c)

theorem nonempty_decomp [IsSemisimpleModule R V] [IsNoetherian R V] : Nonempty (Decomp R V) := by
  classical
  let Cc := isotypicComponents R V
  haveI : Fintype Cc := Fintype.ofFinite _
  have hex : ∀ c : Cc, ∃ (n : ℕ) (S : Submodule R V), S ≤ c.1 ∧ IsSimpleModule R S ∧
      Nonempty (c.1 ≃ₗ[R] Fin n → S) := by
    intro c
    have h := (mem_isotypicComponents_iff.1 c.2).1
    obtain ⟨n, _, S, hS, hSS, e⟩ := h.submodule_linearEquiv_fun
    exact ⟨n, S, hS, hSS, e⟩
  choose n S hSle hSsimple e using hex
  have hind : iSupIndep (fun c : Cc => c.1) := (sSupIndep_iff _).1 (sSupIndep_isotypicComponents R V)
  have htop : ⨆ c : Cc, c.1 = ⊤ := by
    rw [← sSup_eq_iSup' ]; exact sSup_isotypicComponents R V
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let e1 : (DirectSum Cc (fun c : Cc => c.1)) ≃ₗ[R] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun c : Cc => c.1)) hint
  let e2 := DirectSum.linearEquivFunOnFintype R Cc (fun c : Cc => c.1)
  let e3 : (Π c : Cc, c.1) ≃ₗ[R] Π c : Cc, (Fin (n c) → S c) :=
    LinearEquiv.piCongrRight fun c => (e c).some
  let e4 := LinearEquiv.piCurry R (fun (c : Cc) (_ : Fin (n c)) => S c)
  refine ⟨⟨Cc, S, hSsimple, n, ?_, ?_, ?_⟩⟩
  · exact e1.symm.trans (e2.trans (e3.trans e4.symm))
  · intro c c' ⟨φ⟩
    haveI := hSsimple c
    haveI := hSsimple c'
    refine Subtype.ext ?_
    rw [eq_isotypicComponent_of_le c.2 (hSle c), eq_isotypicComponent_of_le c'.2 (hSle c')]
    exact φ.isotypicComponent_eq
  · intro U hU
    have hc : isotypicComponent R V U ∈ isotypicComponents R V := ⟨U, hU, rfl⟩
    refine ⟨⟨_, hc⟩, ?_⟩
    haveI := hSsimple ⟨_, hc⟩
    have hIso := (mem_isotypicComponents_iff.1 hc).1
    have h1 := (isIsotypic_submodule_iff.1 hIso) U (Submodule.le_isotypicComponent U)
    exact ⟨((isIsotypicOfType_submodule_iff.1 h1) _ (hSle ⟨_, hc⟩)).some.symm⟩

end NikolovSegal.MS.PSL.CommClasses
