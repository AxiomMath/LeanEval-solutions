module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
`GL(V)` acts transitively on linearly independent pairs.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem sumExtend_inl' {ι : Type*} (v : ι → V) (hs : LinearIndependent K v) (i : ι) :
    Basis.sumExtend hs (Sum.inl i) = v i := by
  simp [Basis.sumExtend]
  rfl

theorem exists_equiv_pair {u z c y : V} (h : LinearIndependent K ![u, z])
    (h' : LinearIndependent K ![c, y]) :
    ∃ P : V ≃ₗ[K] V, P u = c ∧ P z = y := by
  let b1 := Basis.sumExtend h
  let b2 := Basis.sumExtend h'
  haveI : Finite (Fin 2 ⊕ ↑(Basis.sumExtendIndex h)) := Module.Finite.finite_basis b1
  haveI : Finite (Fin 2 ⊕ ↑(Basis.sumExtendIndex h')) := Module.Finite.finite_basis b2
  haveI : Finite ↑(Basis.sumExtendIndex h) := Finite.of_injective (Sum.inr (α := Fin 2)) Sum.inr_injective
  haveI : Finite ↑(Basis.sumExtendIndex h') := Finite.of_injective (Sum.inr (α := Fin 2)) Sum.inr_injective
  have hc : Nat.card ↑(Basis.sumExtendIndex h) = Nat.card ↑(Basis.sumExtendIndex h') := by
    have e1 := Module.finrank_eq_nat_card_basis b1
    have e2 := Module.finrank_eq_nat_card_basis b2
    rw [Nat.card_sum] at e1 e2
    omega
  obtain ⟨eκ⟩ := Finite.card_eq.mp hc
  refine ⟨b1.equiv b2 (Equiv.sumCongr (Equiv.refl _) eκ), ?_, ?_⟩
  · have := Basis.equiv_apply b1 (Sum.inl 0) b2 (Equiv.sumCongr (Equiv.refl _) eκ)
    have h1 : b1 (Sum.inl 0) = u := by simpa using sumExtend_inl' _ h 0
    have h2 : b2 (Sum.inl 0) = c := by simpa using sumExtend_inl' _ h' 0
    simpa [h1, h2] using this
  · have := Basis.equiv_apply b1 (Sum.inl 1) b2 (Equiv.sumCongr (Equiv.refl _) eκ)
    have h1 : b1 (Sum.inl 1) = z := by simpa using sumExtend_inl' _ h 1
    have h2 : b2 (Sum.inl 1) = y := by simpa using sumExtend_inl' _ h' 1
    simpa [h1, h2] using this

end CFSG.LeanEval.Ore.GLCore
