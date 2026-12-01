module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FrobeniusData
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Trace

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# `FrobeniusData` from cohomology groups living in a higher universe

The compactly supported cohomology `H^i_c(X'_k̄, ℱ_ρ)` is a `ℚ_ℓ`-vector space in `Type 1`
(`ModuleCat.{1} ℚ_[ℓ]`); `FrobeniusData` asks for `V i : Type`.  We transport along a basis
(`V i ≃ₗ Fin (finrank) → E`); traces and characteristic polynomials are conjugation invariant.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CharSum.Assembly

open Module

variable {p : ℕ} [Fact p.Prime]

theorem conj_pow_aux {E : Type*} [Field E] {M N : Type*} [AddCommGroup M] [Module E M]
    [AddCommGroup N] [Module E N] (e : M ≃ₗ[E] N) (f : M →ₗ[E] M) (n : ℕ) :
    (e.conj f) ^ n = e.conj (f ^ n) := by
  induction n with
  | zero => ext x; simp [LinearEquiv.conj_apply]
  | succ n ih =>
    rw [pow_succ, ih]
    ext x
    simp [LinearEquiv.conj_apply, pow_succ, Module.End.mul_apply]

/-- **Universe transport.**  Linear-algebraic data with `V i` in an arbitrary universe gives
`FrobeniusData` (whose `V i` live in `Type`). -/
theorem nonempty_frobeniusData_of_universe {χ ψ : MulChar (ZMod p) ℂ} {E : Type} [Field E]
    (ι : E →+* ℂ) {W : ℤ → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module E (W i)]
    [∀ i, FiniteDimensional E (W i)] (s : Finset ℤ) (F : ∀ i, W i ≃ₗ[E] W i)
    (htr : ∀ n : ℕ, 1 ≤ n →
      ι (∑ i ∈ s, (-1 : E) ^ i * LinearMap.trace E (W i) (((F i : W i →ₗ[E] W i)) ^ n)) =
        liftedSum χ ψ n)
    (hw : ∀ i ∈ s, ∀ z : ℂ, (((F i : W i →ₗ[E] W i)).charpoly.map ι).IsRoot z →
      ‖z‖ ≤ (p : ℝ) ^ ((i : ℝ) / 2))
    (hv : ∀ i ∈ s, i ≠ 2 → finrank E (W i) = 0) : Nonempty (FrobeniusData p χ ψ) := by
  let e : ∀ i, W i ≃ₗ[E] (Fin (finrank E (W i)) → E) := fun i => (Module.finBasis E (W i)).equivFun
  have hF : ∀ i, (((e i).symm.trans ((F i).trans (e i)) :
      (Fin (finrank E (W i)) → E) ≃ₗ[E] (Fin (finrank E (W i)) → E)) :
        (Fin (finrank E (W i)) → E) →ₗ[E] (Fin (finrank E (W i)) → E)) =
      (e i).conj (F i : W i →ₗ[E] W i) := fun i => by
    ext x; simp [LinearEquiv.conj_apply]
  refine ⟨{ E := E
            ι := ι
            V := fun i => (Fin (finrank E (W i)) → E)
            s := s
            F := fun i => (e i).symm.trans ((F i).trans (e i))
            trace_formula := ?_
            weights := ?_
            vanishing := ?_ }⟩
  · intro n hn
    rw [← htr n hn]
    refine congrArg ι (Finset.sum_congr rfl fun i _ => ?_)
    have := hF i
    rw [this, conj_pow_aux, LinearMap.trace_conj']
  · intro i hi z hz
    refine hw i hi z ?_
    rwa [hF, LinearEquiv.charpoly_conj] at hz
  · intro i hi hne
    simpa using hv i hi hne

end DirichletWeylBound.CharSum.Assembly
