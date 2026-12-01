module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# split_two: small linear-independence helpers
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem span_range_three (a b c : V) :
    Submodule.span K (Set.range ![c, b, a]) =
      (⊥ ⊔ Submodule.span K {a}) ⊔ Submodule.span K {b} ⊔ Submodule.span K {c} := by
  simp [Matrix.range_cons, Submodule.span_insert, sup_comm, sup_assoc, sup_left_comm]

theorem linIndep_three (a b c : V) (ha : a ≠ 0) (hb : b ∉ Submodule.span K {a})
    (hc : c ∉ Submodule.span K {a} ⊔ Submodule.span K {b}) : LinearIndependent K ![c, b, a] := by
  have h1 : LinearIndependent K ![a] := by
    have : (![a] : Fin 1 → V) = Fin.cons a (finZeroElim : Fin 0 → V) := by
      funext i; fin_cases i; rfl
    rw [this, linearIndependent_fin_cons]
    refine ⟨linearIndependent_empty_type, ?_⟩
    simpa using ha
  have h2 : LinearIndependent K ![b, a] := by
    have : (![b, a] : Fin 2 → V) = Fin.cons b ![a] := rfl
    rw [this, linearIndependent_fin_cons]
    refine ⟨h1, ?_⟩
    simpa [Matrix.range_cons] using hb
  have : (![c, b, a] : Fin 3 → V) = Fin.cons c ![b, a] := rfl
  rw [this, linearIndependent_fin_cons]
  refine ⟨h2, ?_⟩
  intro hmem
  apply hc
  have : Submodule.span K (Set.range ![b, a]) = Submodule.span K {a} ⊔ Submodule.span K {b} := by
    simp [Matrix.range_cons, Submodule.span_insert, sup_comm]
  rwa [this] at hmem

end CFSG.LeanEval.Ore.GLCore
