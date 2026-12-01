module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# split_two: the frame predicate (see `SPLIT2_PROOF.md`)

`IsFrame2 A Ai c0 r0 x u`: five vectors `x₀ x₁ x₂` (spanning `W`) and `u₀ u₁` (spanning `U`) with
`T = A - 1`, `E = T W + U`, `M = Ai - 1`:
* (F1) `W ∩ E = 0` and the `x` are independent;
* (F2) `M u ∉ W` for all `u ∈ U ∖ 0`;
* (F3) `T W ≠ 0`; (F4) `c0 ∉ E`, `range T ⊄ E`; (F5) `r0` does not vanish on `W`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

/-- The subspace `E = T W + U`. -/
@[expose] def frameE {N : ℕ} (A : Matrix (Fin N) (Fin N) K) (x : Fin 3 → (Fin N → K))
    (u : Fin 2 → (Fin N → K)) : Submodule K (Fin N → K) :=
  Submodule.span K (Set.range (Sum.elim (fun j => (A - 1) *ᵥ x j) u))

@[expose] def IsFrame2 {N : ℕ} (A Ai : Matrix (Fin N) (Fin N) K) (c0 r0 : Fin N → K)
    (x : Fin 3 → (Fin N → K)) (u : Fin 2 → (Fin N → K)) : Prop :=
  (∀ (a b : Fin 3 → K) (c : Fin 2 → K),
      ∑ j, a j • x j = ∑ j, b j • ((A - 1) *ᵥ x j) + ∑ i, c i • u i → a = 0) ∧
  (∀ c : Fin 2 → K, c ≠ 0 →
      (Ai - 1) *ᵥ (∑ i, c i • u i) ∉ Submodule.span K (Set.range x)) ∧
  (∃ j, (A - 1) *ᵥ x j ≠ 0) ∧
  c0 ∉ frameE A x u ∧
  (∃ v, (A - 1) *ᵥ v ∉ frameE A x u) ∧
  (∃ j, r0 ⬝ᵥ x j ≠ 0)

theorem mem_frameE {N : ℕ} (A : Matrix (Fin N) (Fin N) K) (x : Fin 3 → (Fin N → K))
    (u : Fin 2 → (Fin N → K)) (e : Fin N → K) :
    e ∈ frameE A x u ↔ ∃ (b : Fin 3 → K) (c : Fin 2 → K),
      e = ∑ j, b j • ((A - 1) *ᵥ x j) + ∑ i, c i • u i := by
  unfold frameE
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun j => g (Sum.inl j), fun i => g (Sum.inr i), ?_⟩
    rw [← hg, Fintype.sum_sum_type]; rfl
  · rintro ⟨b, c, h⟩
    refine ⟨Sum.elim b c, ?_⟩
    rw [Fintype.sum_sum_type, h]; rfl

theorem frame_indep {N : ℕ} {A Ai : Matrix (Fin N) (Fin N) K} {c0 r0 : Fin N → K}
    {x : Fin 3 → (Fin N → K)} {u : Fin 2 → (Fin N → K)} (h : IsFrame2 A Ai c0 r0 x u) :
    LinearIndependent K x := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have := h.1 g 0 0 (by simpa using hg)
  intro i; exact congrFun this i

theorem frame_disjoint {N : ℕ} {A Ai : Matrix (Fin N) (Fin N) K} {c0 r0 : Fin N → K}
    {x : Fin 3 → (Fin N → K)} {u : Fin 2 → (Fin N → K)} (h : IsFrame2 A Ai c0 r0 x u) :
    Disjoint (Submodule.span K (Set.range x)) (frameE A x u) := by
  rw [Submodule.disjoint_def]
  intro w hw he
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
  obtain ⟨b, c, hbc⟩ := (mem_frameE A x u _).mp he
  have := h.1 a b c hbc
  subst this
  simp

end CFSG.LeanEval.Ore.GLCore
