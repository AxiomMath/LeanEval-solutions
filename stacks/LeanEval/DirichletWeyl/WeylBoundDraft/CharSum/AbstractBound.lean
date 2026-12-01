module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Abstract bound from Frobenius data (BLUEPRINT-CS.md, node A1)

The linear-algebra core of "`S = Σ (-1)^i Tr(F | H^i_c)`, `H^i_c = 0` for `i ≠ 2`, `dim H^2_c = d`,
all Frobenius eigenvalues on `H^i_c` of absolute value `≤ q^(i/2)` ⇒ `|S| ≤ d q`", stated for
arbitrary finite-dimensional vector spaces `V i` over a field `E` with an embedding `ι : E → ℂ`.

* `LinearMap.norm_trace_le_of_roots`: `‖ι (tr f)‖ ≤ dim V * B` if all complex roots of `charpoly f`
have norm `≤ B`.
* `DirichletWeylBound.CharSum.norm_altTrace_le`: the alternating-trace bound.
* `DirichletWeylBound.CharSum.norm_altTrace_le_of_weil`: the same with the hypothesis in the shape
of Stacks' `IsCharpolyMixedOfWeightLE` (each complex root `z` of `(F i).charpoly.map ι` has `‖z‖ =
q^(w/2)` for some integer `w ≤ i`), without depending on Stacks.
-/

@[expose] public section

open Polynomial

namespace LinearMap

variable {E : Type*} [Field E] (ι : E →+* ℂ) {V : Type*} [AddCommGroup V] [Module E V]
  [FiniteDimensional E V]

/-- The image in `ℂ` of the trace of an endomorphism is the sum of the complex roots of its
characteristic
polynomial, hence bounded by `dim V * B` if all roots have norm `≤ B`. -/
theorem norm_trace_le_of_roots (f : V →ₗ[E] V) {B : ℝ}
    (h : ∀ z : ℂ, (f.charpoly.map ι).IsRoot z → ‖z‖ ≤ B) :
    ‖ι (LinearMap.trace E V f)‖ ≤ Module.finrank E V * B := by
  set P : ℂ[X] := f.charpoly.map ι with hP
  have hm : P.Monic := f.charpoly_monic.map ι
  have hs : P.Splits := IsAlgClosed.splits P
  have htr : ι (LinearMap.trace E V f) = P.roots.sum := by
    have h1 : LinearMap.trace E V f = -f.charpoly.nextCoeff := by
      rw [LinearMap.trace_eq_matrix_trace E (Module.Free.chooseBasis E V),
        Matrix.trace_eq_neg_charpoly_nextCoeff, ← LinearMap.charpoly_toMatrix f
            (Module.Free.chooseBasis E V)]
    rw [h1, map_neg, ← Polynomial.nextCoeff_map_eq, ← hP, hs.nextCoeff_eq_neg_sum_roots_of_monic hm,
        neg_neg]
  have hcard : Multiset.card P.roots = Module.finrank E V := by
    rw [← hs.natDegree_eq_card_roots, hP, Polynomial.natDegree_map, f.charpoly_natDegree]
  rw [htr]
  calc ‖P.roots.sum‖ ≤ (P.roots.map (fun z => ‖z‖)).sum := norm_multiset_sum_le _
    _ ≤ Multiset.card P.roots • B := by
        have := Multiset.sum_le_card_nsmul (P.roots.map (fun z => ‖z‖)) B
        rw [Multiset.card_map] at this
        refine this ?_
        intro x hx
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
        exact h z ((mem_roots hm.ne_zero).1 hz)
    _ = Module.finrank E V * B := by rw [hcard, nsmul_eq_mul]

end LinearMap

namespace DirichletWeylBound.CharSum

variable {E : Type*} [Field E] (ι : E →+* ℂ) (V : ℤ → Type*) [∀ i, AddCommGroup (V i)]
  [∀ i, Module E (V i)] [∀ i, FiniteDimensional E (V i)]

/-- **Abstract final bound.** If `V i = 0` for `i ∈ s`, `i ≠ 2`, and every complex root of the
characteristic polynomial of `F i` has norm `≤ q^(i/2)` (`1 ≤ q`), then
`‖ι (Σ_{i ∈ s} (-1)^i Tr (F i))‖ ≤ dim V 2 * q` (the term `i = 2` being absent from `s` is allowed).
-/
theorem norm_altTrace_le (F : ∀ i, V i →ₗ[E] V i) (s : Finset ℤ) (q : ℝ) (hq : 1 ≤ q)
    (hvan : ∀ i ∈ s, i ≠ 2 → Module.finrank E (V i) = 0)
    (hw : ∀ i ∈ s, ∀ z : ℂ, ((F i).charpoly.map ι).IsRoot z → ‖z‖ ≤ q ^ ((i : ℝ) / 2)) :
    ‖ι (∑ i ∈ s, (-1 : E) ^ i * LinearMap.trace E _ (F i))‖ ≤ Module.finrank E (V 2) * q := by
  classical
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ i ∈ s, ‖ι ((-1 : E) ^ i * LinearMap.trace E _ (F i))‖ ≤
      if i = 2 then Module.finrank E (V 2) * q else 0 := by
    intro i hi
    have hb := LinearMap.norm_trace_le_of_roots ι (F i) (hw i hi)
    have hn : ‖ι ((-1 : E) ^ i)‖ = 1 := by
      rw [map_zpow₀, map_neg, map_one]; simp
    rw [map_mul, norm_mul, hn, one_mul]
    split_ifs with h2
    · subst h2
      simpa using hb
    · have := hvan i hi h2
      rw [this] at hb
      simpa using hb
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.sum_filter]
  by_cases h2 : (2 : ℤ) ∈ s
  · have : s.filter (· = 2) = {2} := by ext x; simp; intro hx; subst hx; exact h2
    rw [this]; simp
  · have : s.filter (· = 2) = ∅ := by ext x; simp; intro hx hx'; subst hx'; exact h2 hx
    rw [this]; simp only [Finset.sum_empty]; positivity

/-- Version with the hypothesis in the shape of Stacks' `IsCharpolyMixedOfWeightLE`: every complex
root `z` of
`(F i).charpoly.map ι` satisfies `‖z‖ = q^(w/2)` for some integer `w ≤ i`. -/
theorem norm_altTrace_le_of_weil (F : ∀ i, V i →ₗ[E] V i) (s : Finset ℤ) (q : ℕ) (hq : 1 ≤ q)
    (hvan : ∀ i ∈ s, i ≠ 2 → Module.finrank E (V i) = 0)
    (hw : ∀ i ∈ s, ∀ z : ℂ, ((F i).charpoly.map ι).IsRoot z → ∃ w : ℤ,
        w ≤ i ∧ ‖z‖ = (q : ℝ) ^ ((w : ℝ) / 2)) :
    ‖ι (∑ i ∈ s, (-1 : E) ^ i * LinearMap.trace E _ (F i))‖ ≤ Module.finrank E (V 2) * (q : ℝ) := by
  refine norm_altTrace_le ι V F s q (by exact_mod_cast hq) hvan fun i hi z hz => ?_
  obtain ⟨w, hwi, hz'⟩ := hw i hi z hz
  rw [hz']
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
  have : (w : ℝ) ≤ i := by exact_mod_cast hwi
  linarith

end DirichletWeylBound.CharSum
