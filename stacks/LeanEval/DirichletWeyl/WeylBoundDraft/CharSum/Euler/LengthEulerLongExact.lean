module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.LengthEuler
public import Mathlib.Algebra.BigOperators.Finprod

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Additivity of the length Euler characteristic along `ℤ`-indexed long exact sequences

For a long exact sequence `⋯ → Aⁱ → Bⁱ → Cⁱ → Aⁱ⁺¹ → ⋯` of modules over a ring `R`, indexed by `ℤ`,
with `Aⁱ`, `Cⁱ` of finite length and almost all zero, the same holds for `Bⁱ` and
`∑ᶠ (-1)ⁱ ℓ(Bⁱ) = ∑ᶠ (-1)ⁱ ℓ(Aⁱ) + ∑ᶠ (-1)ⁱ ℓ(Cⁱ)`.
-/

@[expose] public section

open Module

namespace DirichletWeylBound.CharSum

/-- The sign `(-1)ⁱ` for `i : ℤ`. -/
def altSign (i : ℤ) : ℤ := if Even i then 1 else -1

lemma altSign_succ (i : ℤ) : altSign (i + 1) = - altSign i := by
  unfold altSign
  by_cases h : Even i
  · have : ¬ Even (i + 1) := by simpa [Int.even_add_one] using h
    simp [h, this]
  · have : Even (i + 1) := by simpa [Int.even_add_one] using h
    simp [h, this]

lemma finite_support_altSign_mul {x : ℤ → ℕ} (hx : (Function.support x).Finite) :
    (Function.support fun i => altSign i * (x i : ℤ)).Finite := by
  refine hx.subset fun i hi => ?_
  simp only [Function.mem_support] at hi ⊢
  intro h; apply hi; simp [h]

section

variable {R : Type*} [Ring R] {A B C : ℤ → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
  [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]

/-- Additivity of the length Euler characteristic along a `ℤ`-indexed long exact sequence. -/
theorem altSum_flen_longExactZ
    (f : ∀ i, A i →ₗ[R] B i) (g : ∀ i, B i →ₗ[R] C i) (δ : ∀ i, C i →ₗ[R] A (i + 1))
    (hAB : ∀ i, Function.Exact (f i) (g i)) (hBC : ∀ i, Function.Exact (g i) (δ i))
    (hCA : ∀ i, Function.Exact (δ i) (f (i + 1)))
    (hA : ∀ i, IsFiniteLength R (A i)) (hC : ∀ i, IsFiniteLength R (C i))
    (hAs : (Function.support fun i => flen R (A i)).Finite)
    (hCs : (Function.support fun i => flen R (C i)).Finite) :
    (∀ i, IsFiniteLength R (B i)) ∧ (Function.support fun i => flen R (B i)).Finite ∧
      ∑ᶠ i, altSign i * (flen R (B i) : ℤ) =
        ∑ᶠ i, altSign i * (flen R (A i) : ℤ) + ∑ᶠ i, altSign i * (flen R (C i) : ℤ) := by
  have hBfin : ∀ i, IsFiniteLength R (B i) := by
    intro i
    apply Module.length_ne_top_iff.mp
    have h := Module.length_eq_add_of_exact (LinearMap.ker (g i)).subtype (g i).rangeRestrict
      (LinearMap.ker (g i)).injective_subtype (g i).surjective_rangeRestrict (by
        rw [LinearMap.exact_iff]; ext x; simp)
    rw [h]
    have h1 : Module.length R (LinearMap.ker (g i)) ≠ ⊤ := by
      rw [(hAB i).linearMap_ker_eq]
      exact Module.length_ne_top_iff.mpr
        ((hA i).of_surjective (f := (f i).rangeRestrict) (f i).surjective_rangeRestrict)
    have h2 : Module.length R (LinearMap.range (g i)) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr ((hC i).of_injective (f := (LinearMap.range (g i)).subtype)
        (LinearMap.range (g i)).injective_subtype)
    simp [h1, h2]
  -- the kernels of `f`
  let T : ℤ → ℕ := fun i => flen R (LinearMap.ker (f i))
  have hT : ∀ i, flen R (A i) = T i + flen R (LinearMap.range (f i)) := fun i =>
    flen_eq_add_ker_range (f i) (hA i)
  have hBn : ∀ i, flen R (B i) =
      flen R (LinearMap.range (f i)) + flen R (LinearMap.range (g i)) := by
    intro i
    have := flen_eq_add_ker_range (g i) (hBfin i)
    rw [(hAB i).linearMap_ker_eq] at this
    omega
  have hCn : ∀ i, flen R (C i) = flen R (LinearMap.range (g i)) + T (i + 1) := by
    intro i
    have := flen_eq_add_ker_range (δ i) (hC i)
    rw [(hBC i).linearMap_ker_eq, (hCA i).linearMap_ker_eq.symm] at this
    simpa [T, add_comm] using this
  have hTs : (Function.support fun i => T i).Finite := by
    refine hAs.subset fun i hi => ?_
    simp only [Function.mem_support] at hi ⊢
    have := hT i
    omega
  have hBs : (Function.support fun i => flen R (B i)).Finite := by
    refine (hAs.union hCs).subset fun i hi => ?_
    simp only [Function.mem_support, Set.mem_union] at hi ⊢
    by_contra hcon
    push Not at hcon
    have h1 := hT i
    have h2 := hCn i
    have h3 := hBn i
    omega
  refine ⟨hBfin, hBs, ?_⟩
  set u : ℤ → ℤ := fun i => altSign i * (T i : ℤ) with hu
  have hus : (Function.support u).Finite := finite_support_altSign_mul hTs
  have hu1 : (Function.support fun i => u (i + 1)).Finite := by
    have : (Function.support fun i => u (i + 1)) = (Equiv.addRight (1 : ℤ)) ⁻¹'
      Function.support u := by
      ext i; simp
    rw [this]
    exact hus.preimage (Equiv.injective _).injOn
  have key : ∀ i, altSign i * (flen R (B i) : ℤ) =
      (altSign i * (flen R (A i) : ℤ) + altSign i * (flen R (C i) : ℤ)) + (u (i + 1) - u i) := by
    intro i
    have h1 := congrArg (Nat.cast : ℕ → ℤ) (hT i)
    have h2 := congrArg (Nat.cast : ℕ → ℤ) (hBn i)
    have h3 := congrArg (Nat.cast : ℕ → ℤ) (hCn i)
    push_cast at h1 h2 h3
    simp only [hu, altSign_succ]
    linear_combination altSign i * (h2 - h1 - h3)
  have hAs' := finite_support_altSign_mul hAs
  have hCs' := finite_support_altSign_mul hCs
  simp_rw [key]
  rw [finsum_add_distrib ((hAs'.union hCs').subset ?_) ?_, finsum_add_distrib hAs' hCs',
    finsum_sub_distrib hu1 hus]
  · have := finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := u)
    simp only [Equiv.coe_addRight] at this
    rw [this]; ring
  · exact Function.support_add _ _
  · exact (hu1.union hus).subset (Function.support_sub _ _)

end

end DirichletWeylBound.CharSum
