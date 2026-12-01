module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.LengthEuler
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.LengthEulerLongExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Finprod

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Alternating sums of lengths of the cohomology of a `ℤ`-indexed bounded complex of modules

* `flen_homology_add`: for a short complex `S` of modules with `S.X₂` of finite length,
  `ℓ(H) + ℓ(im f) + ℓ(im g) = ℓ(X₂)`.
* `finsum_alt_flen_homology`: for a bounded cochain complex `P` of finite length modules,
  `∑ (-1)ⁱ ℓ(Hⁱ P) = ∑ (-1)ⁱ ℓ(Pⁱ)`.
-/

@[expose] public section

open CategoryTheory

namespace DirichletWeylBound.CharSum

universe v

section

variable {R : Type*} [Ring R]

/-- Length is additive for the homology of a short complex of modules. -/
theorem flen_homology_add (S : ShortComplex (ModuleCat.{v} R)) (h : IsFiniteLength R S.X₂) :
    flen R S.homology + flen R (LinearMap.range S.f.hom) + flen R (LinearMap.range S.g.hom) =
      flen R S.X₂ := by
  have hk : IsFiniteLength R (LinearMap.ker S.g.hom) :=
    h.of_injective (f := (LinearMap.ker S.g.hom).subtype) (LinearMap.ker S.g.hom).injective_subtype
  have h1 := flen_eq_add_ker_range S.g.hom h
  have h2 := flen_eq_add_quotient (LinearMap.range S.moduleCatToCycles) hk
  have h3 : flen R S.homology =
      flen R (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) := by
    unfold flen
    exact (S.moduleCatHomologyIso.toLinearEquiv).length_eq ▸ rfl
  have h4 : flen R (LinearMap.range S.moduleCatToCycles) = flen R (LinearMap.range S.f.hom) := by
    unfold flen
    have e : LinearMap.range S.moduleCatToCycles ≃ₗ[R] LinearMap.range S.f.hom :=
      (Submodule.equivMapOfInjective _ (LinearMap.ker S.g.hom).injective_subtype _).trans
        (LinearEquiv.ofEq _ _ (by
          rw [← LinearMap.range_comp]; rfl))
    rw [e.length_eq]
  omega

/-- `∑ (-1)ⁱ ℓ(Hⁱ P) = ∑ (-1)ⁱ ℓ(Pⁱ)` for a bounded cochain complex of finite length modules. -/
theorem finsum_alt_flen_homology (P : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] (hfin : ∀ i, IsFiniteLength R (P.X i)) :
    ∑ᶠ i : ℤ, altSign i * (flen R (P.homology i) : ℤ) =
      ∑ᶠ i : ℤ, altSign i * (flen R (P.X i) : ℤ) := by
  have hz : ∀ i, (i < a ∨ b < i) → flen R (P.X i) = 0 := by
    intro i hi
    have : Limits.IsZero (P.X i) := by
      rcases hi with hi | hi
      · exact P.isZero_of_isStrictlyGE a i hi
      · exact P.isZero_of_isStrictlyLE b i hi
    have : Subsingleton (P.X i) := ModuleCat.isZero_iff_subsingleton.mp this
    exact flen_eq_zero_of_subsingleton
  set r : ℤ → ℕ := fun i => flen R (LinearMap.range (P.d i (i + 1)).hom) with hr
  have hrle : ∀ i, r i ≤ flen R (P.X (i + 1)) := fun i =>
    flen_submodule_le _ (hfin (i + 1))
  have hrle' : ∀ i, r i ≤ flen R (P.X i) := fun i => by
    have := flen_eq_add_ker_range (P.d i (i + 1)).hom (hfin i)
    simp only [hr]; omega
  have hr0 : ∀ i, (i < a ∨ b < i + 1) → r i = 0 := by
    intro i hi
    rcases hi with hi | hi
    · have := hz i (Or.inl hi); have := hrle' i; omega
    · have := hz (i + 1) (Or.inr hi); have := hrle i; omega
  have hmain : ∀ i : ℤ, (flen R (P.homology i) : ℤ) =
      flen R (P.X i) - r (i - 1) - r i := by
    intro i
    have hS : flen R (P.sc' (i - 1) i (i + 1)).homology +
        flen R (LinearMap.range (P.d (i - 1) i).hom) + flen R (LinearMap.range (P.d i (i + 1)).hom)
        = flen R (P.X i) := flen_homology_add (P.sc' (i - 1) i (i + 1)) (hfin i)
    have hH : flen R (P.homology i) = flen R (P.sc' (i - 1) i (i + 1)).homology := by
      unfold flen
      exact (P.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).toLinearEquiv.length_eq ▸ rfl
    have e4 : ∀ j k : ℤ, j + 1 = k → r j = flen R (LinearMap.range (P.d j k).hom) := by
      rintro j k rfl; rfl
    have e5 := e4 (i - 1) i (by lia)
    have e6 := e4 i (i + 1) rfl
    omega
  have hsup : ∀ f : ℤ → ℤ, (∀ i, (i < a ∨ b < i) → f i = 0) → (Function.support f).Finite := by
    intro f hf
    refine (Set.finite_Icc a b).subset fun i hi => ?_
    by_contra hni
    exact hi (hf i (by simp only [Set.mem_Icc, not_and_or, not_le] at hni; exact hni))
  have hA : (Function.support fun i : ℤ => altSign i * (flen R (P.X i) : ℤ)).Finite :=
    hsup _ fun i hi => by simp [hz i hi]
  have hB : (Function.support fun i : ℤ => altSign i * (r (i - 1) : ℤ)).Finite :=
    hsup _ fun i hi => by
      have : r (i - 1) = 0 := hr0 _ (by lia)
      simp [this]
  have hC : (Function.support fun i : ℤ => altSign i * (r i : ℤ)).Finite :=
    hsup _ fun i hi => by
      have : r i = 0 := hr0 _ (by lia)
      simp [this]
  have hAB : (Function.support fun i : ℤ =>
      altSign i * (flen R (P.X i) : ℤ) - altSign i * (r (i - 1) : ℤ)).Finite :=
    hsup _ fun i hi => by
      have : r (i - 1) = 0 := hr0 _ (by lia)
      simp [this, hz i hi]
  have hshift : ∑ᶠ i : ℤ, altSign i * (r (i - 1) : ℤ) = - ∑ᶠ i : ℤ, altSign i * (r i : ℤ) := by
    have := finsum_comp_equiv (Equiv.subRight (1 : ℤ))
      (f := fun i' : ℤ => altSign (i' + 1) * (r i' : ℤ))
    simp only [Equiv.subRight_apply, sub_add_cancel] at this
    rw [this, ← finsum_neg_distrib]
    exact finsum_congr fun i => by rw [altSign_succ]; ring
  calc ∑ᶠ i : ℤ, altSign i * (flen R (P.homology i) : ℤ)
      = ∑ᶠ i : ℤ, (altSign i * (flen R (P.X i) : ℤ) - altSign i * (r (i - 1) : ℤ) -
          altSign i * (r i : ℤ)) := finsum_congr fun i => by rw [hmain]; ring
    _ = ∑ᶠ i : ℤ, altSign i * (flen R (P.X i) : ℤ) - ∑ᶠ i : ℤ, altSign i * (r (i - 1) : ℤ) -
          ∑ᶠ i : ℤ, altSign i * (r i : ℤ) := by
      rw [finsum_sub_distrib hAB hC, finsum_sub_distrib hA hB]
    _ = _ := by rw [hshift]; ring

end

section Free

variable (q k : ℕ) [Fact q.Prime]

/-- For a bounded cochain complex `P` of finite free `ZMod (q^(k+1))`-modules,
`∑ (-1)ⁱ ℓ(Hⁱ P) = (k+1) ∑ (-1)ⁱ rank Pⁱ`. -/
theorem finsum_alt_flen_homology_free (P : CochainComplex (ModuleCat.{v} (ZMod (q ^ (k + 1)))) ℤ)
    (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ i, Module.Free (ZMod (q ^ (k + 1))) (P.X i)]
    [∀ i, Module.Finite (ZMod (q ^ (k + 1))) (P.X i)] :
    ∑ᶠ i : ℤ, altSign i * (flen (ZMod (q ^ (k + 1))) (P.homology i) : ℤ) =
      (k + 1) * ∑ᶠ i : ℤ, altSign i * (Module.finrank (ZMod (q ^ (k + 1))) (P.X i) : ℤ) := by
  have hf : ∀ i, flen (ZMod (q ^ (k + 1))) (P.X i) =
      Module.finrank (ZMod (q ^ (k + 1))) (P.X i) * (k + 1) := fun i => by
    unfold flen; rw [length_free_zmod_prime_pow]; rfl
  have hfin : ∀ i, IsFiniteLength (ZMod (q ^ (k + 1))) (P.X i) := fun i =>
    Module.length_ne_top_iff.mp (by rw [length_free_zmod_prime_pow]; exact ENat.natCast_ne_top _)
  rw [finsum_alt_flen_homology P a b hfin, mul_finsum]
  refine finsum_congr fun i => ?_
  rw [hf]; push_cast; ring

end Free

end DirichletWeylBound.CharSum
