module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.FinK1D

set_option maxSynthPendingDepth 3

/-!
# The counting argument, abstractly
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.P648.NM

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **Counting.**  Let `0 ⟶ P n ⟶ P (n+m) ⟶ C n ⟶ 0` be short exact sequences (up to isomorphism
of the first two terms) with `H¹(C n) = 0` for `n + m ≥ n₀` and `H¹(P n)` finite dimensional.  Then
the second map is onto on global sections for `n ≫ 0` divisible by `m`. -/
theorem exists_surjective_app_top_of_stable (m n₀ : ℕ) (hm : 1 ≤ m)
    (P : ℕ → X.Modules) (hfin : ∀ n, FiniteDimensional k (cohomologyOverField k f (P n) 1))
    (S : ℕ → ShortComplex X.Modules) (hS : ∀ n, (S n).ShortExact)
    (e₁ : ∀ n, (S n).X₁ ≅ P n) (e₂ : ∀ n, (S n).X₂ ≅ P (n + m))
    (hz : ∀ n, n₀ ≤ n + m → IsZero (cohomologyOverField k f (S n).X₃ 1)) :
    ∃ n₁, ∀ n, n₁ ≤ n → m ∣ n → Function.Surjective ((S n).g.app ⊤) := by
  let c : ℕ → ℕ := fun n => Module.finrank k (cohomologyOverField k f (P n) 1)
  have hfin1 : ∀ n, FiniteDimensional k (cohomologyOverField k f (S n).X₁ 1) := fun n =>
    Module.Finite.equiv (cohomologyOverFieldIso k f (e₁ n) 1).toLinearEquiv.symm
  have hfin2 : ∀ n, FiniteDimensional k (cohomologyOverField k f (S n).X₂ 1) := fun n =>
    Module.Finite.equiv (cohomologyOverFieldIso k f (e₂ n) 1).toLinearEquiv.symm
  have hr1 : ∀ n, Module.finrank k (cohomologyOverField k f (S n).X₁ 1) = c n := fun n =>
    (cohomologyOverFieldIso k f (e₁ n) 1).toLinearEquiv.finrank_eq
  have hr2 : ∀ n, Module.finrank k (cohomologyOverField k f (S n).X₂ 1) = c (n + m) := fun n =>
    (cohomologyOverFieldIso k f (e₂ n) 1).toLinearEquiv.finrank_eq
  have hsurj : ∀ n, n₀ ≤ n + m → Function.Surjective (cohomologyOverFieldMap k f (S n).f 1) :=
    fun n hn => surjective_h1_of_isZero_h1 k f (hS n) (hz n hn)
  have hle : ∀ n, n₀ ≤ n → c (n + m) ≤ c n := by
    intro n hn
    haveI := hfin1 n
    have := LinearMap.finrank_le_finrank_of_surjective
      (f := (cohomologyOverFieldMap k f (S n).f 1).hom) (hsurj n (by omega))
    rw [hr1 n, hr2 n] at this
    exact this
  obtain ⟨n₁, h₁⟩ := exists_stable c m n₀ hm hle
  refine ⟨max n₁ n₀, fun n hn hdvd => ?_⟩
  haveI := hfin1 n
  haveI := hfin2 n
  refine surjective_app_top_of_finrank_le k f (hS n) (hsurj n (by omega)) ?_
  rw [hr1 n, hr2 n, h₁ n (le_of_max_le_left hn) hdvd]

end KLOS.P648.NM

end
