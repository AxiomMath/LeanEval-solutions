module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.BigShift

set_option maxSynthPendingDepth 3

/-!
# The Euler characteristic of `L^m` is bounded by `h^0(L^m)` plus a constant
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter

universe u

namespace KLOS.P648.NM.Big

open AlgebraicGeometry
open Stacks.SheafOfModules.Invertible (tensorPower)

attribute [local instance] HasDerivedCategory.standard

theorem exists_euler_le_finrank_add {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (n m₀ : ℕ)
    (hdim : topologicalKrullDim Y ≤ (n : WithBot ℕ∞)) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hconst : ∀ m : ℕ, m₀ ≤ m → ∀ i : ℕ, 2 ≤ i →
      Module.finrank k (cohomologyOverField k f
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L ((m + 1 : ℕ) : ℤ)) i) =
      Module.finrank k (cohomologyOverField k f
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) i)) :
    ∃ C : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (@eulerCharacteristic k _ Y f _ (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ))
        (SheafOfModules.isCoherent_of_isInvertible k f
          (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ))) : ℤ) ≤
      (Module.finrank k (cohomologyOverField k f
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) 0) : ℤ) + C := by
  set h : ℕ → ℕ → ℕ := fun m i => Module.finrank k (cohomologyOverField k f
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) i) with hh
  have hc : ∀ m : ℕ, m₀ ≤ m → ∀ i : ℕ, 2 ≤ i → h m i = h m₀ i := by
    intro m hm i hi
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hconst m hm i hi).trans ih
  have hv : ∀ m i : ℕ, n < i → h m i = 0 := by
    intro m i hi
    have := ModuleCat.subsingleton_of_isZero
      (isZero_cohomologyOverField_of_topologicalKrullDim_le k f
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) hdim hi)
    exact Module.finrank_zero_of_subsingleton
  refine ⟨∑ i ∈ Finset.range (n + 1), h m₀ i, fun m hm => ?_⟩
  have hχ : (@eulerCharacteristic k _ Y f _ (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ))
        (SheafOfModules.isCoherent_of_isInvertible k f
          (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ))) : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (h m i : ℤ) := by
    refine (@eulerCharacteristic_eq_finsum k _ Y f _ _
      (SheafOfModules.isCoherent_of_isInvertible k f _)).trans ?_
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    simp only [Function.mem_support] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hn
    have h0 := hv m i (by omega)
    simp only [hh] at h0
    exact hi (by simp [h0])
  rw [hχ]
  have hterm : ∀ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (h m i : ℤ) ≤
      (if i = 0 then (h m 0 : ℤ) else 0) + (h m₀ i : ℤ) := by
    intro i _
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · simp
      · simp
    · rw [hc m hm i hi]
      have : (-1 : ℤ) ^ i * (h m₀ i : ℤ) ≤ (h m₀ i : ℤ) := by
        rcases neg_one_pow_eq_or ℤ i with h1 | h1 <;> rw [h1] <;> simp
      simpa [show i ≠ 0 by omega] using this
  calc ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (h m i : ℤ)
      ≤ ∑ i ∈ Finset.range (n + 1), ((if i = 0 then (h m 0 : ℤ) else 0) + (h m₀ i : ℤ)) :=
        Finset.sum_le_sum hterm
    _ = (h m 0 : ℤ) + ((∑ i ∈ Finset.range (n + 1), h m₀ i : ℕ) : ℤ) := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']

end KLOS.P648.NM.Big

end
