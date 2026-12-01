module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Valuation subrings of algebraically closed fields

For a valuation subring `A` of an algebraically closed field `K`:
* the residue field of `A` is algebraically closed (`ValuationSubring.isAlgClosed_residueField'`);
* `A` is a Henselian local ring (`ValuationSubring.henselianLocalRing_of_isAlgClosed`).

Route for both: a monic `f ∈ A[X]` splits over `K` into linear factors `X - rᵢ`
(`IsAlgClosed.splits`); each root `rᵢ` is integral over `A`, hence in `A` (valuation subrings are
integrally closed, `ValuationSubring.instIsIntegrallyClosed`/`isIntegrallyClosed`), so `f` splits
over `A` and its reduction `f̄ = ∏ (X - r̄ᵢ)` splits over the residue field. For the residue field:
lift a monic polynomial over the residue field to a monic one over `A`
(`Polynomial.lifts_and_degree_eq_and_monic`). For Henselianity: a simple root `a₀` of `f̄` equals
some `r̄ᵢ`, and `rᵢ` is the required lift (`HenselianLocalRing.is_henselian` asks for a root `a`
with `a - a₀ ∈ 𝔪` given `f(a₀) ∈ 𝔪`, `f'(a₀)` a unit).
-/

@[expose] public noncomputable section

namespace ValuationSubring

variable {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)

open Polynomial in
/-- A monic polynomial over a valuation subring of an algebraically closed field is a product of
linear factors `X - C a` with `a ∈ A`. -/
theorem exists_eq_prod_X_sub_C {f : A[X]} (hf : f.Monic) :
    ∃ m : Multiset A, f = (m.map fun a => X - C a).prod := by
  classical
  set g : K[X] := f.map (algebraMap A K) with hg
  have gm : g.Monic := hf.map _
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp (IsAlgClosed.splits g)
  rw [gm.leadingCoeff, C_1, one_mul] at hm
  have hmem : ∀ r ∈ m, ∃ a : A, (a : K) = r := by
    intro r hr
    have hroot : g.IsRoot r := by rw [hm]; simp [Multiset.prod_eq_zero_iff, eval_multiset_prod]; exact ⟨r, hr, by simp⟩
    have hint : IsIntegral A r := ⟨f, hf, by
      rw [← aeval_def, aeval_def, eval₂_eq_eval_map]; exact hroot⟩
    exact IsIntegrallyClosed.isIntegral_iff.mp hint
  choose! φ hφ using hmem
  refine ⟨m.map φ, Polynomial.map_injective (algebraMap A K) (FaithfulSMul.algebraMap_injective A K) ?_⟩
  rw [← hg, hm, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun r hr => ?_
  simp [hφ r hr]

open Polynomial IsLocalRing in
/-- The residue field of a valuation subring of an algebraically closed field is algebraically
closed. -/
theorem isAlgClosed_residueField' : IsAlgClosed (IsLocalRing.ResidueField A) := by
  refine IsAlgClosed.of_exists_root _ fun p hpm hirr => ?_
  obtain ⟨f, hfp, -, hfm⟩ := lifts_and_degree_eq_and_monic
    (f := residue A) (p := p) ((Polynomial.lifts_iff_coeff_lifts _).2
      fun n => residue_surjective _) hpm
  obtain ⟨m, rfl⟩ := exists_eq_prod_X_sub_C A hfm
  have hs : p.Splits := by
    rw [← hfp, Polynomial.map_multiset_prod, Multiset.map_map]
    refine Splits.multisetProd fun q hq => ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hq
    simpa using Splits.X_sub_C _
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by
    have := hirr.natDegree_pos
    intro h; rw [degree_eq_natDegree hirr.ne_zero] at h; simp_all)
  exact ⟨x, hx⟩

/-- The residue field of a valuation subring of an algebraically closed field is infinite. -/
instance : Infinite (IsLocalRing.ResidueField A) := by
  haveI := isAlgClosed_residueField' A
  infer_instance

open Polynomial IsLocalRing in
/-- A valuation subring of an algebraically closed field is Henselian. -/
instance henselianLocalRing_of_isAlgClosed : HenselianLocalRing A where
  is_henselian f hf a₀ h₀ _ := by
    obtain ⟨m, rfl⟩ := exists_eq_prod_X_sub_C A hf
    have h : residue A (eval a₀ (m.map fun a => X - C a).prod) = 0 :=
      (residue_eq_zero_iff _).2 h₀
    rw [eval_multiset_prod, Multiset.map_map, map_multiset_prod, Multiset.map_map,
      Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
    obtain ⟨a, ha, h⟩ := h
    refine ⟨a, ?_, ?_⟩
    · rw [IsRoot, eval_multiset_prod, Multiset.prod_eq_zero_iff]
      exact Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨a, ha, rfl⟩, by simp⟩
    · have : a₀ - a ∈ maximalIdeal A := by
        rw [← residue_eq_zero_iff]; simpa using h
      simpa using (maximalIdeal A).neg_mem this

end ValuationSubring
