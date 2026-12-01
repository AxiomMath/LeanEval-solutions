module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Permanence.Construct
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Permanence.Spec

set_option maxSynthPendingDepth 3

/-!
# D3: restriction of Hilbert sets to a subfield (Fried–Jarden Prop. 12.3.3)

The proof is the one of `KLOS.isHilbertian_of_finite` ([FJ08, Cor. 12.2.3]) run for finitely many
polynomials at once: for each defining polynomial `gᵢ ∈ k₁[T][X]` the construction
`KLOS.exists_construction` gives `fᵢ ∈ k[T][X]` (the minimal polynomial of a primitive element of
`k₁(T)(root gᵢ) / k(T)`) such that irreducibility of `fᵢ(a, X)` implies irreducibility of
`gᵢ(a, X)` for all `a ∈ k` outside a finite set (`KLOS.irreducible_specialization`).
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

/-- Outside a finite set of `a ∈ k` there is a nonzero polynomial nonvanishing. -/
theorem exists_poly_avoiding {k : Type*} [Field k] (S : Set k) (hS : S.Finite) :
    ∃ g : Polynomial k, g ≠ 0 ∧ ∀ a, g.eval a ≠ 0 → a ∉ S := by
  classical
  refine ⟨∏ s ∈ hS.toFinset, (X - C s), ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro s _
    exact X_sub_C_ne_zero s
  · intro a ha haS
    apply ha
    rw [eval_prod]
    exact Finset.prod_eq_zero (hS.mem_toFinset.2 haS) (by simp)

/-- **D3.** `k₁/k` finite separable, `H₁ ⊆ k₁` a Hilbert set. Then some Hilbert set `H ⊆ k` has
`algebraMap '' H ⊆ H₁`. -/
theorem hilbertSet_restrict {k k₁ : Type*} [Field k] [Field k₁] [Algebra k k₁]
    [FiniteDimensional k k₁] [Algebra.IsSeparable k k₁] (H₁ : Set k₁) (h : IsHilbertSet H₁) :
    ∃ H : Set k, IsHilbertSet H ∧ (algebraMap k k₁) '' H ⊆ H₁ := by
  classical
  obtain ⟨m, g, g₀, hg₀, hg, hsub⟩ := h
  have hex : ∀ i, ∃ (f : (Polynomial k)[X]) (D : Polynomial k₁) (P : (Polynomial k₁)[X]),
      Irreducible f ∧ f.natDegree = (g i).natDegree * Module.finrank k k₁ ∧
      (f.map (algebraMap (Polynomial k) (RatFunc k))).Separable ∧ D ≠ 0 ∧
      g i ∣ KLOS.homogenization f D P := fun i =>
    KLOS.exists_construction (g i) (hg i).1 (hg i).2.1 (hg i).2.2
  choose f D P hfirr hfdeg hfsep hD0 hdiv using hex
  have hinj : Function.Injective (algebraMap k k₁) := (algebraMap k k₁).injective
  let Bad : Set k := (algebraMap k k₁) ⁻¹' {b : k₁ | g₀.eval b = 0} ∪
    ⋃ i, ({a : k | (f i).leadingCoeff.eval a = 0} ∪
      (algebraMap k k₁) ⁻¹' {b : k₁ | (D i).eval b = 0} ∪
      (algebraMap k k₁) ⁻¹' {b : k₁ | (g i).leadingCoeff.eval b = 0})
  have hBad : Bad.Finite := by
    refine ((Polynomial.finite_setOf_isRoot hg₀).preimage hinj.injOn).union
      (Set.finite_iUnion fun i => ?_)
    have hlf : (f i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hfirr i).ne_zero
    have hlg : (g i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hg i).1.ne_zero
    exact (((Polynomial.finite_setOf_isRoot hlf).union
      ((Polynomial.finite_setOf_isRoot (hD0 i)).preimage hinj.injOn)).union
      ((Polynomial.finite_setOf_isRoot hlg).preimage hinj.injOn))
  obtain ⟨g', hg'0, hg'⟩ := exists_poly_avoiding Bad hBad
  refine ⟨{a : k | g'.eval a ≠ 0 ∧ ∀ i, Irreducible ((f i).map (Polynomial.evalRingHom a))},
    ⟨m, f, g', hg'0, fun i => ⟨hfirr i, ?_, hfsep i⟩, subset_rfl⟩, ?_⟩
  · rw [hfdeg]; exact Nat.mul_pos (hg i).2.1 Module.finrank_pos
  · rintro _ ⟨a, ⟨ha1, ha2⟩, rfl⟩
    have haB := hg' a ha1
    simp only [Bad, Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Set.mem_setOf_eq,
      not_or, not_exists] at haB
    obtain ⟨hB0, hBi⟩ := haB
    apply hsub
    refine ⟨hB0, fun i => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hBi i
    refine KLOS.irreducible_specialization (g i) (f i) (D i) (P i) (hg i).2.1 (hfdeg i)
      (hdiv i) a (ha2 i) ?_ h2 ?_
    · exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by simpa using h1)
    · exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by simpa using h3)

end KLOS.Descent

end
