module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrForms
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadPolyB

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C(C1) algebra: a binary form evaluated in a local ring

For `K'` algebraically closed and `g ∈ k[X₀, X₁]` homogeneous nonzero, `g(A, B) ∈ 𝔪` iff
`ℓ_p(A, B) ∈ 𝔪` for some zero `p ∈ ℙ¹(K')` of `g` (`ℓ_{[u:1]} = A - uB`, `ℓ_{[1:0]} = B`).
-/

@[expose] public noncomputable section

open MvPolynomial

universe u

namespace KLOS.Lsim.Dense

variable {k : Type u} [Field k] {K' : Type u} [Field K'] [Algebra k K']
  {R : Type u} [CommRing R] [IsLocalRing R]

/-- The linear form of the point `p ∈ ℙ¹(K')` lies in the maximal ideal. -/
def RootCond (ψ : K' →+* R) (A B : R) : Option K' → Prop
  | some u => A - ψ u * B ∈ IsLocalRing.maximalIdeal R
  | none => B ∈ IsLocalRing.maximalIdeal R

theorem eval₂_mem_of_rootCond (ψ : K' →+* R) (g : MvPolynomial (Fin 2) k)
    (hh : g.IsHomogeneous g.totalDegree) (A B : R) (p : Option K') (hp : IsRootPt (K' := K') g p)
    (hc : RootCond ψ A B p) :
    eval₂ (ψ.comp (algebraMap k K')) ![A, B] g ∈ IsLocalRing.maximalIdeal R := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  set χ := Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) with hχ
  rw [hom_eval₂]
  have key : ∀ (c : R ⧸ IsLocalRing.maximalIdeal R) (v : Fin 2 → K'),
      (∀ i, χ (![A, B] i) = c * ((χ.comp ψ) (v i))) →
      aeval v g = 0 → eval₂ (χ.comp (ψ.comp (algebraMap k K'))) (χ ∘ ![A, B]) g = 0 := by
    intro c v hv hz
    have e1 : (χ ∘ ![A, B]) = fun i => c * ((χ.comp ψ) (v i)) := funext hv
    rw [e1, eval₂_smul_of_isHomogeneous _ g _ hh]
    have := hom_eval₂ g (algebraMap k K') (χ.comp ψ) v
    rw [aeval_def] at hz
    rw [hz, map_zero] at this
    have h2 : eval₂ (χ.comp (ψ.comp (algebraMap k K'))) (fun i => (χ.comp ψ) (v i)) g = 0 :=
      this.symm
    rw [h2, mul_zero]
  cases p with
  | none =>
    refine key (χ A) ![1, 0] ?_ hp
    intro i
    have hB : χ B = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hc
    fin_cases i <;> simp [hB]
  | some u =>
    refine key (χ B) ![u, 1] ?_ hp
    intro i
    have hA : χ (A - ψ u * B) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hc
    rw [map_sub, map_mul, sub_eq_zero] at hA
    fin_cases i <;> simp [hA, mul_comm]


/-- A homogeneous binary form of positive degree has a zero in `ℙ¹(K')`. -/
theorem exists_isRootPt_of_pos [IsAlgClosed K'] (g : MvPolynomial (Fin 2) k)
    (hh : g.IsHomogeneous g.totalDegree) (hd : 1 ≤ g.totalDegree) :
    ∃ p : Option K', IsRootPt (K' := K') g p := by
  classical
  by_cases hinf : IsRootPt (K' := K') g none
  · exact ⟨none, hinf⟩
  simp only [IsRootPt] at hinf
  rw [aeval_one_zero K' g hh] at hinf
  set d := g.totalDegree with hdd
  let p : Polynomial K' :=
    ∑ m ∈ g.support, Polynomial.monomial (m 0) (algebraMap k K' (g.coeff m))
  have hev : ∀ u : K', p.eval u = aeval (![u, 1] : Fin 2 → K') g := by
    intro u
    rw [aeval_def, eval₂_eq']
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_monomial, Fin.prod_univ_two]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp
  have hc : p.coeff d ≠ 0 := by
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single (Finsupp.single 0 d)]
    · simpa using hinf
    · intro m hm hne
      have h := hom_deg g hh m hm
      have : m 0 ≠ d := by
        intro h1
        apply hne
        ext i; fin_cases i <;> simp <;> omega
      simp [this]
    · intro h; have := notMem_support_iff.mp h; simp [this]
  have hdeg : p.degree ≠ 0 := by
    intro h0
    have : p.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some (n := 0) (by simpa using h0)
    have h2 := Polynomial.le_natDegree_of_ne_zero hc
    omega
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root p hdeg
  exact ⟨some u, by simpa [IsRootPt, ← hev] using hu⟩

theorem exists_rootCond [IsAlgClosed K'] (ψ : K' →+* R) (g : MvPolynomial (Fin 2) k)
    (hh : g.IsHomogeneous g.totalDegree) (hg0 : g ≠ 0) (A B : R)
    (h : eval₂ (ψ.comp (algebraMap k K')) ![A, B] g ∈ IsLocalRing.maximalIdeal R) :
    ∃ p : Option K', IsRootPt (K' := K') g p ∧ RootCond ψ A B p := by
  classical
  set m := IsLocalRing.maximalIdeal R with hm
  set d := g.totalDegree with hdd
  by_cases hB : B ∈ m
  · by_cases h0 : IsRootPt (K' := K') g none
    · exact ⟨none, h0, hB⟩
    have hA : A ∈ m ∧ 1 ≤ d := by
      set χ := Ideal.Quotient.mk m with hχ
      have h1 : χ (eval₂ (ψ.comp (algebraMap k K')) ![A, B] g) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [hom_eval₂] at h1
      have hB0 : χ B = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hB
      have e1 : (fun i => χ (![A, B] i)) = fun i => χ A * (![1, 0] : Fin 2 → R ⧸ m) i := by
        funext i; fin_cases i <;> simp [hB0]
      rw [e1, eval₂_smul_of_isHomogeneous _ g _ hh] at h1
      have h2 := hom_eval₂ g (algebraMap k K') (χ.comp ψ) (![1, 0] : Fin 2 → K')
      have e2 : (fun i => (χ.comp ψ) ((![1, 0] : Fin 2 → K') i)) = ![1, 0] := by
        funext i; fin_cases i <;> simp
      rw [e2] at h2
      have h3 : (χ.comp ψ) (aeval (![1, 0] : Fin 2 → K') g) ≠ 0 := by
        rw [map_ne_zero_iff _ (RingHom.injective _)]
        exact h0
      rw [aeval_def, h2] at h3
      have hd0 : d ≠ 0 := by
        intro hd
        rw [hd, pow_zero, one_mul] at h1
        exact h3 (by simpa [RingHom.comp_assoc] using h1)
      have h4 : (χ A) ^ d = 0 := by
        rcases mul_eq_zero.mp h1 with h5 | h5
        · exact h5
        · exact absurd (by simpa [RingHom.comp_assoc] using h5) h3
      exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp ((pow_eq_zero_iff hd0).1 h4), by omega⟩
    obtain ⟨p, hp⟩ := exists_isRootPt_of_pos (K' := K') g hh hA.2
    refine ⟨p, hp, ?_⟩
    cases p with
    | none => exact hB
    | some u =>
      show A - ψ u * B ∈ m
      exact m.sub_mem hA.1 (m.mul_mem_left _ hB)
  · have hBu : IsUnit B := by
      by_contra hn
      exact hB ((IsLocalRing.mem_maximalIdeal _).2 hn)
    set g' : MvPolynomial (Fin 2) K' := MvPolynomial.map (algebraMap k K') g with hg'
    have hh' : g'.IsHomogeneous d := by
      have := hh.map (algebraMap k K')
      exact this
    have hg0' : g' ≠ 0 := by
      intro h0
      exact hg0 ((MvPolynomial.map_injective _ (algebraMap k K').injective) (by simpa using h0))
    set t : R := A * ↑hBu.unit⁻¹ with ht
    have htB : t * B = A := by
      rw [ht, mul_assoc]; simp
    have hev := eval₂_dehomog_mul ψ g' d hh' t B A htB
    rw [hg', MvPolynomial.eval₂_map] at hev
    rw [hev] at h
    have h5 : (KLOS.Lsim.dehomog g').eval₂ ψ t ∈ m := by
      have : IsUnit (B ^ d) := hBu.pow d
      exact (Ideal.unit_mul_mem_iff_mem m this).1 h
    have hf0 := KLOS.Lsim.dehomog_ne_zero g' d hh' hg0'
    have hsp := IsAlgClosed.splits (KLOS.Lsim.dehomog g')
    set f := KLOS.Lsim.dehomog g' with hf
    have hE : f.eval₂ ψ t = ψ f.leadingCoeff * (f.roots.map (fun r => t - ψ r)).prod := by
      conv_lhs => rw [hsp.eq_prod_roots]
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_multiset_prod, Multiset.map_map]
      congr 2
      exact Multiset.map_congr rfl (fun r _ => by simp)
    have hlc : IsUnit (ψ f.leadingCoeff) :=
      (IsUnit.mk0 _ (Polynomial.leadingCoeff_ne_zero.2 hf0)).map ψ
    rw [hE, Ideal.unit_mul_mem_iff_mem m hlc] at h5
    obtain ⟨y, hy, hym⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem
      (IsLocalRing.maximalIdeal.isMaximal R).isPrime _).1 h5
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
    refine ⟨some r, ?_, ?_⟩
    · have hroot : f.eval r = 0 := (Polynomial.mem_roots hf0).1 hr
      have h6 : f.eval₂ (RingHom.id K') r = 0 := hroot
      rw [hf, KLOS.Lsim.eval₂_dehomog, hg', MvPolynomial.eval₂_map] at h6
      simpa [IsRootPt, aeval_def] using h6
    · show A - ψ r * B ∈ m
      have : A - ψ r * B = (t - ψ r) * B := by rw [sub_mul, htB]
      rw [this]
      exact m.mul_mem_right _ hym

end KLOS.Lsim.Dense
end
