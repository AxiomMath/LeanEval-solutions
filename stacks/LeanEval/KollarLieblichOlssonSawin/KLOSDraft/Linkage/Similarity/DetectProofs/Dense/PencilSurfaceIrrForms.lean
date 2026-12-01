module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrDefs

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C(C0): algebra of binary forms

For a homogeneous `g ∈ k[X₀, X₁]` of degree `d`:
* `g(1, 0)` is the coefficient of `X₀^d` and `g(0, 1)` the coefficient of `X₁^d`;
* if `g(0,1) = 0` then `X₀ ∣ g`;
* if `g` is irreducible, it has a zero in `ℙ¹(K')`, `K'` algebraically closed.
-/

@[expose] public noncomputable section

open MvPolynomial

universe u

namespace KLOS.Lsim.Dense

section Forms

variable {k : Type u} [Field k] (K' : Type u) [Field K'] [Algebra k K']

theorem hom_deg (g : MvPolynomial (Fin 2) k) (hh : g.IsHomogeneous g.totalDegree)
    (m : Fin 2 →₀ ℕ) (hm : m ∈ g.support) : m 0 + m 1 = g.totalDegree := by
  have := hh (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this

theorem aeval_one_zero (g : MvPolynomial (Fin 2) k) (hh : g.IsHomogeneous g.totalDegree) :
    aeval (![1, 0] : Fin 2 → K') g =
      algebraMap k K' (g.coeff (Finsupp.single 0 g.totalDegree)) := by
  classical
  rw [aeval_def, eval₂_eq']
  simp only [Fin.prod_univ_two]
  rw [Finset.sum_eq_single (Finsupp.single 0 g.totalDegree)]
  · simp
  · intro m hm hne
    have h := hom_deg g hh m hm
    have : m 1 ≠ 0 := by
      intro h1
      apply hne
      ext i; fin_cases i <;> simp <;> omega
    simp [this]
  · intro h; have := notMem_support_iff.mp h; simp [this]

theorem aeval_zero_one (g : MvPolynomial (Fin 2) k) (hh : g.IsHomogeneous g.totalDegree) :
    aeval (![0, 1] : Fin 2 → K') g =
      algebraMap k K' (g.coeff (Finsupp.single 1 g.totalDegree)) := by
  classical
  rw [aeval_def, eval₂_eq']
  simp only [Fin.prod_univ_two]
  rw [Finset.sum_eq_single (Finsupp.single 1 g.totalDegree)]
  · simp
  · intro m hm hne
    have h := hom_deg g hh m hm
    have : m 0 ≠ 0 := by
      intro h1
      apply hne
      ext i; fin_cases i <;> simp <;> omega
    simp [this]
  · intro h; have := notMem_support_iff.mp h; simp [this]

theorem X_zero_dvd_of_coeff_eq_zero (g : MvPolynomial (Fin 2) k)
    (hh : g.IsHomogeneous g.totalDegree) (h0 : g.coeff (Finsupp.single 1 g.totalDegree) = 0) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∣ g := by
  classical
  rw [g.as_sum]
  refine Finset.dvd_sum fun m hm => ?_
  rw [MvPolynomial.X_dvd_monomial]
  right
  intro h0m
  have h := hom_deg g hh m hm
  have : m = Finsupp.single 1 g.totalDegree := by
    ext i; fin_cases i <;> simp <;> omega
  rw [this] at hm
  exact (mem_support_iff.mp hm) h0

/-- **Leaf C0b.**  -/
theorem not_isRootPt_zero (g : MvPolynomial (Fin 2) k)
    (hh : g.IsHomogeneous g.totalDegree) (hirr : Irreducible g)
    (hX0 : ¬ Associated g (MvPolynomial.X 0)) : ¬ IsRootPt (K' := K') g (some 0) := by
  intro hroot
  simp only [IsRootPt] at hroot
  rw [aeval_zero_one K' g hh] at hroot
  have h0 : g.coeff (Finsupp.single 1 g.totalDegree) = 0 :=
    (map_eq_zero_iff _ (algebraMap k K').injective).mp hroot
  obtain ⟨h, hg⟩ := X_zero_dvd_of_coeff_eq_zero g hh h0
  rcases hirr.isUnit_or_isUnit hg with hu | hu
  · exfalso
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : k))) hv
    simp at this
  · exact hX0 ⟨hu.unit⁻¹, by rw [hg, mul_assoc, IsUnit.mul_val_inv hu, mul_one]⟩

/-- **Leaf C0a.**  An irreducible binary form has a zero in `ℙ¹(K')`. -/
theorem exists_isRootPt [IsAlgClosed K'] (g : MvPolynomial (Fin 2) k)
    (hh : g.IsHomogeneous g.totalDegree) (hirr : Irreducible g) :
    ∃ p : Option K', IsRootPt (K' := K') g p := by
  classical
  have hd : 1 ≤ g.totalDegree := by
    by_contra h0
    have h0' : g.totalDegree = 0 := by omega
    have ha := (totalDegree_eq_zero_iff_eq_C).mp h0'
    have : g.coeff 0 ≠ 0 := fun h => hirr.ne_zero (by rw [ha, h]; simp)
    exact hirr.not_isUnit (by rw [ha]; exact (IsUnit.mk0 _ this).map C)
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

end Forms

end KLOS.Lsim.Dense

end
