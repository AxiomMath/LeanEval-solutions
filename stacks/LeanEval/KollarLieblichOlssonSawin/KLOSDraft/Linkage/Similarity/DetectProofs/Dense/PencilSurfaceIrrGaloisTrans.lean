module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrForms
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadPolyB
public import Mathlib.FieldTheory.Minpoly.IsConjRoot

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C(C2) algebra: the Galois group acts transitively on the zeros of an irreducible binary form
-/

@[expose] public noncomputable section

open MvPolynomial

universe u

namespace KLOS.Lsim.Dense

variable {k : Type u} [Field k] {K' : Type u} [Field K'] [Algebra k K']

theorem X_one_dvd_of_coeff_eq_zero (g : MvPolynomial (Fin 2) k)
    (hh : g.IsHomogeneous g.totalDegree) (h0 : g.coeff (Finsupp.single 0 g.totalDegree) = 0) :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∣ g := by
  classical
  rw [g.as_sum]
  refine Finset.dvd_sum fun m hm => ?_
  rw [MvPolynomial.X_dvd_monomial]
  right
  intro h1m
  have h := hom_deg g hh m hm
  have : m = Finsupp.single 0 g.totalDegree := by
    ext i; fin_cases i <;> simp <;> omega
  rw [this] at hm
  exact (mem_support_iff.mp hm) h0

/-- An irreducible binary form cannot have both `[1:0]` and a finite point as zeros. -/
theorem not_isRootPt_none_of_some (g : MvPolynomial (Fin 2) k)
    (hh : g.IsHomogeneous g.totalDegree) (hirr : Irreducible g) (u : K')
    (hu : IsRootPt (K' := K') g (some u)) : ¬ IsRootPt (K' := K') g none := by
  intro hroot
  simp only [IsRootPt] at hroot hu
  rw [aeval_one_zero K' g hh] at hroot
  have h0 : g.coeff (Finsupp.single 0 g.totalDegree) = 0 :=
    (map_eq_zero_iff _ (algebraMap k K').injective).mp hroot
  obtain ⟨h, hg⟩ := X_one_dvd_of_coeff_eq_zero g hh h0
  have hX1 : ¬ IsUnit (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) := by
    intro hu'
    obtain ⟨v, hv⟩ := hu'.exists_right_inv
    have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : k))) hv
    simp at this
  rcases hirr.isUnit_or_isUnit hg with hu' | hu'
  · exact hX1 hu'
  · have := (hu'.map (MvPolynomial.aeval (![u, 1] : Fin 2 → K')))
    rw [hg, map_mul] at hu
    simp at hu
    exact this.ne_zero hu


theorem natDegree_dehomog_le (g : MvPolynomial (Fin 2) k) (hh : g.IsHomogeneous g.totalDegree) :
    (KLOS.Lsim.dehomog g).natDegree ≤ g.totalDegree := by
  classical
  unfold KLOS.Lsim.dehomog
  rw [MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have h := hom_deg g hh m hm
  simp only [Fin.prod_univ_two]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  refine (Polynomial.natDegree_pow_le).trans ?_
  simp
  omega

theorem homogenize_dehomog (g : MvPolynomial (Fin 2) k) (hh : g.IsHomogeneous g.totalDegree) :
    (KLOS.Lsim.dehomog g).homogenize g.totalDegree = g := by
  refine Polynomial.homogenize_eq_of_isHomogeneous hh ?_
  rfl

theorem exists_algEquiv_of_some [IsAlgClosure k K'] (g : MvPolynomial (Fin 2) k)
    (hh : g.IsHomogeneous g.totalDegree) (hirr : Irreducible g) (u u' : K')
    (hu : IsRootPt (K' := K') g (some u)) (hu' : IsRootPt (K' := K') g (some u')) :
    ∃ γ : K' ≃ₐ[k] K', γ u = u' := by
  haveI : Algebra.IsAlgebraic k K' := inferInstance
  set d := g.totalDegree with hd
  set f := KLOS.Lsim.dehomog g with hf
  have hf0 : f ≠ 0 := KLOS.Lsim.dehomog_ne_zero g d hh hirr.ne_zero
  have hfu : Polynomial.aeval u f = 0 := by
    rw [Polynomial.aeval_def, hf, KLOS.Lsim.eval₂_dehomog]
    simpa [IsRootPt, aeval_def] using hu
  have hfdeg := natDegree_dehomog_le g hh
  set m := minpoly k u with hm
  have hmirr : Irreducible m := minpoly.irreducible (Algebra.IsIntegral.isIntegral u)
  obtain ⟨q, hq⟩ := minpoly.dvd k u hfu
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hf0 hq
  have hm0 : m ≠ 0 := hmirr.ne_zero
  have hdeg : m.natDegree + q.natDegree ≤ d := by
    rw [← Polynomial.natDegree_mul hm0 hq0, ← hq]; exact hfdeg
  have hg : g = m.homogenize m.natDegree * q.homogenize (d - m.natDegree) := by
    conv_lhs => rw [← homogenize_dehomog g hh]
    rw [← hd, ← hf, hq, ← Polynomial.homogenize_mul m q le_rfl (by omega)]
    congr 1
    omega
  have hHirr : Irreducible (m.homogenize m.natDegree) :=
    KLOS.Lsim.irreducible_homogenize m hmirr hmirr.natDegree_pos
  have hqu : IsUnit (q.homogenize (d - m.natDegree)) := by
    rcases hirr.isUnit_or_isUnit hg with h | h
    · exact absurd h hHirr.not_isUnit
    · exact h
  have hev : Polynomial.aeval u' m = 0 := by
    have h1 : aeval (![u', 1] : Fin 2 → K') g = 0 := hu'
    rw [hg, map_mul] at h1
    have h2 := (hqu.map (MvPolynomial.aeval (![u', 1] : Fin 2 → K'))).ne_zero
    have h3 : aeval (![u', 1] : Fin 2 → K') (m.homogenize m.natDegree) = 0 :=
      (mul_eq_zero.mp h1).resolve_right h2
    rwa [Polynomial.aeval_homogenize_of_eq_one le_rfl _ (by simp)] at h3
  have hmin : m = minpoly k u' :=
    minpoly.eq_of_irreducible_of_monic hmirr hev (minpoly.monic (Algebra.IsIntegral.isIntegral u))
  have hconj : IsConjRoot k u u' := by
    unfold IsConjRoot; rw [← hm, hmin]
  obtain ⟨γ, hγ⟩ := hconj.exists_algEquiv
  exact ⟨γ.symm, by rw [AlgEquiv.symm_apply_eq]; exact hγ.symm⟩

end KLOS.Lsim.Dense
end
