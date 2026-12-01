module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.LineFubiniDefs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option maxSynthPendingDepth 3

/-!
# Constructible homogeneous cones

For a nonzero polynomial `F` on a finite dimensional `k`-space `V`, `homCone F` is the set of
`σ` such that some homogeneous component of `F` does not vanish at `σ`. It is constructible, stable
under nonzero scalars, every point of it can be scaled into `{F ≠ 0}`, and its complement lies in a
hypersurface.
-/

@[expose] public noncomputable section

open KLOS.Bertini MvPolynomial

namespace KLOS.Ji

section

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The homogeneous cone of `F`. -/
def homCone (F : MvPolynomial (Fin (Module.finrank k V)) k) : Set V :=
  {σ | ∃ i, eval (coords (k := k) σ) (homogeneousComponent i F) ≠ 0}

theorem eval_smul_homogeneous {ι : Type*} [Fintype ι] {p : MvPolynomial ι k} {n : ℕ}
    (hp : p.IsHomogeneous n) (c : k) (x : ι → k) :
    eval (c • x) p = c ^ n * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    have := hp (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem homCone_eq (F : MvPolynomial (Fin (Module.finrank k V)) k) :
    homCone F = (⋂ i ∈ Finset.range (F.totalDegree + 1),
      {σ : V | eval (coords (k := k) σ) (homogeneousComponent i F) = 0})ᶜ := by
  ext σ
  simp only [homCone, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iInter, not_forall]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, hi⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    exact hi (by rw [homogeneousComponent_eq_zero _ _ (by omega)]; simp)
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi⟩

theorem IsZConstr.homCone (F : MvPolynomial (Fin (Module.finrank k V)) k) :
    IsZConstr (k := k) (homCone F) := by
  rw [homCone_eq]
  refine IsZConstr.compl ?_
  have : ∀ s : Finset ℕ, IsZConstr (k := k) (⋂ i ∈ s,
      {σ : V | eval (coords (k := k) σ) (homogeneousComponent i F) = 0}) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using IsZConstr.univ
    | insert a s ha ih =>
      simpa [Finset.set_biInter_insert] using (IsZConstr.zero _).inter ih
  exact this _

theorem homCone_smul {F : MvPolynomial (Fin (Module.finrank k V)) k} {σ : V}
    (hσ : σ ∈ homCone F) {c : k} (hc : c ≠ 0) : c • σ ∈ homCone F := by
  obtain ⟨i, hi⟩ := hσ
  refine ⟨i, ?_⟩
  have : coords (k := k) (c • σ) = c • coords (k := k) σ := by
    ext j; simp [coords]
  rw [this, eval_smul_homogeneous (homogeneousComponent_isHomogeneous i F)]
  exact mul_ne_zero (pow_ne_zero _ hc) hi

theorem exists_smul_eval_ne_zero [Infinite k] {F : MvPolynomial (Fin (Module.finrank k V)) k}
    {σ : V} (hσ : σ ∈ homCone F) : ∃ c : k, c ≠ 0 ∧ eval (coords (k := k) (c • σ)) F ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hσ
  set x := coords (k := k) σ
  let P : Polynomial k := ∑ i ∈ Finset.range (F.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent i F)) * Polynomial.X ^ i
  have hev : ∀ c : k, eval (coords (k := k) (c • σ)) F = P.eval c := by
    intro c
    have : coords (k := k) (c • σ) = c • x := by ext j; simp [x, coords]
    conv_lhs => rw [this, ← sum_homogeneousComponent F]
    simp only [map_sum, P, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_smul_homogeneous (homogeneousComponent_isHomogeneous i F)]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hi₀' : i₀ ∈ Finset.range (F.totalDegree + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    exact hi₀ (by rw [homogeneousComponent_eq_zero _ _ (by omega)]; simp)
  have hcoeff : P.coeff i₀ ≠ 0 := by
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i₀ (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd hi₀' h)]
    simpa using hi₀
  have hP : P * Polynomial.X ≠ 0 := mul_ne_zero (fun h => hcoeff (by simp [h])) Polynomial.X_ne_zero
  by_contra hall
  push Not at hall
  apply hP
  apply Polynomial.funext
  intro c
  by_cases hc : c = 0
  · simp [hc]
  · simp [← hev, hall c hc]

theorem exists_component_ne_zero {F : MvPolynomial (Fin (Module.finrank k V)) k} (hF : F ≠ 0) :
    ∃ i₀, homogeneousComponent i₀ F ≠ 0 := by
  by_contra h
  push Not at h
  apply hF
  rw [← sum_homogeneousComponent F]
  simp [h]

theorem compl_homCone_subset {F : MvPolynomial (Fin (Module.finrank k V)) k} {i₀ : ℕ}
    {σ : V} (hσ : σ ∉ homCone F) : eval (coords (k := k) σ) (homogeneousComponent i₀ F) = 0 := by
  by_contra h
  exact hσ ⟨i₀, h⟩

end

end KLOS.Ji
