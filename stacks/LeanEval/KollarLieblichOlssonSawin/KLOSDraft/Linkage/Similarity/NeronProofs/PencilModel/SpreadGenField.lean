module

public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.AdjoinRoot

set_option maxSynthPendingDepth 3

/-!
# A field-theoretic lemma for `generic_geomConn` (step (4) of its proof)

If `g ∈ K[t][y]` is primitive, of positive degree in `y` and of positive degree in `t`, and `K` is
infinite, then there are infinitely many (monic irreducible) `P ∈ K[t]` such that `g` has a root
modulo `P`, i.e. `P ∣ g(t, a)` for some `a ∈ K[t]`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Lsim

variable {K : Type*} [Field K]

/-- For a primitive `g ∈ K[t][y]` and an irreducible `P`, only finitely many constants `c ∈ K`
have `P ∣ g(t, c)`. -/
theorem finite_const_roots_mod (g : K[X][X]) (hg : g.IsPrimitive) (P : K[X]) (hP : Irreducible P) :
    {c : K | P ∣ g.eval (C c)}.Finite := by
  haveI : Fact (Irreducible P) := ⟨hP⟩
  let q := AdjoinRoot.mk P
  have hne : g.map q ≠ 0 := by
    intro h
    apply hP.not_isUnit
    apply hg
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun f => f.coeff i) h
    simp only [coeff_map, coeff_zero] at this
    exact (AdjoinRoot.mk_eq_zero.1 this)
  have hinj : Function.Injective (algebraMap K (AdjoinRoot P)) := (algebraMap K (AdjoinRoot P)).injective
  refine ((g.map q).roots.toFinset.finite_toSet.preimage hinj.injOn).subset ?_
  intro c hc
  simp only [Set.mem_setOf_eq] at hc
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots hne, IsRoot, eval_map]
  have h1 : q (g.eval (C c)) = 0 := AdjoinRoot.mk_eq_zero.2 hc
  rw [← Polynomial.eval₂_at_apply] at h1
  have h2 : q (C c) = algebraMap K (AdjoinRoot P) c := rfl
  rwa [h2] at h1

/-- A coefficient `(g.coeff i).coeff j` of `g(t, c)` as a polynomial in `c`. -/
theorem coeff_eval_C_eq (g : K[X][X]) (j : ℕ) :
    ∃ h : K[X], (∀ i, h.coeff i = (g.coeff i).coeff j) ∧
      ∀ c : K, (g.eval (C c)).coeff j = h.eval c := by
  refine ⟨∑ i ∈ Finset.range (g.natDegree + 1), C ((g.coeff i).coeff j) * X ^ i, ?_, ?_⟩
  · intro i
    rw [finset_sum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hi : i ∈ Finset.range (g.natDegree + 1)
    · simp [hi]
    · have : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by simpa using hi)
      simp [hi, this]
  · intro c
    rw [eval_eq_sum_range, finset_sum_coeff, eval_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← C_pow, coeff_mul_C]
    simp only [eval_mul, eval_C, eval_pow, eval_X]

theorem infinite_monic_irreducible_roots [Infinite K] (g : K[X][X]) (hg : g.IsPrimitive)
    (hnc : ¬ ∃ g0 : K[X], g = g0.map C) :
    {P : K[X] | P.Monic ∧ Irreducible P ∧ ∃ a : K[X], P ∣ g.eval a}.Infinite := by
  classical
  obtain ⟨i, j, hj, hij⟩ : ∃ i j, 1 ≤ j ∧ (g.coeff i).coeff j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hnc
    refine ⟨g.map (evalRingHom 0), ?_⟩
    ext i j
    rw [coeff_map, coeff_map]
    cases j with
    | zero => rw [coeff_C_zero]; exact coeff_zero_eq_eval_zero (g.coeff i)
    | succ j => simp [hcon i (j + 1) (by omega)]
  obtain ⟨h, hh1, hh2⟩ := coeff_eval_C_eq g j
  have hh0 : h ≠ 0 := by
    intro h0
    apply hij
    rw [← hh1 i, h0, coeff_zero]
  intro hfin
  have hsub : (Set.univ : Set K) ⊆ (h.roots.toFinset : Set K) ∪
      ⋃ P ∈ {P : K[X] | P.Monic ∧ Irreducible P ∧ ∃ a : K[X], P ∣ g.eval a},
        {c : K | P ∣ g.eval (C c)} := by
    intro c _
    by_cases hc : c ∈ (h.roots.toFinset : Set K)
    · exact Or.inl hc
    · right
      have hcr : h.eval c ≠ 0 := by
        intro h0
        apply hc
        simp [mem_roots hh0, h0]
      have hnu : ¬ IsUnit (g.eval (C c)) := by
        intro hu
        obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 hu
        apply hcr
        rw [← hh2, ← hr, coeff_C]
        simp [show j ≠ 0 by omega]
      obtain ⟨P, hPm, hPi, hPd⟩ := Polynomial.exists_monic_irreducible_factor _ hnu
      simp only [Set.mem_iUnion]
      exact ⟨P, ⟨hPm, hPi, C c, hPd⟩, hPd⟩
  have hfinU : (Set.univ : Set K).Finite := by
    refine Set.Finite.subset ?_ hsub
    refine (Finset.finite_toSet _).union (hfin.biUnion fun P hP => ?_)
    exact finite_const_roots_mod g hg P hP.2.1
  exact Set.infinite_univ hfinU

end KLOS.Lsim

end
