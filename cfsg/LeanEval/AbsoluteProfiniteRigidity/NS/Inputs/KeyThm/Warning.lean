module

public import Mathlib.FieldTheory.Finite.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.warning.Footprint
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.warning.Arith
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.warning.Reduce

/-! # Warning's second theorem — node `kt-warning` (CFSG-free, finite fields) -/

public section

namespace NikolovSegal.KeyThm

open Warning

open MvPolynomial in
theorem warning_core {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ι : Type*} [Fintype ι]
    (n : ℕ) (g : ι → MvPolynomial (Fin n) K)
    (hdeg : ∑ i, (g i).totalDegree < n)
    (hzero : ∃ x : Fin n → K, ∀ i, eval x (g i) = 0) :
    Fintype.card K ^ (n - ∑ i, (g i).totalDegree) ≤
      Fintype.card {x : Fin n → K // ∀ i, eval x (g i) = 0} := by
  classical
  set q := Fintype.card K with hq
  have hq2 : 2 ≤ q := by
    have := Fintype.one_lt_card (α := K)
    omega
  set D := ∑ i, (g i).totalDegree with hD
  set P : MvPolynomial (Fin n) K := ∏ i, (1 - (g i) ^ (q - 1)) with hP
  have hPeval : ∀ x : Fin n → K, eval x P = if (∀ i, eval x (g i) = 0) then 1 else 0 := by
    intro x
    rw [hP, map_prod]
    split_ifs with h
    · apply Finset.prod_eq_one
      intro i _
      simp [h i, zero_pow (by omega : q - 1 ≠ 0)]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have h1 : eval x (g i) ^ (q - 1) = 1 := FiniteField.pow_card_sub_one_eq_one _ hi
      simp [h1]
  have hPdeg : P.totalDegree ≤ D * (q - 1) := by
    rw [hP]
    refine (totalDegree_finset_prod _ _).trans ?_
    rw [hD, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hneg : ∀ p : MvPolynomial (Fin n) K, (-p).totalDegree ≤ p.totalDegree := by
      intro p
      have : -p = C (-1) * p := by simp
      rw [this]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]; simp
    rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans ?_
    rw [totalDegree_one]
    refine max_le (Nat.zero_le _) ((hneg _).trans ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm]
  obtain ⟨x0, hx0⟩ := hzero
  have hR0 : redPoly P ≠ 0 := by
    intro h
    have := eval_redPoly P x0
    rw [h, hPeval, if_pos hx0] at this
    simp at this
  have hRsupp : ∀ m ∈ (redPoly P).support, ∀ i, m i < q := by
    intro m hm i
    obtain ⟨m0, _, rfl⟩ := support_redPoly P hm
    exact redExp_lt hq2 _
  obtain ⟨m, hm, hbound⟩ := footprint n (redPoly P) hR0 hRsupp
  have hsum : ∑ i, m i ≤ D * (q - 1) := by
    obtain ⟨m0, hm0, rfl⟩ := support_redPoly P hm
    have h1 := le_totalDegree hm0
    rw [Finsupp.sum_fintype _ _ (by simp)] at h1
    refine le_trans ?_ (h1.trans hPdeg)
    exact Finset.sum_le_sum fun i _ => by simpa using redExp_le q (m0 i)
  have h1 := prod_sub_ge q D hq2 (fun i => m i) (fun i => hRsupp m hm i) hsum
  rw [Fintype.card_fin] at h1
  have h2 : Fintype.card {x : Fin n → K // eval x (redPoly P) ≠ 0} =
      Fintype.card {x : Fin n → K // ∀ i, eval x (g i) = 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [eval_redPoly, hPeval]
    split_ifs with h <;> simp [h]
  exact h1.trans (hbound.trans h2.le)

/-- **Warning's second theorem**: polynomials `f i` over `F_q` in `n` variables with
`∑ deg fᵢ < n` and a common zero have at least `q^(n - ∑ deg fᵢ)` common zeros. -/
theorem warning_card_zeros {K : Type*} [Field K] [Fintype K] [DecidableEq K] {σ ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι] (f : ι → MvPolynomial σ K)
    (hdeg : ∑ i, (f i).totalDegree < Fintype.card σ)
    (hzero : ∃ x : σ → K, ∀ i, MvPolynomial.eval x (f i) = 0) :
    Fintype.card K ^ (Fintype.card σ - ∑ i, (f i).totalDegree) ≤
      Fintype.card {x : σ → K // ∀ i, MvPolynomial.eval x (f i) = 0} := by
  classical
  set e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ with he
  set g : ι → MvPolynomial (Fin (Fintype.card σ)) K := fun i => MvPolynomial.renameEquiv K e (f i)
    with hg
  have hgdeg : ∀ i, (g i).totalDegree = (f i).totalDegree := fun i =>
    MvPolynomial.totalDegree_renameEquiv e (f i)
  have hgeval : ∀ (y : Fin (Fintype.card σ) → K) i,
      MvPolynomial.eval y (g i) = MvPolynomial.eval (y ∘ e) (f i) := by
    intro y i
    simp [hg, MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
  obtain ⟨x0, hx0⟩ := hzero
  have := warning_core (K := K) (Fintype.card σ) g (by simpa [hgdeg] using hdeg)
    ⟨x0 ∘ e.symm, fun i => by rw [hgeval]; simpa [Function.comp_def] using hx0 i⟩
  simp only [hgdeg] at this
  refine this.trans (le_of_eq (Fintype.card_congr ?_))
  refine Equiv.subtypeEquiv (Equiv.arrowCongr e (Equiv.refl K)).symm ?_
  intro y
  refine forall_congr' fun i => ?_
  rw [hgeval]
  simp [Equiv.arrowCongr, Function.comp_def]

end NikolovSegal.KeyThm
