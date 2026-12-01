module

public import LeanEval.Ore.Lie.PSp.Gauss.Split

/-!
# Gluing a symplectic basis of `⟨v,w⟩^⊥` with the pair `(v,w)`

`pos (n+1) (inl 0) = 0`, `pos (n+1) (inr 0) = 2n+1`, and `inl j.succ`/`inr j.succ` sit at
`pos n (…) + 1`.
-/

public section

namespace CFSG.LeanEval.Ore.PSpGauss

open Module PSpTorus CFSG.FeitThompson
open LinearMap (BilinForm)

variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

lemma pos_inl_zero (n : ℕ) : pos (n + 1) (Sum.inl 0) = 0 := by
  simp [pos]

lemma pos_inr_zero (n : ℕ) : pos (n + 1) (Sum.inr 0) = 2 * n + 1 := by
  simp [pos]; omega

lemma pos_inl_succ (n : ℕ) (j : Fin n) : pos (n + 1) (Sum.inl j.succ) = pos n (Sum.inl j) + 1 := by
  simp [pos]

lemma pos_inr_succ (n : ℕ) (j : Fin n) : pos (n + 1) (Sum.inr j.succ) = pos n (Sum.inr j) + 1 := by
  have := j.2
  simp [pos]; omega

lemma pos_lt_pos_inr_zero (n : ℕ) (a : Fin (n + 1) ⊕ Fin (n + 1)) (ha : a ≠ Sum.inr 0) :
    pos (n + 1) a < 2 * n + 1 := by
  rcases a with i | i
  · have := i.2; simp only [pos, Sum.elim_inl]; omega
  · have hi : (i : ℕ) ≠ 0 := fun h => ha (congrArg Sum.inr (Fin.ext (by simpa using h)))
    have := i.2; simp only [pos, Sum.elim_inr]; omega

lemma zero_lt_pos (n : ℕ) (a : Fin (n + 1) ⊕ Fin (n + 1)) (ha : a ≠ Sum.inl 0) :
    0 < pos (n + 1) a := by
  rcases a with i | i
  · have hi : (i : ℕ) ≠ 0 := fun h => ha (congrArg Sum.inl (Fin.ext (by simpa using h)))
    simp only [pos, Sum.elim_inl]; omega
  · have := i.2; simp only [pos, Sum.elim_inr]; omega

theorem linearIndependent_of_symplectic' {n : ℕ} {β : BilinForm K V} {e f : Fin n → V}
    (hee : ∀ i j, β (e i) (e j) = 0) (hff : ∀ i j, β (f i) (f j) = 0)
    (hef : ∀ i j, β (e i) (f j) = if i = j then 1 else 0) :
    LinearIndependent K (Sum.elim e f) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hx : ∑ i, g (Sum.inl i) • e i + ∑ i, g (Sum.inr i) • f i = 0 := by
    simpa [Fintype.sum_sum_type] using hg
  have key : ∀ j, g (Sum.inl j) = 0 ∧ g (Sum.inr j) = 0 := by
    intro j
    refine ⟨?_, ?_⟩
    · have h := congrArg (fun x => β x (f j)) hx
      simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, hef, hff, map_zero, LinearMap.zero_apply] at h
      simpa using h
    · have h := congrArg (fun x => β (e j) x) hx
      simp only [map_add, map_sum, map_smul, smul_eq_mul, hee, hef, map_zero] at h
      simpa using h
  intro i
  cases i with
  | inl i => exact (key i).1
  | inr i => exact (key i).2

/-- the glued symplectic basis -/
theorem exists_glued_basis {n : ℕ} [FiniteDimensional K V] {ω : BilinForm K V} (hω : ω.IsAlt)
    {v w : V} (hvw : ω v w = 1) (hdim : finrank K V = 2 * (n + 1))
    (bQ : Basis (Fin n ⊕ Fin n) K (hypQ ω v w))
    (hbQ : IsSymplecticBasis (ω.restrict (hypQ ω v w)) bQ) :
    ∃ b : Basis (Fin (n + 1) ⊕ Fin (n + 1)) K V, IsSymplecticBasis ω b ∧
      b (Sum.inl 0) = v ∧ b (Sum.inr 0) = w ∧
      (∀ j : Fin n, b (Sum.inl j.succ) = (bQ (Sum.inl j) : V)) ∧
      (∀ j : Fin n, b (Sum.inr j.succ) = (bQ (Sum.inr j) : V)) := by
  classical
  set E : Fin (n + 1) → V := Fin.cases v (fun j => (bQ (Sum.inl j) : V)) with hEdef
  set F : Fin (n + 1) → V := Fin.cases w (fun j => (bQ (Sum.inr j) : V)) with hFdef
  have hE0 : E 0 = v := rfl
  have hF0 : F 0 = w := rfl
  have hEs : ∀ j : Fin n, E j.succ = (bQ (Sum.inl j) : V) := fun j => rfl
  have hFs : ∀ j : Fin n, F j.succ = (bQ (Sum.inr j) : V) := fun j => rfl
  have hvq : ∀ q : hypQ ω v w, ω v q = 0 := fun q => ((mem_hypQ).1 q.2).1
  have hwq : ∀ q : hypQ ω v w, ω w q = 0 := fun q => ((mem_hypQ).1 q.2).2
  have hqv : ∀ q : hypQ ω v w, ω q v = 0 := fun q => by
    rw [alt_swap hω q v, hvq]; simp
  have hqw : ∀ q : hypQ ω v w, ω q w = 0 := fun q => by
    rw [alt_swap hω q w, hwq]; simp
  have hwv : ω w v = -1 := by rw [alt_swap hω w v, hvw]
  have hvv : ω v v = 0 := hω v
  have hww : ω w w = 0 := hω w
  have hres : ∀ x y : hypQ ω v w, ω (x : V) (y : V) = (ω.restrict (hypQ ω v w)) x y := fun x y => by
    simp [LinearMap.BilinForm.restrict_apply]
  have hEE : ∀ i j, ω (E i) (E j) = 0 := by
    refine Fin.cases (Fin.cases ?_ ?_) fun i => Fin.cases ?_ ?_
    · exact hvv
    · intro j; rw [hE0, hEs]; exact hvq _
    · rw [hE0, hEs]; exact hqv _
    · intro j; rw [hEs, hEs, hres]; exact hbQ.inl_inl i j
  have hFF : ∀ i j, ω (F i) (F j) = 0 := by
    refine Fin.cases (Fin.cases ?_ ?_) fun i => Fin.cases ?_ ?_
    · exact hww
    · intro j; rw [hF0, hFs]; exact hwq _
    · rw [hF0, hFs]; exact hqw _
    · intro j; rw [hFs, hFs, hres]; exact hbQ.inr_inr i j
  have hEF : ∀ i j, ω (E i) (F j) = if i = j then 1 else 0 := by
    refine Fin.cases (Fin.cases ?_ ?_) fun i => Fin.cases ?_ ?_
    · rw [hE0, hF0, if_pos rfl]; exact hvw
    · intro j
      rw [hE0, hFs, if_neg (Fin.succ_ne_zero j).symm]
      exact hvq _
    · rw [hEs, hF0, if_neg (Fin.succ_ne_zero i)]
      exact hqw _
    · intro j
      rw [hEs, hFs, hres, hbQ.inl_inr i j]
      simp [Fin.succ_inj]
  have hli : LinearIndependent K (Sum.elim E F) := linearIndependent_of_symplectic' hEE hFF hEF
  have hcard : Fintype.card (Fin (n + 1) ⊕ Fin (n + 1)) = finrank K V := by
    rw [hdim]
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hb : ∀ i, (basisOfLinearIndependentOfCardEqFinrank hli hcard) i = Sum.elim E F i := by
    intro i
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [hb, hb]; exact hEE i j
  · intro i j; rw [hb, hb]; exact hFF i j
  · intro i j; rw [hb, hb]; exact hEF i j
  · rw [hb]; rfl
  · rw [hb]; rfl
  · intro j; rw [hb]; rfl
  · intro j; rw [hb]; rfl

end CFSG.LeanEval.Ore.PSpGauss
