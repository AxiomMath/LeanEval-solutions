module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Polynomial.Content

set_option maxSynthPendingDepth 3

/-!
# Homogenisation of a one-variable polynomial (algebra for `exists_form_of_closedPoint`)

`g = Y^d P(X/Y) ∈ K[X,Y]` for `P ∈ K[t]` of degree `d`, together with its evaluation formulae.
-/

@[expose] public noncomputable section

open Polynomial

universe u

namespace KLOS.Lsim

variable {K : Type u} [Field K]

/-- `g ∈ K[X₀, X₁]` is the homogenisation `X₁^d P(X₀ / X₁)` of `P ∈ K[t]`, `d = natDegree P ≥ 1`.
The clauses are the evaluation formulae used on stalks:
* `eval_left`:  `g(a, u) = u^d P(t)` whenever `t u = a`;
* `eval_right`: `g(a, u) = a^d P^{rev}(s)` whenever `s a = u` (`P^{rev}` the reversed polynomial,
  whose constant coefficient is the leading coefficient of `P`);
* `mem_ideal`: `g(a, u) ∈ I` if `a, u ∈ I` (as `g` is homogeneous of positive degree). -/
structure IsHomogenization (g : MvPolynomial (Fin 2) K) (P : K[X]) : Prop where
  homog : g.IsHomogeneous P.natDegree
  natDegree_pos : 1 ≤ P.natDegree
  eval_left : ∀ {R : Type u} [CommRing R] (φ : K →+* R) (a u t : R), t * u = a →
    MvPolynomial.eval₂ φ ![a, u] g = u ^ P.natDegree * P.eval₂ φ t
  eval_right : ∀ {R : Type u} [CommRing R] (φ : K →+* R) (a u s : R), s * a = u →
    MvPolynomial.eval₂ φ ![a, u] g = a ^ P.natDegree * P.reverse.eval₂ φ s
  mem_ideal : ∀ {R : Type u} [CommRing R] (φ : K →+* R) (I : Ideal R) (a u : R), a ∈ I → u ∈ I →
    MvPolynomial.eval₂ φ ![a, u] g ∈ I


section Aux

variable {R : Type*} [CommRing R]

lemma eval₂_homogenize_eq_sum (P : K[X]) {d : ℕ} (hd : P.natDegree ≤ d) (φ : K →+* R) (a u : R) :
    MvPolynomial.eval₂ φ ![a, u] (P.homogenize d) =
      ∑ k ∈ Finset.range (d + 1), φ (P.coeff k) * (a ^ k * u ^ (d - k)) := by
  simp only [Polynomial.homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [MvPolynomial.eval₂_monomial, Finsupp.update_eq_add_single, Finsupp.prod_add_index',
    Finsupp.prod_single_index, Finsupp.prod_single_index]
  · simp
  all_goals simp_all [pow_add]

lemma eval₂_homogenize_left (P : K[X]) (φ : K →+* R) (a u t : R) (h : t * u = a) :
    MvPolynomial.eval₂ φ ![a, u] (P.homogenize P.natDegree) = u ^ P.natDegree * P.eval₂ φ t := by
  rw [eval₂_homogenize_eq_sum P le_rfl, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  subst h
  have : u ^ P.natDegree = u ^ k * u ^ (P.natDegree - k) := by rw [← pow_add]; congr 1; omega
  rw [this]; ring

lemma eval₂_homogenize_right (P : K[X]) (φ : K →+* R) (a u s : R) (h : s * a = u) :
    MvPolynomial.eval₂ φ ![a, u] (P.homogenize P.natDegree) =
      a ^ P.natDegree * P.reverse.eval₂ φ s := by
  rw [eval₂_homogenize_eq_sum P le_rfl,
    Polynomial.eval₂_eq_sum_range' φ (n := P.natDegree + 1)
      (Nat.lt_succ_of_le P.reverse_natDegree_le), Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  subst h
  have h1 : P.natDegree + 1 - 1 - k = P.natDegree - k := by omega
  have h2 : P.natDegree - (P.natDegree - k) = k := by omega
  rw [h1, Polynomial.coeff_reverse, Polynomial.revAt_le (by omega), h2]
  have : a ^ P.natDegree = a ^ k * a ^ (P.natDegree - k) := by rw [← pow_add]; congr 1; omega
  rw [this]; ring

lemma eval₂_homogenize_mem (P : K[X]) (hd : 1 ≤ P.natDegree) (φ : K →+* R) (I : Ideal R)
    (a u : R) (ha : a ∈ I) (hu : u ∈ I) :
    MvPolynomial.eval₂ φ ![a, u] (P.homogenize P.natDegree) ∈ I := by
  rw [eval₂_homogenize_eq_sum P le_rfl]
  refine Ideal.sum_mem _ fun k hk => ?_
  apply Ideal.mul_mem_left
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem I hu _ (by omega))
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem I ha _ hk0)

end Aux

section Irr

/-- The graded embedding `X_i ↦ X_i T`, recording the degree in the extra variable `T`. -/
def psi : MvPolynomial (Fin 2) K →ₐ[K] (MvPolynomial (Fin 2) K)[X] :=
  MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X

lemma psi_X (i : Fin 2) :
    psi (MvPolynomial.X i : MvPolynomial (Fin 2) K) =
      Polynomial.C (MvPolynomial.X i) * Polynomial.X := by
  simp [psi]

lemma psi_C (c : K) :
    psi (MvPolynomial.C c : MvPolynomial (Fin 2) K) = Polynomial.C (MvPolynomial.C c) := by
  simp [psi, MvPolynomial.algebraMap_eq]

lemma psi_monomial (m : Fin 2 →₀ ℕ) (c : K) :
    psi (MvPolynomial.monomial m c) =
      Polynomial.C (MvPolynomial.monomial m c) * Polynomial.X ^ m.degree := by
  have hm : (MvPolynomial.monomial m c : MvPolynomial (Fin 2) K) =
      MvPolynomial.C c * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, mul_assoc]
  rw [hm, Finsupp.degree_eq_sum, Fin.sum_univ_two]
  simp only [map_mul, map_pow, psi_X, psi_C, Polynomial.C_mul, Polynomial.C_pow, mul_pow, pow_add]
  ring

lemma coeff_psi (u : MvPolynomial (Fin 2) K) (k : ℕ) :
    (psi u).coeff k = MvPolynomial.homogeneousComponent k u := by
  induction u using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [psi_monomial, Polynomial.coeff_C_mul_X_pow]
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases h : k = m.degree
    · subst h
      simp only [if_true]
      by_cases hd : d.degree = m.degree
      · simp [hd]
      · simp [hd, MvPolynomial.coeff_monomial]
        intro hh; subst hh; exact absurd rfl hd
    · simp only [h, if_false, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hd : d.degree = k
      · simp only [hd, if_true, MvPolynomial.coeff_monomial]
        rw [if_neg]; rintro rfl; exact h hd.symm
      · simp [hd]
  | add p q hp hq => simp [hp, hq]

lemma eval_one_psi (u : MvPolynomial (Fin 2) K) : (psi u).eval 1 = u := by
  induction u using MvPolynomial.induction_on with
  | C a => simp [psi_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => simp [hp, psi_X]

lemma isHomogeneous_of_mul {u v g : MvPolynomial (Fin 2) K} {d : ℕ} (hg : g.IsHomogeneous d)
    (hg0 : g ≠ 0) (h : u * v = g) : ∃ n, u.IsHomogeneous n := by
  have hpsi : psi g = Polynomial.monomial d g := by
    ext k : 1
    rw [coeff_psi, Polynomial.coeff_monomial, MvPolynomial.homogeneousComponent_of_mem hg]
    simp only [eq_comm]
  have hu0 : u ≠ 0 := by rintro rfl; simp at h; exact hg0 h.symm
  have hv0 : v ≠ 0 := by rintro rfl; simp at h; exact hg0 h.symm
  have hp0 : psi u ≠ 0 := fun h0 => hu0 (by rw [← eval_one_psi u, h0]; simp)
  have hq0 : psi v ≠ 0 := fun h0 => hv0 (by rw [← eval_one_psi v, h0]; simp)
  have hm : psi u * psi v = Polynomial.monomial d g := by rw [← map_mul, h, hpsi]
  have h1 := Polynomial.natDegree_mul hp0 hq0
  have h2 := Polynomial.natTrailingDegree_mul hp0 hq0
  rw [hm, Polynomial.natDegree_monomial_eq _ hg0] at h1
  rw [hm, Polynomial.natTrailingDegree_monomial hg0] at h2
  have h3 := Polynomial.natTrailingDegree_le_natDegree (psi u)
  have h4 := Polynomial.natTrailingDegree_le_natDegree (psi v)
  have h5 : (psi u).natTrailingDegree = (psi u).natDegree := by omega
  set n := (psi u).natDegree
  have hmon : psi u = Polynomial.monomial n ((psi u).coeff n) := by
    ext k : 1
    rw [Polynomial.coeff_monomial]
    split_ifs with hk
    · rw [hk]
    · rcases lt_or_gt_of_ne (Ne.symm hk) with hlt | hlt
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have hu : u = (psi u).coeff n := by
    conv_lhs => rw [← eval_one_psi u, hmon]
    simp
  refine ⟨n, ?_⟩
  rw [coeff_psi] at hu
  rw [hu]
  exact MvPolynomial.homogeneousComponent_isHomogeneous n u

lemma isUnit_of_dehomogenize {u w g : MvPolynomial (Fin 2) K} {n d : ℕ} (hgw : g = u * w)
    (hc : g.coeff (Finsupp.single 0 d) ≠ 0) (hu : u.IsHomogeneous n)
    (hφ : IsUnit (MvPolynomial.aeval ![(Polynomial.X : K[X]), 1] u)) : IsUnit u := by
  obtain ⟨c, hcu, hcC⟩ := Polynomial.isUnit_iff.mp hφ
  have hueq : u = Polynomial.homogenize (Polynomial.C c) n :=
    (Polynomial.homogenize_eq_of_isHomogeneous hu hcC.symm).symm
  rw [Polynomial.homogenize_C] at hueq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hueq]; simpa using hcu.map (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
  · exfalso
    apply hc
    have : g = (MvPolynomial.C c * w) * MvPolynomial.monomial (Finsupp.single 1 n) 1 := by
      have hX : (MvPolynomial.monomial (Finsupp.single 1 n) (1 : K) : MvPolynomial (Fin 2) K) =
          MvPolynomial.X 1 ^ n := by simp [MvPolynomial.X_pow_eq_monomial]
      rw [hgw, hueq, hX]; ring
    rw [this, MvPolynomial.coeff_mul_monomial', if_neg]
    intro hle
    have := hle 1
    simp at this
    omega

lemma irreducible_homogenize (P : K[X]) (hP : Irreducible P) (hd : 1 ≤ P.natDegree) :
    Irreducible (P.homogenize P.natDegree) := by
  set d := P.natDegree with hd_def
  set g := P.homogenize d with hg_def
  have hg0 : g ≠ 0 := fun h => hP.ne_zero ((Polynomial.homogenize_eq_zero_iff le_rfl).mp h)
  have hgh : g.IsHomogeneous d := Polynomial.isHomogeneous_homogenize P
  have hc : g.coeff (Finsupp.single 0 d) ≠ 0 := by
    rw [hg_def, Polynomial.coeff_homogenize]
    simp only [Finsupp.single_apply]
    simp [hd_def]
    exact hP.ne_zero
  have hφg : MvPolynomial.aeval ![(Polynomial.X : K[X]), 1] g = P :=
    Polynomial.aeval_homogenize_X_one P le_rfl
  refine ⟨?_, fun u v huv => ?_⟩
  · intro hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have h1 := MvPolynomial.totalDegree_mul_of_isDomain hg0
      (right_ne_zero_of_mul_eq_one hw)
    rw [hw, hgh.totalDegree hg0] at h1
    simp at h1
    omega
  · have hu0 : u ≠ 0 := by rintro rfl; simp at huv; exact hg0 huv
    have hv0 : v ≠ 0 := by rintro rfl; simp at huv; exact hg0 huv
    obtain ⟨n, hn⟩ := isHomogeneous_of_mul hgh hg0 huv.symm
    obtain ⟨m, hm⟩ := isHomogeneous_of_mul hgh hg0 (mul_comm v u ▸ huv.symm)
    have hprod : MvPolynomial.aeval ![(Polynomial.X : K[X]), 1] u *
        MvPolynomial.aeval ![(Polynomial.X : K[X]), 1] v = P := by
      rw [← map_mul, ← huv, hφg]
    rcases hP.isUnit_or_isUnit hprod.symm with h | h
    · exact Or.inl (isUnit_of_dehomogenize huv hc hn h)
    · exact Or.inr (isUnit_of_dehomogenize (by rw [huv, mul_comm]) hc hm h)

end Irr

/-- **The homogenisation of an irreducible polynomial is an irreducible binary form.** -/
theorem exists_homogenization (P : K[X]) (hP : Irreducible P) :
    ∃ g : MvPolynomial (Fin 2) K, IsHomogenization g P ∧ Irreducible g ∧
      g.totalDegree = P.natDegree := by
  have hd : 1 ≤ P.natDegree := hP.natDegree_pos
  have hg0 : P.homogenize P.natDegree ≠ 0 :=
    fun h => hP.ne_zero ((Polynomial.homogenize_eq_zero_iff le_rfl).mp h)
  refine ⟨P.homogenize P.natDegree, ⟨Polynomial.isHomogeneous_homogenize P, hd, ?_, ?_, ?_⟩,
    irreducible_homogenize P hP hd, (Polynomial.isHomogeneous_homogenize P).totalDegree hg0⟩
  · intro R _ φ a u t h
    exact eval₂_homogenize_left P φ a u t h
  · intro R _ φ a u s h
    exact eval₂_homogenize_right P φ a u s h
  · intro R _ φ I a u ha hu
    exact eval₂_homogenize_mem P hd φ I a u ha hu

end KLOS.Lsim

end
