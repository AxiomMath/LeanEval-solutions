module

public import LeanEval.Ore.Lie.GLFactor.FromCyc
public import LeanEval.Ore.Lie.GLFactor.WeakSmallPoly
public import LeanEval.Ore.Lie.GLCore.Master

/-!
# `GLF.weak_factor_core` for `q ∈ {2, 3}` (adapter from the glcore masters)

**Note (statement bug found while writing this file).** Without the hypothesis `rank (P - 1) ≠ 1` at `q = 2`
the statement of `GLF.weak_factor` is FALSE for `n ∈ {3,4,5}`.  Counterexample at `n = 3`:
`P = 1 + E₁₂ ∈ SL₃(𝔽₂)`.  `WeakReg s` over `𝔽₂` with `n ∈ {3,4,5}` forces `charpoly s` irreducible
(a linear factor is eigenvalue `1`; `X²+X+1` has `ω·ω² = 1`; the irreducible quartic `X⁴+X³+X²+X+1` has
`λ·λ⁴ = 1`).  If `t ~ s` and `s t⁻¹` is a transvection then `s - t` has rank one, so
`vᵀ p(t) u = 0` for all polynomials `p`, i.e. `u` is not a cyclic vector, impossible for irreducible charpoly.
Brute force: `{ s (g s g⁻¹)⁻¹ }` over the elements `s` of order 7 contains 147 elements, none a transvection
(`numerics/glcore/brute3.py`).  For `n = 6` the transvection needs `f = (X³+X+1)²` (not a coprime split).
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {n : ℕ} {K : Type} [Field K] [Finite K]

/-- Generalised adapter: weak regularity is supplied as a hypothesis on the characteristic polynomial,
and the determinant adjustment may use either a non-square value `f(c)` or the fact that all elements
are squares (characteristic `2`). -/
theorem weak_factor_of_cycfact_gen (P : GL (Fin n) K) (f : Polynomial K)
    (hf : GLCore.CycFact f (P : Matrix (Fin n) (Fin n) K))
    (hW : ∀ s : GL (Fin n) K, GLCore.IsCyc (s : Matrix (Fin n) (Fin n) K) f →
      WeakReg (s : Matrix (Fin n) (Fin n) K))
    (hsqdet : IsSquare (((-1 : K)) ^ n * f.coeff 0))
    (hadj : (∀ x : K, IsSquare x) ∨ ((2 : K) ≠ 0 ∧ ∃ c : K, f.eval c ≠ 0 ∧ ¬ IsSquare (f.eval c))) :
    ∃ s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      P = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  classical
  obtain ⟨s, g, hsC, hP⟩ := GLCore.cycFact_conj_form (Matrix.isUnits_det_units P) hf
  have hcs : (s : Matrix (Fin n) (Fin n) K).charpoly = f := hsC.1
  have hcharconj : ∀ g' : GL (Fin n) K,
      GLCore.IsCyc ((g' * s * g'⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) f := by
    intro g'
    have := GLCore.isCyc_conjM (g' : Matrix (Fin n) (Fin n) K) ((g'⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      g'.mul_inv g'.inv_mul hsC
    simpa [Units.val_mul] using this
  have hdetS : (s : Matrix (Fin n) (Fin n) K).det = ((-1 : K)) ^ n * f.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hcs]; simp
  obtain ⟨g₀, hg₀eq, hg₀sq⟩ : ∃ g₀ : GL (Fin n) K, g₀ * s * g₀⁻¹ = g * s * g⁻¹ ∧
      IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) := by
    by_cases hsq : IsSquare ((g : Matrix (Fin n) (Fin n) K).det)
    · exact ⟨g, rfl, hsq⟩
    · rcases hadj with hall | ⟨h2, c, hc0, hcn⟩
      · exact absurd (hall _) hsq
      · have hdetZ : ((c • (1 : Matrix (Fin n) (Fin n) K) - (s : Matrix (Fin n) (Fin n) K))).det =
            f.eval c := by
          rw [← hcs, Matrix.eval_charpoly]; simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
        have hZu : IsUnit (c • (1 : Matrix (Fin n) (Fin n) K) - (s : Matrix (Fin n) (Fin n) K)) := by
          rw [Matrix.isUnit_iff_isUnit_det, hdetZ]; exact isUnit_iff_ne_zero.2 hc0
        refine ⟨g * hZu.unit, ?_, ?_⟩
        · have hcomm : (hZu.unit : GL (Fin n) K) * s = s * hZu.unit := by
            apply Units.ext
            show (c • (1 : Matrix (Fin n) (Fin n) K) - (s : Matrix (Fin n) (Fin n) K)) *
                (s : Matrix (Fin n) (Fin n) K) =
              (s : Matrix (Fin n) (Fin n) K) * (c • (1 : Matrix (Fin n) (Fin n) K) -
                (s : Matrix (Fin n) (Fin n) K))
            simp [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]
          calc g * hZu.unit * s * (g * hZu.unit)⁻¹ = g * (hZu.unit * s * hZu.unit⁻¹) * g⁻¹ := by group
            _ = g * s * g⁻¹ := by rw [hcomm]; group
        · rw [Units.val_mul, Matrix.det_mul]
          have : (hZu.unit : Matrix (Fin n) (Fin n) K).det = f.eval c := hdetZ
          rw [this]
          exact isSquare_mul_of_not_isSquare h2 hsq hcn
  refine ⟨s, g₀, hW s hsC, hW _ (hcharconj g₀), ?_, hg₀sq, ?_⟩
  · rw [hdetS]; exact hsqdet
  · apply Units.ext
    rw [hg₀eq]
    exact hP

/-- all elements of a field with two elements are squares -/
theorem isSquare_of_card_two (hK : Nat.card K = 2) (x : K) : IsSquare x :=
  ⟨x, by
    have h := GLCore.pow_natCard (K := K) x
    rw [hK] at h
    rw [← sq]; exact h.symm⟩

/-- `q = 2`, Good classes. -/
theorem weak_factor_two_good (hK : Nat.card K = 2) (hn : 3 ≤ n) (P : GL (Fin n) K)
    (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1) (hG : GLCore.Good2 (P : Matrix (Fin n) (Fin n) K)) :
    ∃ s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      P = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  have h2 : (2 : K) = 0 := GLCore.two_eq_zero_of_card_two hK
  have h2' : ((2 : ℕ) : K[X]) = 0 := by
    have := GLCore.polyC_two_zero (K := K) h2
    simpa using this
  have hall := isSquare_of_card_two hK
  have hsq : ∀ m : ℕ, IsSquare (((-1 : K)) ^ m * ((0 : K))) ∨ True := fun _ => Or.inr trivial
  rcases Nat.lt_or_ge (n % 3) 1 with h0 | h0
  · -- n = 3a
    obtain ⟨a, rfl⟩ : ∃ a, n = 3 * a := ⟨n / 3, by omega⟩
    have hf := GLCore.master_two hK a 0 1 (Or.inl ⟨rfl, rfl, by omega⟩) P hdet hG
    refine weak_factor_of_cycfact_gen P _ hf ?_ (hall _) (Or.inl hall)
    intro s hs
    replace hs := hs.1
    refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) ?_
    rw [hs]; exact WF.cop_rev_2_A_one (by exact_mod_cast h2') a
  · rcases Nat.lt_or_ge (n % 3) 2 with h1 | h1
    · obtain ⟨a, rfl⟩ : ∃ a, n = 3 * a + 4 := ⟨(n - 4) / 3, by omega⟩
      have hf := GLCore.master_two hK a 4 _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) P hdet hG
      refine weak_factor_of_cycfact_gen P _ hf ?_ (hall _) (Or.inl hall)
      intro s hs
      replace hs := hs.1
      refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) ?_
      rw [hs]; exact WF.cop_rev_2_A_B (by exact_mod_cast h2') a
    · obtain ⟨a, rfl⟩ : ∃ a, n = 3 * a + 5 := ⟨(n - 5) / 3, by omega⟩
      have hf := GLCore.master_two hK a 5 _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) P hdet hG
      refine weak_factor_of_cycfact_gen P _ hf ?_ (hall _) (Or.inl hall)
      intro s hs
      replace hs := hs.1
      refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) ?_
      rw [hs]; exact WF.cop_rev_2_A_C (by exact_mod_cast h2') a

/-! ### `q = 3` -/

namespace WF

open GLCore

/-- master for `q = 3` with an arbitrary tail having `r(0) ≠ 0` (no irreducibility needed). -/
theorem master_three_gen' (hK : Nat.card K = 3) {r : K[X]} {e : ℕ}
    (hr : r.Monic) (hr0 : r.coeff 0 ≠ 0) (hcop : IsCoprime (X ^ 2 + X - 1 : K[X]) r)
    (hre : r.natDegree = e) (he : 3 ≤ e)
    (hbase : ∀ S : Matrix (Fin e) (Fin e) K, S.det = 1 → Good3 S → CycFact r S)
    (b : ℕ) (A : Matrix (Fin (2 * b + e)) (Fin (2 * b + e)) K) (hdet : A.det = 1)
    (hA : Good3 A) : CycFact ((X ^ 2 + X - 1 : K[X]) ^ b * r) A := by
  rcases b with _ | b'
  · have key : ∀ m, m = e → ∀ A : Matrix (Fin m) (Fin m) K, A.det = 1 → Good3 A →
        CycFact r A := by
      intro m hm; subst hm; exact hbase
    simpa using key _ (by simp) A hdet hA
  · obtain ⟨c, hc⟩ := exists_ne_zero_vec (K := K) (2 * (b' + 1) + e) (by omega)
    exact (tower_three hK hr hre hr0 hcop he hbase b' _ rfl A hdet hA c c hc hc).cycFact

theorem isCyc_neg_of_even {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι K} {f : K[X]}
    (hB : GLCore.IsCyc B f) (hev : Even f.natDegree) : GLCore.IsCyc (-B) (f.comp (-X)) := by
  have hmon := hB.monic
  have hdeg : (f.comp (-X)).natDegree = f.natDegree := by
    rw [natDegree_comp]; simp
  have hlc : (f.comp (-X)).leadingCoeff = 1 := by
    rw [leadingCoeff_comp (by simp)]
    simp [hmon.leadingCoeff, hev.neg_one_pow]
  have hgm : (f.comp (-X)).Monic := hlc
  have hav : ∀ p : K[X], aeval (-B) p = aeval B (p.comp (-X)) := by
    intro p; rw [aeval_comp]; simp
  have hm1 : minpoly K (-B) ∣ f.comp (-X) := by
    apply minpoly.dvd
    rw [hav, comp_assoc]; simpa using hB.aeval_eq_zero
  have hm2 : f.comp (-X) ∣ minpoly K (-B) := by
    have h0 : aeval B ((minpoly K (-B)).comp (-X)) = 0 := by
      rw [← hav]; exact minpoly.aeval K (-B)
    obtain ⟨c, hc⟩ := hB.dvd h0
    refine ⟨c.comp (-X), ?_⟩
    have := congrArg (fun q => q.comp (-X)) hc
    simpa [comp_assoc, mul_comp] using this
  have hmin : minpoly K (-B) = f.comp (-X) :=
    eq_of_monic_of_associated (minpoly.monic (Matrix.isIntegral _)) hgm (associated_of_dvd_dvd hm1 hm2)
  refine ⟨?_, hmin⟩
  refine eq_of_monic_of_dvd_of_natDegree_le hgm (Matrix.charpoly_monic (-B)) ?_ ?_
  · rw [← hmin]; exact Matrix.minpoly_dvd_charpoly (-B)
  · rw [Matrix.charpoly_natDegree_eq_dim, hdeg, hB.natDegree_eq]

theorem cycFact_neg_of_even {m : ℕ} {f : K[X]} {A : Matrix (Fin m) (Fin m) K}
    (hA : GLCore.CycFact f A) (hev : Even f.natDegree) : GLCore.CycFact (f.comp (-X)) A := by
  obtain ⟨B, E, hE, hAE, hB, hEi⟩ := hA
  have hdet : IsUnit (-E).det := by
    rw [Matrix.det_neg]; exact IsUnit.mul (IsUnit.pow _ isUnit_neg_one) hE
  have hinv : (-E)⁻¹ = -(E⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact Matrix.mul_nonsing_inv _ hE
  refine ⟨-B, -E, hdet, ?_, isCyc_neg_of_even hB hev, ?_⟩
  · rw [hAE]; simp
  · rw [hinv]; exact isCyc_neg_of_even hEi hev

/-- base case `X⁴ - X - 1` over `𝔽₃`: from `gow_three_four` by negating both factors. -/
theorem base_psim (hK : Nat.card K = 3) (S : Matrix (Fin 4) (Fin 4) K) (hS : S.det = 1)
    (hG : Good3 S) : CycFact (X ^ 4 - X - 1 : K[X]) S := by
  have h := cycFact_neg_of_even (gow_three_four hK S hS (good3_ne_neg hK hG) (Or.imp_right And.left hG))
    (f := (X ^ 4 + X - 1 : K[X])) (by rw [show (X ^ 4 + X - 1 : K[X]).natDegree = 4 by compute_degree!]; decide)
  have e : (X ^ 4 + X - 1 : K[X]).comp (-X) = X ^ 4 - X - 1 := by simp; ring
  rwa [e] at h

/-- base case `X⁴ + X³ - X + 1` over `𝔽₃` (roots of order 20; glcore-base worker). -/
theorem base_q4p (hK : Nat.card K = 3) (S : Matrix (Fin 4) (Fin 4) K) (hS : S.det = 1)
    (hG : Good3 S) : CycFact (X ^ 4 + X ^ 3 - X + 1 : K[X]) S :=
  gow_three_four_plus hK S hS (good3_ne_neg hK hG) (Or.imp_right And.left hG)

/-- base case `X³ - X + 1` over `𝔽₃` (roots of order 26; glcore-base worker). -/
theorem base_chim (hK : Nat.card K = 3) (S : Matrix (Fin 3) (Fin 3) K) (hS : S.det = 1)
    (hG : Good3 S) : CycFact (X ^ 3 - X + 1 : K[X]) S :=
  gow_three_three_minus hK S hS (Or.imp_right And.left hG)

end WF

theorem three_eq_zero_poly (hK : Nat.card K = 3) : (3 : K[X]) = 0 := by
  have := GLCore.polyC_three_zero (K := K) (GLCore.three_eq_zero_of_card_three hK)
  exact this

/-- non-square element of `𝔽₃`: `-1`. -/
theorem neg_one_not_isSquare_three (hK : Nat.card K = 3) : ¬ IsSquare (-1 : K) := by
  rintro ⟨y, hy⟩
  have h3 := GLCore.three_eq_zero_of_card_three hK
  have hp := GLCore.pow_natCard (K := K) y
  rw [hK] at hp
  have h2y : (2 : K) * y = 0 := by linear_combination (-1) * hp - y * hy
  have hy0 : y = 0 := by
    have : -y = 0 := by linear_combination h2y - y * h3
    exact neg_eq_zero.1 this
  rw [hy0] at hy
  have : (1 : K) = 0 := by linear_combination -hy
  exact one_ne_zero this

theorem sqdet_three (m b : ℕ) (r : K[X])
    (hn : ((-1 : K)) ^ m * ((-1) ^ b * r.eval 0) = 1) :
    IsSquare (((-1 : K)) ^ m * (((X ^ 2 + X - 1 : K[X]) ^ b * r).coeff 0)) := by
  rw [coeff_zero_eq_eval_zero]
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one]
  have : ((-1 : K)) ^ m * (((0 : K) ^ 2 + 0 - 1) ^ b * r.eval 0) = 1 := by
    simpa using hn
  rw [this]; exact ⟨1, by simp⟩

theorem adj_three (hK : Nat.card K = 3) (r : K[X]) (b : ℕ) (c : K)
    (h : ((X ^ 2 + X - 1 : K[X]).eval c) ^ b * r.eval c = -1) :
    ∃ c : K, ((X ^ 2 + X - 1 : K[X]) ^ b * r).eval c ≠ 0 ∧
      ¬ IsSquare (((X ^ 2 + X - 1 : K[X]) ^ b * r).eval c) := by
  refine ⟨c, ?_, ?_⟩ <;> rw [eval_mul, eval_pow, h]
  · exact neg_ne_zero.2 one_ne_zero
  · exact neg_one_not_isSquare_three hK

theorem weak_factor_three_good (hK : Nat.card K = 3) (hn : 3 ≤ n) (P : GL (Fin n) K)
    (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1) (hG : GLCore.Good3 (P : Matrix (Fin n) (Fin n) K)) :
    ∃ s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      P = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  have h3 := GLCore.three_eq_zero_of_card_three hK
  have h3' : (3 : K[X]) = 0 := three_eq_zero_poly hK
  have h2 : (2 : K) ≠ 0 := by
    intro h; apply one_ne_zero (α := K); linear_combination h3 - h
  have hphi1 : (X ^ 2 + X - 1 : K[X]).eval 1 = 1 := by simp
  have hphi0 : (X ^ 2 + X - 1 : K[X]).eval 0 = -1 := by simp
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b + 4 := ⟨(n - 4) / 2, by obtain ⟨k, hk⟩ := hev; omega⟩
    rcases Nat.even_or_odd b with hb | hb
    · -- n ≡ 0 mod 4 : tail X⁴ + X³ - X + 1
      have hf := WF.master_three_gen' hK (r := (X ^ 4 + X ^ 3 - X + 1 : K[X])) (by monicity!)
        (by rw [coeff_zero_eq_eval_zero]; simp) (WF.cop3_phi_q4p h3') (by compute_degree!)
        (by norm_num) (fun S h g => WF.base_q4p hK S h g) b P hdet hG
      refine weak_factor_of_cycfact_gen P _ hf ?_ ?_ (Or.inr ⟨h2, adj_three hK _ b 1 ?_⟩)
      · intro s hs
        replace hs := hs.1
        refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) ?_
        rw [hs]; exact WF.cop_rev_3_phi_q4p h3' b
      · apply sqdet_three
        have : ((-1 : K)) ^ (2 * b + 4) = 1 := Even.neg_one_pow ⟨b + 2, by ring⟩
        rw [this, hb.neg_one_pow]; simp
      · rw [hphi1, one_pow, one_mul]; simp; linear_combination h3
    · -- n ≡ 2 mod 4 : tail X⁴ - X - 1
      have hf := WF.master_three_gen' hK (r := (X ^ 4 - X - 1 : K[X])) (by monicity!)
        (by rw [coeff_zero_eq_eval_zero]; simp) (WF.cop3_phi_psim h3') (by compute_degree!)
        (by norm_num) (fun S h g => WF.base_psim hK S h g) b P hdet hG
      refine weak_factor_of_cycfact_gen P _ hf ?_ ?_ (Or.inr ⟨h2, adj_three hK _ b 1 ?_⟩)
      · intro s hs
        replace hs := hs.1
        refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) ?_
        rw [hs]; exact WF.cop_rev_3_phi_psim h3' b
      · apply sqdet_three
        have : ((-1 : K)) ^ (2 * b + 4) = 1 := Even.neg_one_pow ⟨b + 2, by ring⟩
        rw [this, hb.neg_one_pow]; simp
      · rw [hphi1, one_pow, one_mul]; simp
  · obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b + 3 := ⟨(n - 3) / 2, by obtain ⟨k, hk⟩ := hodd; omega⟩
    have hodd' : ((-1 : K)) ^ (2 * b + 3) = -1 := Odd.neg_one_pow ⟨b + 1, by ring⟩
    rcases Nat.even_or_odd b with hb | hb
    · -- n ≡ 3 mod 4 : tail X³ - X - 1
      have hf := GLCore.master_three_odd_cubic hK b P hdet hG
      refine weak_factor_of_cycfact_gen P _ hf ?_ ?_ (Or.inr ⟨h2, adj_three hK _ b 0 ?_⟩)
      · intro s hs
        replace hs := hs.1
        refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) ?_
        rw [hs]; exact WF.cop_rev_3_phi_chi h3' b
      · apply sqdet_three
        rw [hodd', hb.neg_one_pow]; simp
      · rw [hphi0, hb.neg_one_pow, one_mul]; simp
    · -- n ≡ 1 mod 4 : tail X³ - X + 1
      have hf := WF.master_three_gen' hK (r := (X ^ 3 - X + 1 : K[X])) (by monicity!)
        (by rw [coeff_zero_eq_eval_zero]; simp) (WF.cop3_phi_chim h3') (by compute_degree!)
        (le_refl 3) (fun S h g => WF.base_chim hK S h g) b P hdet hG
      refine weak_factor_of_cycfact_gen P _ hf ?_ ?_ (Or.inr ⟨h2, adj_three hK _ b 0 ?_⟩)
      · intro s hs
        replace hs := hs.1
        refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) ?_
        rw [hs]; exact WF.cop_rev_3_phi_chim h3' b
      · apply sqdet_three
        rw [hodd', hb.neg_one_pow]; simp
      · rw [hphi0, hb.neg_one_pow]; simp

end CFSG.LeanEval.Ore
