
import Mathlib
import LeanEval.Chowla.ChowlaDraft.ShortInterval.ExtensionPointCounts
import LeanEval.Chowla.ChowlaDraft.ShortInterval.RootEvaluation
import LeanEval.Chowla.ChowlaDraft.EvenDirichletPolynomial
import LeanEval.Chowla.ChowlaDraft.Etale.PowerSumMultiset
import LeanEval.Chowla.ChowlaDraft.ShortInterval.JacobiHyperplane
import LeanEval.Chowla.ChowlaDraft.ShortInterval.VandermondeHyperplane

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Point count of the Vandermonde arrangement over finite extensions

For `d` distinct elements `α` of a finite field `F` of odd characteristic, `d` even, and
`E / F` a finite extension, the character sum
`∑_{x ∈ E^{s+1}} χ_E(∏_α ∑_j x_j α^j)` equals `(|E|-1) (-1)^s e_s(β^{[E:F]})`, where `β` is the
multiset of inverse roots of the `L`-function of `χ(· mod ∏ (X - α))` with the trivial zero `1`
removed (`exists_vandermondeSum_inverseRoots`).

The input `natDegree_polynomialDirichletPolynomial_prodXSubC`, that this `L`-polynomial has exact
degree `d - 1`, is proved via a Jacobi-type sum over a hyperplane (`JacobiHyperplane`,
`VandermondeHyperplane`).
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial

section Poly

variable {K : Type*} [Field K]

/-- The monic split polynomial `∏_{a ∈ αs} (X - a)`. -/
noncomputable def prodXSubC (αs : Multiset K) : K[X] := (αs.map fun a => X - C a).prod

/-- `prodXSubC αs` is monic. -/
theorem prodXSubC_monic (αs : Multiset K) : (prodXSubC αs).Monic :=
  monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

/-- The roots of `prodXSubC αs` are `αs`. -/
theorem prodXSubC_roots (αs : Multiset K) : (prodXSubC αs).roots = αs :=
  roots_multiset_prod_X_sub_C αs

/-- The degree of `prodXSubC αs` is the cardinality of `αs`. -/
theorem prodXSubC_natDegree (αs : Multiset K) : (prodXSubC αs).natDegree = Multiset.card αs :=
  natDegree_multiset_prod_X_sub_C_eq_card αs

/-- `prodXSubC αs` splits. -/
theorem prodXSubC_splits (αs : Multiset K) : (prodXSubC αs).Splits := by
  rw [splits_iff_card_roots, prodXSubC_roots, prodXSubC_natDegree]

/-- `prodXSubC αs` is squarefree when `αs` has no duplicates. -/
theorem prodXSubC_squarefree {αs : Multiset K} (hnd : αs.Nodup) : Squarefree (prodXSubC αs) :=
  ((nodup_roots_iff_of_splits (prodXSubC_monic αs).ne_zero (prodXSubC_splits αs)).1
    (by rw [prodXSubC_roots]; exact hnd)).squarefree

/-- `prodXSubC` commutes with base change along a ring homomorphism of fields. -/
theorem prodXSubC_map {L : Type*} [Field L] (f : K →+* L) (αs : Multiset K) :
    (prodXSubC αs).map f = prodXSubC (αs.map f) := by
  simp [prodXSubC, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def]

/-- The norm of `f` modulo `∏ (X - a)` is the product of the values of `f` at the `a`. -/
theorem norm_mk_prodXSubC {g : K[X]} {αs : Multiset K} (hg : g = prodXSubC αs) (hnd : αs.Nodup)
    (f : K[X]) :
    Algebra.norm K (AdjoinRoot.mk g f) = (αs.map fun a => f.eval a).prod := by
  classical
  subst hg
  have := norm_mk_eq_prod_eval_roots (prodXSubC_monic αs) (prodXSubC_squarefree hnd)
    (prodXSubC_splits αs) f
  change Algebra.norm K (AdjoinRoot.mk _ f) = _ at this
  rw [this, Finset.prod_eq_multiset_prod, prodXSubC_roots, Multiset.toFinset_val,
    Multiset.dedup_eq_self.2 hnd]

end Poly

section Esymm

/-- Recursion for elementary symmetric functions: `e_{n+1}(a ::ₘ s) = e_{n+1}(s) + a e_n(s)`. -/
theorem esymm_cons_succ {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (n : ℕ) :
    Multiset.esymm (a ::ₘ s) (n + 1) = Multiset.esymm s (n + 1) + a * Multiset.esymm s n := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons]
  rw [Multiset.sum_map_mul_left]

/-- Telescoping: `∑_{j ≤ s} (-1)^j e_j(1, β) = (-1)^s e_s(β)`. -/
theorem sum_esymm_cons_one {R : Type*} [CommRing R] (β : Multiset R) (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), (-1 : R) ^ j * Multiset.esymm ((1 : R) ::ₘ β) j =
      (-1) ^ s * Multiset.esymm β s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, esymm_cons_succ]
    ring

end Esymm

section LPoly

variable {F : Type*} [Field F] [Fintype F]

open scoped Classical in
/-- The `L`-polynomial of the quadratic character modulo
`∏ (X - α)` (`α` distinct, odd characteristic, `d` even) has exact degree `d - 1`: the character is
primitive, and the top coefficient is a nonzero Jacobi sum. -/
theorem natDegree_polynomialDirichletPolynomial_prodXSubC (hF : ringChar F ≠ 2)
    {αs : Multiset F} (hnd : αs.Nodup) (heven : Even (Multiset.card αs))
    (hpos : 0 < Multiset.card αs) :
    (polynomialDirichletPolynomial (prodXSubC αs)
      (normQuadraticChar F (prodXSubC_monic αs))).natDegree = Multiset.card αs - 1 := by
  classical
  set g := prodXSubC αs with hgdef
  have hg := prodXSubC_monic αs
  have hsq := prodXSubC_squarefree hnd
  have hd : 0 < g.natDegree := by rw [hgdef, prodXSubC_natDegree]; exact hpos
  set χ := normQuadraticChar F hg with hχdef
  have hχ : χ ≠ 1 := normQuadraticChar_ne_one hF hg hsq hd
  set s := αs.toFinset with hsdef
  have hcard : s.card = Multiset.card αs := Multiset.toFinset_card_of_nodup hnd
  have hs : 0 < s.card := by rw [hcard]; exact hpos
  have hup := natDegree_polynomialDirichletPolynomial_lt hg hχ
  have hnat : g.natDegree = Multiset.card αs := prodXSubC_natDegree αs
  have hup : (polynomialDirichletPolynomial g χ).natDegree < g.natDegree := hup
  have hlow : Multiset.card αs - 1 ≤
      (polynomialDirichletPolynomial g χ).natDegree := by
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_polynomialDirichletPolynomial_of_nonprincipal hg hχ]
    have hterm : ∀ f : MonicDegree F (Multiset.card αs - 1), χ (AdjoinRoot.mk g f.val) =
        ∏ a : s, quadCharC F (f.val.eval (a : F)) := by
      intro f
      rw [hχdef, normQuadraticChar_apply, norm_mk_prodXSubC hgdef.symm hnd, Finset.prod_coe_sort s
        (fun a => quadCharC F (f.val.eval a)), ← map_prod, quadCharC_apply]
      congr 3
      rw [hsdef, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
    rw [tsum_congr hterm]
    have := tsum_monicDegree_eq_sum_hyperplane s hs (fun y => ∏ a : s, quadCharC F (y a))
    rw [hcard] at this
    rw [this]
    haveI : Nonempty s := ⟨⟨_, Multiset.mem_toFinset.2 (Multiset.card_pos_iff_exists_mem.1 hpos).choose_spec⟩⟩
    refine jacobiHyperplaneSum_ne_zero hF ?_ (fun a : s => lagrangeTopCoeff s a)
      (fun a => lagrangeTopCoeff_ne_zero s a.2)
    rw [Fintype.card_coe, hcard]; exact heven
  have h3 : (polynomialDirichletPolynomial g χ).natDegree < Multiset.card αs := hnat ▸ hup
  exact le_antisymm (Nat.le_pred_of_lt h3) hlow

open scoped Classical in
theorem exists_inverseRoots_prodXSubC (hF : ringChar F ≠ 2) {αs : Multiset F} (hnd : αs.Nodup)
    (heven : Even (Multiset.card αs)) (hpos : 0 < Multiset.card αs) :
    ∃ (r : ℕ) (γ : Fin r → ℂ) (β : Multiset ℂ),
      polynomialDirichletPolynomial (prodXSubC αs) (normQuadraticChar F (prodXSubC_monic αs)) =
        ∏ i, (1 - Polynomial.C (γ i) * X) ∧
      Finset.univ.val.map γ = (1 : ℂ) ::ₘ β ∧ (0 : ℂ) ∉ β ∧
      Multiset.card β = Multiset.card αs - 2 := by
  set g := prodXSubC αs with hgdef
  have hg := prodXSubC_monic αs
  have hsq := prodXSubC_squarefree hnd
  have hd : 0 < g.natDegree := by rw [hgdef, prodXSubC_natDegree]; exact hpos
  set χ := normQuadraticChar F hg with hχdef
  have hχ : χ ≠ 1 := normQuadraticChar_ne_one hF hg hsq hd
  have hev : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk g (Polynomial.C a)) = 1 := by
    intro a ha
    rw [hχdef, normQuadraticChar_mk_C]
    obtain ⟨m, hm⟩ := (prodXSubC_natDegree αs ▸ heven : Even g.natDegree)
    have h2 : (quadraticChar F a : ℂ) ^ 2 = 1 := by exact_mod_cast quadraticChar_sq_one ha
    rw [hm, ← two_mul, pow_mul, h2, one_pow]
  obtain ⟨r, -, γ, hprod, hroots⟩ := polynomialDirichletPolynomial_factorization hg hχ
  have hdeg := natDegree_polynomialDirichletPolynomial_prodXSubC hF hnd heven hpos
  have hγ0 : ∀ i, γ i ≠ 0 := by
    intro i h0
    obtain ⟨z, hz, hzi⟩ := hroots i
    have hz0 : z ≠ 0 := by
      rintro rfl
      have h1 := coeff_zero_polynomialDirichletPolynomial hg hχ
      have h2 := (mem_roots'.1 hz).2
      rw [IsRoot, ← coeff_zero_eq_eval_zero, h1] at h2
      exact one_ne_zero h2
    exact hz0 (by simpa [hzi] using h0)
  have hr : r = Multiset.card αs - 1 := by
    rw [← hdeg, hprod, natDegree_prod]
    · rw [Finset.sum_congr rfl (g := fun _ => 1)]
      · simp
      intro i _
      have : (1 - Polynomial.C (γ i) * X : ℂ[X]) = Polynomial.C (-γ i) * X + Polynomial.C 1 := by
        simp; ring
      rw [this, natDegree_linear (neg_ne_zero.2 (hγ0 i))]
    · intro i _
      intro h
      have := congrArg (fun p : ℂ[X] => p.coeff 0) h
      simp at this
  have h1 : (polynomialDirichletPolynomial g χ).eval 1 = 0 :=
    even_polynomialDirichletPolynomial_eval_one hg hχ hev
  rw [hprod, eval_prod] at h1
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_one] at h1
  obtain ⟨i0, -, hi0⟩ := Finset.prod_eq_zero_iff.1 h1
  have hi0' : γ i0 = 1 := (sub_eq_zero.1 hi0).symm
  have hmem : (1 : ℂ) ∈ Finset.univ.val.map γ := Multiset.mem_map.2 ⟨i0, Finset.mem_univ_val _, hi0'⟩
  refine ⟨r, γ, (Finset.univ.val.map γ).erase 1, hprod, (Multiset.cons_erase hmem).symm, ?_, ?_⟩
  · intro h0
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_erase h0)
    exact hγ0 i hi
  · rw [Multiset.card_erase_of_mem hmem]
    simp [hr]
    omega

end LPoly

section Sum

variable {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E] [Fintype E] [Algebra F E]

open scoped Classical in
theorem tsum_normQuadraticChar_prodXSubC {αs : Multiset F} (hnd : αs.Nodup) (t : ℕ) :
    ∑' h : degreeLT E t,
      normQuadraticChar E ((prodXSubC_monic αs).map (algebraMap F E))
        (AdjoinRoot.mk ((prodXSubC αs).map (algebraMap F E)) h.val) =
    ∑ x : Fin t → E, ((quadraticChar E
      ((αs.map fun a => ∑ j : Fin t, algebraMap F E a ^ (j : ℕ) * x j).prod) : ℤ) : ℂ) := by
  haveI : Finite (degreeLT E t) := Finite.of_equiv (Fin t → E) (degreeLTEquiv E t).toEquiv.symm
  set e := (degreeLTEquiv E t).toEquiv with he
  rw [← e.symm.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [normQuadraticChar_apply, norm_mk_prodXSubC (prodXSubC_map _ αs)
    (hnd.map (algebraMap F E).injective)]
  have hx : degreeLTEquiv E t (e.symm x) = x := e.apply_symm_apply x
  rw [Multiset.map_map]
  congr 3
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [Function.comp_apply, eval_eq_sum_degreeLTEquiv (e.symm x).2]
  simp only [hx]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Sum

variable {F : Type*} [Field F] [Fintype F] in
/-- **Point count of the Vandermonde arrangement over all finite extensions.**  For `d` distinct
elements `αs` of a finite field `F` of odd characteristic, `d` even, and `s + 1 ≤ d`, there is a
multiset `β` of `d - 2` nonzero complex numbers such that for every finite extension `E / F`,
`∑_{x ∈ E^{s+1}} χ_E(∏_α ∑_j x_j α^j) = (|E| - 1) (-1)^s e_s(β^{[E:F]})`. -/
theorem exists_vandermondeSum_inverseRoots (hF : ringChar F ≠ 2) {αs : Multiset F}
    (hnd : αs.Nodup) {s : ℕ} (hs : s + 1 ≤ Multiset.card αs)
    (heven : Even (Multiset.card αs)) :
    ∃ β : Multiset ℂ, (0 : ℂ) ∉ β ∧ Multiset.card β = Multiset.card αs - 2 ∧
      ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra F E],
        (∑ x : Fin (s + 1) → E, ((quadraticChar E
          ((αs.map fun a => ∑ j : Fin (s + 1), algebraMap F E a ^ (j : ℕ) * x j).prod) : ℤ) : ℂ)) =
        ((Fintype.card E : ℂ) - 1) *
          ((-1) ^ s * ((ChowlaDraft.esymmMultiset β s).map
            (· ^ Module.finrank F E)).sum) := by
  classical
  have hpos : 0 < Multiset.card αs := by omega
  obtain ⟨r, γ, β, hfac, hM, h0, hcard⟩ := exists_inverseRoots_prodXSubC hF hnd heven hpos
  refine ⟨β, h0, hcard, fun E _ _ _ _ => ?_⟩
  have hg := prodXSubC_monic αs
  have key := centralIntervalSum_extension (K := E) hF hg (prodXSubC_squarefree hnd)
    (by rw [prodXSubC_natDegree]; exact hpos) γ hfac (s + 1)
  have hev : Even (prodXSubC αs).natDegree := by rwa [prodXSubC_natDegree]
  rw [if_pos hev] at key
  have e1 : ∀ n : ℕ, (Finset.univ.val.map fun i => γ i ^ n) = (1 : ℂ) ::ₘ β.map (· ^ n) := by
    intro n
    have : (Finset.univ.val.map fun i => γ i ^ n) = (Finset.univ.val.map γ).map (· ^ n) := by
      rw [Multiset.map_map]; rfl
    rw [this, hM, Multiset.map_cons, one_pow]
  simp only [e1, sum_esymm_cons_one, ← ChowlaDraft.esymmMultiset_powerSum] at key
  have h := (tsum_normQuadraticChar_prodXSubC (E := E) hnd (s + 1)).symm.trans key
  convert h using 1
  congr 1
  ext x
  congr!
