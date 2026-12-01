module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DegreeLTResidues
public import LeanEval.Chowla.ChowlaDraft.ShortCharacterSums

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Short divisors and residue balls

Bijection `shortDivisorResidueEquiv` between degree-bounded polynomials and the polynomials `s` of degree `< t` with `d ∣ a + s`, together with sum reindexings.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section
open Polynomial
open scoped BigOperators Classical
variable {F : Type*} [Field F]

/-- The canonical representative of the residue class `-a` gives an actual multiple after shifting. -/
theorem dvd_add_neg_mod (a d : F[X]) : d ∣ a + (-a) % d := by
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  exact ⟨-((-a)/d), by ring⟩

/-- Divisibility of an affine shift is exactly its remainder constraint. -/
theorem dvd_add_iff_mod_eq_neg_mod (a s d : F[X]) :
    d ∣ a+s ↔ s%d = (-a)%d := by
  constructor
  · intro h
    apply Polynomial.mod_eq_of_dvd_sub
    simpa only [sub_neg_eq_add, add_comm] using h
  · intro h
    have he := EuclideanDomain.mod_add_div s d
    rw [h] at he
    rw [← he, ← add_assoc]
    exact dvd_add (dvd_add_neg_mod a d) (dvd_mul_right d (s/d))

/-- The canonical residue, viewed inside the remainder degree space. -/
def negModResidue (a : F[X]) {d : F[X]} (hd : d.Monic) : degreeLT F d.natDegree :=
  ⟨(-a)%d, mem_degreeLT.mpr (by
    simpa only [degree_eq_natDegree hd.ne_zero] using degree_mod_lt (-a) hd.ne_zero)⟩

/-- The actual surviving residue ball when the divisor degree fits inside the interval. -/
def shortDivisorResidueEquiv (a : F[X]) {d : F[X]} (hd : d.Monic) {t : ℕ}
    (ht : d.natDegree ≤ t) :
    degreeLT F (t-d.natDegree) ≃ {s : degreeLT F t // d ∣ a+s.val} where
  toFun q :=
    ⟨(degreeLTResidueEquiv hd ht).symm (negModResidue a hd, q), by
      change d ∣ a + ((-a)%d + d*q.val)
      rw [← add_assoc]
      exact dvd_add (dvd_add_neg_mod a d) (dvd_mul_right d q.val)⟩
  invFun s := (degreeLTResidueEquiv hd ht s.val).2
  left_inv q := congrArg Prod.snd ((degreeLTResidueEquiv hd ht).apply_symm_apply _)
  right_inv s := by
    apply Subtype.ext
    have hr : (degreeLTResidueEquiv hd ht s.val).1 = negModResidue a hd := by
      apply Subtype.ext
      change s.val.val %ₘ d = (-a)%d
      rw [modByMonic_eq_mod _ hd]
      exact (dvd_add_iff_mod_eq_neg_mod a s.val.val d).mp s.prop
    change (degreeLTResidueEquiv hd ht).symm
      (negModResidue a hd, (degreeLTResidueEquiv hd ht s.val).2) = s.val
    rw [← hr]
    exact (degreeLTResidueEquiv hd ht).symm_apply_apply s.val

/-- Explicit form of `shortDivisorResidueEquiv`: `q ↦ (-a) % d + d * q`. -/
@[simp] theorem shortDivisorResidueEquiv_apply (a : F[X]) {d : F[X]} (hd : d.Monic)
    {t : ℕ} (ht : d.natDegree ≤ t) (q : degreeLT F (t-d.natDegree)) :
    ((shortDivisorResidueEquiv a hd ht q).val : F[X]) = (-a)%d+d*q.val := rfl

/-- Beyond the degree cutoff, at most the canonical residue can survive. -/
theorem shortDivisor_eq_canonical_of_degree_lt (a : F[X]) {d : F[X]} (hd : d.Monic)
    {t : ℕ} (ht : t < d.natDegree) (s : degreeLT F t) (hs : d ∣ a+s.val) :
    s.val = (-a)%d := by
  have hsdeg : s.val.degree < d.degree :=
    (mem_degreeLT.mp s.prop).trans (by rw [degree_eq_natDegree hd.ne_zero]; exact_mod_cast ht)
  have he := (dvd_add_iff_mod_eq_neg_mod a s.val d).mp hs
  rwa [(Polynomial.mod_eq_self_iff hd.ne_zero).mpr hsdeg] at he

/-- The long-divisor branch is nonempty exactly when its canonical residue fits. -/
theorem shortDivisor_nonempty_iff (a : F[X]) {d : F[X]} (hd : d.Monic)
    {t : ℕ} (ht : t < d.natDegree) :
    Nonempty {s : degreeLT F t // d ∣ a+s.val} ↔ ((-a)%d).degree < t := by
  constructor
  · rintro ⟨s⟩
    rw [← shortDivisor_eq_canonical_of_degree_lt a hd ht s.val s.prop]
    exact mem_degreeLT.mp s.val.prop
  · intro h
    exact ⟨⟨⟨(-a)%d, mem_degreeLT.mpr h⟩, dvd_add_neg_mod a d⟩⟩

/-- An exact empty/singleton formula for every weight on a long-divisor residue ball. -/
theorem tsum_shortDivisor_of_degree_lt {T : Type*} [AddCommMonoid T] [TopologicalSpace T]
    (a : F[X]) {d : F[X]} (hd : d.Monic) {t : ℕ} (ht : t < d.natDegree) (w : F[X] → T) :
    (∑' s : {s : degreeLT F t // d ∣ a+s.val}, w s.val.val) =
      if ((-a)%d).degree < t then w ((-a)%d) else 0 := by
  split_ifs with h
  · let r : {s : degreeLT F t // d ∣ a+s.val} :=
      ⟨⟨(-a)%d, mem_degreeLT.mpr h⟩, dvd_add_neg_mod a d⟩
    have hsingle : ∀ s : {s : degreeLT F t // d ∣ a+s.val}, s=r := by
      intro s
      apply Subtype.ext
      apply Subtype.ext
      exact shortDivisor_eq_canonical_of_degree_lt a hd ht s.val s.prop
    let : Unique {s : degreeLT F t // d ∣ a+s.val} := ⟨⟨r⟩, hsingle⟩
    let := Fintype.ofFinite {s : degreeLT F t // d ∣ a+s.val}
    rw [tsum_fintype, Fintype.sum_unique]
    rfl
  · have : IsEmpty {s : degreeLT F t // d ∣ a+s.val} :=
      not_nonempty_iff.mp (fun hn => h ((shortDivisor_nonempty_iff a hd ht).mp hn))
    exact tsum_empty

/-- The explicit quotient offset after removing the divisor. -/
def shortDivisorOffset (a d : F[X]) : F[X] := (a+(-a)%d)/d

/-- The affine polynomial itself factors, without any coprimality assumption. -/
theorem add_negMod_add_mul_eq (a : F[X]) {d : F[X]} (hd : d.Monic) (q : F[X]) :
    a + ((-a)%d+d*q) = d*(shortDivisorOffset a d+q) := by
  rw [mul_add, shortDivisorOffset, EuclideanDomain.mul_div_cancel' hd.ne_zero (dvd_add_neg_mod a d)]
  ring

variable [Finite F]

/-- The exact inner short sum at a small divisor becomes a shorter shifted character sum. -/
theorem tsum_shortDivisor_character_eq {C d : F[X]} (hd : d.Monic) (a : F[X])
    {t : ℕ} (ht : d.natDegree ≤ t) (χ : MulChar (F[X] ⧸ Ideal.span {C}) ℤ) :
    (∑' s : {s : degreeLT F t // d ∣ a+s.val},
      χ (Ideal.Quotient.mk (Ideal.span {C}) (a+s.val.val))) =
      χ (Ideal.Quotient.mk (Ideal.span {C}) d) *
        quadraticShortCharacterSum F C χ (shortDivisorOffset a d) (t-d.natDegree) := by
  let : Finite (degreeLT F (t-d.natDegree)) := Finite.of_equiv (Fin (t-d.natDegree) → F)
    (degreeLTEquiv F _).toEquiv.symm
  let := Fintype.ofFinite (degreeLT F (t-d.natDegree))
  rw [← (shortDivisorResidueEquiv a hd ht).tsum_eq
    (fun s => χ (Ideal.Quotient.mk (Ideal.span {C}) (a+s.val.val)))]
  simp only [shortDivisorResidueEquiv_apply, add_negMod_add_mul_eq a hd, map_mul,
    quadraticShortCharacterSum, tsum_fintype, Finset.mul_sum]
end
end ChowlaAndTwinPrimeOverFqT
