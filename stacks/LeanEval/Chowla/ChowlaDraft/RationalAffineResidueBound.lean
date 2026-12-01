import Mathlib
import LeanEval.Chowla.ChowlaDraft.AffineResidueRepair
import LeanEval.Chowla.ChowlaDraft.BadResidues
import LeanEval.Chowla.ChowlaDraft.MobiusBounds

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Residue bound for affine Möbius sums at a rational place

Parametrizes monic polynomials of degree `d` by residue modulo a monic `P` and a quotient, bounds the number of bad affine residues, and bounds Möbius sums over affine progressions by the good-residue count.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators

variable {F : Type*} [Field F]

/-- Monic polynomials split uniquely into a small remainder and a monic quotient. -/
noncomputable def monicDegreeResidueEquiv {P : F[X]} (hP : P.Monic) {d : ℕ}
    (hd : P.natDegree ≤ d) :
    {f : F[X] // f.Monic ∧ f.natDegree = d} ≃
      degreeLT F P.natDegree × {g : F[X] // g.Monic ∧ g.natDegree = d-P.natDegree} where
  toFun f :=
    (⟨f.val %ₘ P, mem_degreeLT.mpr (by
      simpa only [degree_eq_natDegree hP.ne_zero] using degree_modByMonic_lt f.val hP)⟩,
    ⟨f.val /ₘ P, monic_divByMonic_of_natDegree_le f.prop.1 hP (f.prop.2.symm ▸ hd),
      by rw [natDegree_divByMonic _ hP, f.prop.2]⟩)
  invFun rg := by
    have hr : rg.1.val.degree < P.degree := by
      simpa only [degree_eq_natDegree hP.ne_zero] using mem_degreeLT.mp rg.1.prop
    let f := (monicResidueEquiv hP hd rg.1.val hr).symm rg.2
    exact ⟨f.val, f.prop.1, f.prop.2.1⟩
  left_inv f := Subtype.ext (modByMonic_add_div f.val P)
  right_inv rg := by
    have hr : rg.1.val.degree < P.degree := by
      simpa only [degree_eq_natDegree hP.ne_zero] using mem_degreeLT.mp rg.1.prop
    have he := div_modByMonic_unique (f := rg.1.val + P * rg.2.val)
      rg.2.val rg.1.val hP ⟨rfl, hr⟩
    exact Prod.ext (Subtype.ext he.2) (Subtype.ext he.1)

/-- The inverse of `monicDegreeResidueEquiv` sends `(r, g)` to `r + P * g`. -/
@[simp]
theorem monicDegreeResidueEquiv_symm_apply {P : F[X]} (hP : P.Monic) {d : ℕ}
    (hd : P.natDegree ≤ d) (r : degreeLT F P.natDegree)
    (g : {g : F[X] // g.Monic ∧ g.natDegree = d-P.natDegree}) :
    ((monicDegreeResidueEquiv hP hd).symm (r, g) : F[X]) = r.val + P*g.val := rfl

/-- An affine congruence with invertible linear coefficient has at most one
representative of degree below the modulus. -/
theorem affine_bad_residue_unique {P a M : F[X]} (hP : P.Monic)
    (hM : IsCoprime P M) {z w : degreeLT F P.natDegree}
    (hz : P ∣ a + z.val*M) (hw : P ∣ a + w.val*M) : z = w := by
  have hmul : P ∣ (z.val-w.val)*M := by
    convert dvd_sub hz hw using 1
    ring
  have hd : P ∣ z.val-w.val := hM.dvd_of_dvd_mul_right hmul
  have he := (modByMonic_eq_zero_iff_dvd hP).mpr hd
  have hzdeg : z.val.degree < P.degree := by
    simpa only [degree_eq_natDegree hP.ne_zero] using mem_degreeLT.mp z.prop
  have hwdeg : w.val.degree < P.degree := by
    simpa only [degree_eq_natDegree hP.ne_zero] using mem_degreeLT.mp w.prop
  rw [sub_modByMonic, (modByMonic_eq_self_iff hP).mpr hzdeg,
    (modByMonic_eq_self_iff hP).mpr hwdeg] at he
  exact Subtype.ext (sub_eq_zero.mp he)

variable [Finite F]

/-- The space of polynomials of degree `< n` over a finite field is finite. -/
private theorem rationalResidue_finite (n : ℕ) : Finite (degreeLT F n) :=
  Finite.of_equiv (Fin n → F) (degreeLTEquiv F n).toEquiv.symm

/-- Exact residue decomposition for an arbitrary weight on a monic stratum. -/
theorem tsum_monic_eq_tsum_residue_quotient {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] {P : F[X]} (hP : P.Monic) {d : ℕ}
    (hd : P.natDegree ≤ d) (w : F[X] → E) :
    (∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d}, w f.val) =
      ∑' z : degreeLT F P.natDegree,
        ∑' g : {g : F[X] // g.Monic ∧ g.natDegree = d-P.natDegree}, w (z.val+P*g.val) := by
  let : Finite (degreeLT F P.natDegree) := rationalResidue_finite _
  let := Fintype.ofFinite (degreeLT F P.natDegree)
  let := Fintype.ofFinite {g : F[X] // g.Monic ∧ g.natDegree = d-P.natDegree}
  have h := (monicDegreeResidueEquiv hP hd).symm.tsum_eq
    (fun f : {f : F[X] // f.Monic ∧ f.natDegree = d} => w f.val)
  simpa only [monicDegreeResidueEquiv_symm_apply, tsum_fintype,
    Fintype.sum_prod_type] using h.symm

variable {ι : Type*} [Fintype ι]

/-- The union of the bad affine residues has cardinality at most the number of forms. -/
theorem ncard_affine_bad_residues_le {P : F[X]} (hP : P.Monic)
    (a M : ι → F[X]) (hM : ∀ i, IsCoprime P (M i)) :
    {z : degreeLT F P.natDegree | ∃ i, P ∣ a i+z.val*M i}.ncard ≤ Fintype.card ι := by
  let : Finite (degreeLT F P.natDegree) := rationalResidue_finite _
  have he : {z : degreeLT F P.natDegree | ∃ i, P ∣ a i+z.val*M i} =
      ⋃ i, {z : degreeLT F P.natDegree | P ∣ a i+z.val*M i} := by ext z; simp
  rw [he]
  calc
    _ ≤ ∑ i, {z : degreeLT F P.natDegree | P ∣ a i+z.val*M i}.ncard :=
      Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _i : ι, 1 := by
      apply Finset.sum_le_sum
      intro i hi
      apply (Set.ncard_le_one (Set.toFinite _)).mpr
      intro z hz w hw
      exact affine_bad_residue_unique hP (hM i) hz hw
    _ = Fintype.card ι := by simp

/-- Good residue bounds plus the elementary bad-residue count control the entire
correlation. No irreducibility hypothesis on the monic modulus is needed. -/
theorem norm_tsum_affine_moebius_le_good_residue_bound {P : F[X]} (hP : P.Monic)
    {d : ℕ} (hd : P.natDegree ≤ d) (a M : ι → F[X])
    (hM : ∀ i, IsCoprime P (M i)) {E : ℝ} (hE : 0 ≤ E)
    (hgood : ∀ z : degreeLT F P.natDegree, (∀ i, ¬P ∣ a i+z.val*M i) →
      ‖∑' g : {g : F[X] // g.Monic ∧ g.natDegree = d-P.natDegree},
        ∏ i, moebius (a i+(z.val+P*g.val)*M i)‖ ≤ E) :
    ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d},
      ∏ i, moebius (a i+f.val*M i)‖ ≤
        (Nat.card F : ℝ)^P.natDegree * E +
          (Fintype.card ι : ℝ)*(Nat.card F : ℝ)^(d-P.natDegree) := by
  classical
  let : Finite (degreeLT F P.natDegree) := rationalResidue_finite _
  let := Fintype.ofFinite (degreeLT F P.natDegree)
  let := Fintype.ofFinite {g : F[X] // g.Monic ∧ g.natDegree = d-P.natDegree}
  let bad : degreeLT F P.natDegree → Prop := fun z => ∃ i, P ∣ a i+z.val*M i
  have hbcard : (Finset.univ.filter bad).card ≤ Fintype.card ι := by
    have hs : (↑(Finset.univ.filter bad) : Set (degreeLT F P.natDegree)) =
        {z : degreeLT F P.natDegree | ∃ i, P ∣ a i+z.val*M i} := by
      ext z
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, bad]
    rw [← Set.ncard_coe_finset, hs]
    exact ncard_affine_bad_residues_le hP a M hM
  have htriv (z : degreeLT F P.natDegree) :
      ‖∑' g : {g : F[X] // g.Monic ∧ g.natDegree = d-P.natDegree},
        ∏ i, moebius (a i+(z.val+P*g.val)*M i)‖ ≤
      (Nat.card F : ℝ)^(d-P.natDegree) := by
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _g : {g : F[X] // g.Monic ∧ g.natDegree = d-P.natDegree}, (1 : ℝ) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro g hg
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          (fun _ _ => Submission.ChowlaAndTwinPrimeOverFqT.norm_moebius_le_one _)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [← Nat.card_eq_fintype_card, card_monic_natDegree, Nat.cast_pow]
  rw [tsum_monic_eq_tsum_residue_quotient hP hd (fun f => ∏ i, moebius (a i+f*M i)),
    tsum_fintype]
  calc
    _ ≤ ∑ z : degreeLT F P.natDegree,
        (E + if bad z then (Nat.card F : ℝ)^(d-P.natDegree) else 0) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro z hz
      by_cases hb : bad z
      · simpa only [hb, ite_true] using (htriv z).trans (le_add_of_nonneg_left hE)
      · have hg : ∀ i, ¬P ∣ a i+z.val*M i := not_exists.mp hb
        simpa only [hb, ite_false, add_zero] using hgood z hg
    _ = (Nat.card F : ℝ)^P.natDegree * E +
        ((Finset.univ.filter bad).card : ℝ)*(Nat.card F : ℝ)^(d-P.natDegree) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, Nat.card_congr (degreeLTEquiv F P.natDegree).toEquiv,
        Nat.card_fun, Nat.card_fin, Nat.cast_pow]
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hbcard
      · positivity

omit [Finite F] in
/-- Translating the monic quotient moves a common monomial into every numerator.
This is the exact transport needed by the monic repair of affine residue forms. -/
theorem tsum_affine_residue_eq_repaired (a M : ι → F[X]) (P z : F[X])
    {e n : ℕ} (he : e < n) :
    (∑' g : {g : F[X] // g.Monic ∧ g.natDegree = n},
      ∏ i, moebius (a i+(z+P*g.val)*M i)) =
    ∑' g : {g : F[X] // g.Monic ∧ g.natDegree = n},
      ∏ i, moebius ((a i+(z+P*X^e)*M i)+g.val*(M i*P)) := by
  calc
    _ = ∑' g : {g : F[X] // g.Monic ∧ g.natDegree = n},
        ∏ i, moebius ((a i+(z+P*X^e)*M i)+(g.val-X^e)*(M i*P)) := by
      apply tsum_congr
      intro g
      apply Finset.prod_congr rfl
      intro i hi
      congr 1
      ring
    _ = _ := by
      simpa only [monicDegreeSubXPowEquiv_apply] using
        (monicDegreeSubXPowEquiv (F := F) e n he).tsum_eq
          (fun g => ∏ i, moebius ((a i+(z+P*X^e)*M i)+g.val*(M i*P)))

end ChowlaAndTwinPrimeOverFqT
