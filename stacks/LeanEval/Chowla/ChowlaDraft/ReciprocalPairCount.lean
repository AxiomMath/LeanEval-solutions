module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DivisorBound
public import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletApproximation
public import LeanEval.Chowla.ChowlaDraft.SquareRootClasses

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Reciprocal pair counts over squarefree polynomial residue rings. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT

noncomputable section
variable {F : Type*} [Field F]

/-- Cancellation by the gcd gives the exact remaining modulus degree. -/
theorem reciprocal_gcd_complement_natDegree {M : F[X]} (hM : M ≠ 0) (a : F[X]) :
    (M / gcd M a).natDegree = M.natDegree - (gcd M a).natDegree := by
  have h : (gcd M a).natDegree + (M / gcd M a).natDegree = M.natDegree := by
    rw [← natDegree_mul (gcd_ne_zero_of_left hM) (left_div_gcd_ne_zero hM),
      EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hM) (gcd_dvd_left M a)]
  omega

/-- The approximation numerator is nonzero below the gcd-complement degree. -/
theorem reciprocal_numerator_ne_zero {M a u v : F[X]} (hM : M ≠ 0)
    (hv : v ≠ 0) (hdeg : v.natDegree < M.natDegree-(gcd M a).natDegree)
    (hav : M ∣ a*v-u) : u ≠ 0 := by
  intro hu
  rw [hu, sub_zero] at hav
  have hd := natDegree_le_of_dvd (div_gcd_dvd_of_dvd_mul hM hav) hv
  rw [reciprocal_gcd_complement_natDegree hM a] at hd
  omega

/-- A proper gcd has strictly smaller degree than a nonzero monic modulus. -/
theorem reciprocal_gcd_degree_lt {M : F[X]} (hM : M.Monic) {a : F[X]}
    (ha : ¬ M ∣ a) : (gcd M a).natDegree < M.natDegree := by
  have hle := natDegree_le_of_dvd (gcd_dvd_left M a) hM.ne_zero
  apply lt_of_le_of_ne hle
  intro he
  have heq : gcd M a = M :=
    (eq_of_monic_of_dvd_of_natDegree_le (monic_gcd_of_left_ne_zero hM.ne_zero) hM
      (gcd_dvd_left M a) (by omega)).symm
  exact ha (heq ▸ gcd_dvd_right M a)

/-- The bounded reciprocal-pair carrier retains both unit conditions. -/
def reciprocalPairSolutions (M a : F[X]) (m : ℕ) :=
  {xy : degreeLT F m × degreeLT F m //
    IsCoprime xy.1.val M ∧ IsCoprime xy.2.val M ∧
      M ∣ a*xy.1.val*xy.2.val-xy.1.val-xy.2.val}

/-- Leading coefficient and normalized polynomial recover every nonzero polynomial. -/
theorem reciprocal_leadingCoeff_mul_normalize {f : F[X]} (hf : f ≠ 0) :
    C f.leadingCoeff * normalize f = f := by
  rw [← prod_normalizedFactors_eq hf]
  exact leadingCoeff_mul_prod_normalizedFactors f

/-- An arbitrary polynomial divisor is encoded by one field unit and a monic divisor. -/
def reciprocalDivisorCode {N f : F[X]} (hN : N ≠ 0) (hf : f ∣ N) :
    Fˣ × monicDivisors N :=
  (Units.mk0 f.leadingCoeff (leadingCoeff_ne_zero.mpr (ne_zero_of_dvd_ne_zero hN hf)),
    ⟨normalize f, monic_normalize (ne_zero_of_dvd_ne_zero hN hf), normalize_dvd_iff.mpr hf⟩)

/-- The divisor encoding is injective. -/
theorem reciprocalDivisorCode_injective {N f g : F[X]} (hN : N ≠ 0)
    (hf : f ∣ N) (hg : g ∣ N) (h : reciprocalDivisorCode hN hf = reciprocalDivisorCode hN hg) :
    f = g := by
  have hc : f.leadingCoeff = g.leadingCoeff := congrArg (fun z => (z.1 : F)) h
  have hn : normalize f = normalize g := congrArg (fun z => z.2.val) h
  rw [← reciprocal_leadingCoeff_mul_normalize (ne_zero_of_dvd_ne_zero hN hf),
    ← reciprocal_leadingCoeff_mul_normalize (ne_zero_of_dvd_ne_zero hN hg), hc, hn]

/-- One factor determines a reciprocal factorization pair when the numerator is nonzero. -/
theorem reciprocal_factor_pair_injective {u v N x y x' y' : F[X]} (hu : u ≠ 0)
    (hN : N ≠ 0) (hxy : (u*x-v)*(u*y-v) = N) (hxy' : (u*x'-v)*(u*y'-v) = N)
    (hx : u*x-v = u*x'-v) : x = x' ∧ y = y' := by
  have hfirst : u*x-v ≠ 0 := by
    intro h
    apply hN
    rw [← hxy, h, zero_mul]
  have hx' : x = x' := mul_left_cancel₀ hu (sub_left_injective hx)
  subst x'
  have hy : u*y-v = u*y'-v := mul_left_cancel₀ hfirst (hxy.trans hxy'.symm)
  exact ⟨rfl, mul_left_cancel₀ hu (sub_left_injective hy)⟩

variable [Finite F]

/-- Each nonzero factorization fiber has at most q-1 times its monic divisor count. -/
theorem card_reciprocal_factor_pairs_le {S : Type*} (x y : S → F[X])
    (hinj : Function.Injective (fun s => (x s, y s))) {u v N : F[X]}
    (hu : u ≠ 0) (hN : N ≠ 0) (hxy : ∀ s, (u*x s-v)*(u*y s-v) = N) :
    Nat.card S ≤ (Nat.card F-1) * Nat.card (monicDivisors N) := by
  let := (finite_monicDivisors hN).fintype
  let code (s : S) : Fˣ × monicDivisors N :=
    reciprocalDivisorCode hN ⟨u*y s-v, (hxy s).symm⟩
  have hi : Function.Injective code := by
    intro s t h
    have he := reciprocalDivisorCode_injective hN
      (show u*x s-v ∣ N from ⟨u*y s-v, (hxy s).symm⟩)
      (show u*x t-v ∣ N from ⟨u*y t-v, (hxy t).symm⟩) h
    have hp := reciprocal_factor_pair_injective hu hN (hxy s) (hxy t) he
    exact hinj (Prod.ext hp.1 hp.2)
  simpa only [Nat.card_prod, Nat.card_units] using Nat.card_le_card_of_injective code hi

/-- The space of polynomials of degree `< m` over a finite field is finite. -/
private theorem reciprocal_degreeLT_finite (m : ℕ) : Finite (degreeLT F m) :=
  Finite.of_equiv (Fin m → F) (degreeLTEquiv F m).toEquiv.symm

/-- Uniform fiber bounds sum over a bounded polynomial witness space. -/
theorem card_reciprocal_pairs_le_witness_bound {S : Type*} [Finite S]
    (x y : S → F[X]) (hinj : Function.Injective (fun s => (x s, y s)))
    {u v M : F[X]} (hu : u ≠ 0) (hsM : Squarefree M) (hv : ¬ M ∣ v)
    {W : ℕ} (z : S → degreeLT F (W+1))
    (hz : ∀ s, (u*x s-v)*(u*y s-v) = v^2+u*(z s).val*M)
    {B : ℝ} (hB : ∀ w : degreeLT F (W+1),
      (Nat.card (monicDivisors (v^2+u*w.val*M)) : ℝ) ≤ B) :
    (Nat.card S : ℝ) ≤ (Nat.card F : ℝ)^(W+1) * ((Nat.card F-1 : ℕ) : ℝ) * B := by
  let : Finite (degreeLT F (W+1)) := reciprocal_degreeLT_finite _
  let := Fintype.ofFinite (degreeLT F (W+1))
  have hb (w : degreeLT F (W+1)) :
      (Nat.card {s : S // z s = w} : ℝ) ≤ ((Nat.card F-1 : ℕ) : ℝ) * B := by
    have h := card_reciprocal_factor_pairs_le
      (fun s : {s : S // z s = w} => x s.val)
      (fun s : {s : S // z s = w} => y s.val)
      (fun s t h => Subtype.ext (hinj h)) hu
      (reciprocal_factor_rhs_ne_zero hsM hv (u := u) (z := w.val))
      (fun s => by simpa only [s.property] using hz s.val)
    have h' : (Nat.card {s : S // z s = w} : ℝ) ≤
        ((Nat.card F-1 : ℕ) : ℝ) * Nat.card (monicDivisors (v^2+u*w.val*M)) := by
      exact_mod_cast h
    exact h'.trans (mul_le_mul_of_nonneg_left (hB w) (Nat.cast_nonneg _))
  calc
    (Nat.card S : ℝ) = ∑ w : degreeLT F (W+1), (Nat.card {s : S // z s = w} : ℝ) := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv z), Nat.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _w : degreeLT F (W+1), ((Nat.card F-1 : ℕ) : ℝ)*B :=
      Finset.sum_le_sum (fun w _ => hb w)
    _ = (Nat.card F : ℝ)^(W+1) * ((Nat.card F-1 : ℕ) : ℝ) * B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        Nat.card_congr (degreeLTEquiv F (W+1)).toEquiv, Nat.card_fun, Nat.card_fin,
        Nat.cast_pow, mul_assoc]

/-- The integer cutoff from polynomial Dirichlet approximation. -/
def reciprocalPairCutoff (r d m : ℕ) : ℕ := min (r-d-1) ((r+m+1)/2)

/-- A convenient safe bound for the factorization witness degree. -/
def reciprocalPairWitnessDegree (r L m : ℕ) : ℕ := max (2*m-L) (L+m-r)

/-- The cutoff is below the gcd-complement degree. -/
theorem reciprocalPairCutoff_lt {r d : ℕ} (hd : d < r) (m : ℕ) :
    reciprocalPairCutoff r d m < r-d := by
  unfold reciprocalPairCutoff
  omega

/-- The previous exact degree budget implies the convenient witness cutoff. -/
theorem reciprocalPairWitnessDegree_bound {r L m : ℕ} (hL : L < r) (hm : 1 ≤ m) :
    max (r-L-1+2*(m-1)) (L+(m-1))-r ≤ reciprocalPairWitnessDegree r L m := by
  unfold reciprocalPairWitnessDegree
  omega

/-- Both witness degree and numerator degree remain O(r). -/
theorem reciprocalPairWitnessDegree_le {r L m : ℕ} (hL : L ≤ r) (hm : m ≤ r) :
    reciprocalPairWitnessDegree r L m ≤ 2*r := by
  unfold reciprocalPairWitnessDegree
  omega

/-- The three ranges of the witness-space exponent, with integer rounding retained. -/
theorem reciprocalPairWitnessDegree_three_ranges {r d m : ℕ} (hd : d < r) :
    let W := reciprocalPairWitnessDegree r (reciprocalPairCutoff r d m) m
    W+1 ≤ 2 ∨ 2*(W+1)+r ≤ 3*m+4 ∨ W+1+r ≤ 2*m+d+2 := by
  dsimp [reciprocalPairWitnessDegree, reciprocalPairCutoff]
  omega

/-- Witness-space cardinality is bounded by the three desired real powers. -/
theorem reciprocalPairWitness_pow_le {q : ℝ} (hq : 1 ≤ q) {r d m : ℕ}
    (hd : d < r) :
    q^(reciprocalPairWitnessDegree r (reciprocalPairCutoff r d m) m+1) ≤
      q^2 * (1 + q^((3*(m : ℝ)-r)/2) + q^(2*(m : ℝ)+d-r)) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let W := reciprocalPairWitnessDegree r (reciprocalPairCutoff r d m) m
  have ha0 := Real.rpow_nonneg hq0.le ((3*(m : ℝ)-r)/2)
  have hb0 := Real.rpow_nonneg hq0.le (2*(m : ℝ)+d-r)
  have hsumA : q^((3*(m : ℝ)-r)/2) ≤
      1 + q^((3*(m : ℝ)-r)/2) + q^(2*(m : ℝ)+d-r) := by linarith
  have hsumB : q^(2*(m : ℝ)+d-r) ≤
      1 + q^((3*(m : ℝ)-r)/2) + q^(2*(m : ℝ)+d-r) := by linarith
  rcases reciprocalPairWitnessDegree_three_ranges (m := m) hd with h | h | h
  · exact (pow_le_pow_right₀ hq h).trans (le_mul_of_one_le_right (by positivity)
      (by linarith))
  · have he : (W+1 : ℝ) ≤ 2+(3*(m : ℝ)-r)/2 := by
      have h' : 2*((W+1 : ℕ) : ℝ)+(r : ℝ) ≤ 3*(m : ℝ)+4 := by exact_mod_cast h
      push_cast at h'
      linarith
    calc
      _ = q^((W+1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ q^(2+(3*(m : ℝ)-r)/2) := Real.rpow_le_rpow_of_exponent_le hq (by simpa using he)
      _ = q^2*q^((3*(m : ℝ)-r)/2) := by rw [Real.rpow_add hq0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumA (by positivity)
  · have he : (W+1 : ℝ) ≤ 2+(2*(m : ℝ)+d-r) := by
      have h' : ((W+1 : ℕ) : ℝ)+(r : ℝ) ≤ 2*(m : ℝ)+d+2 := by exact_mod_cast h
      push_cast at h'
      linarith
    calc
      _ = q^((W+1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ q^(2+(2*(m : ℝ)+d-r)) := Real.rpow_le_rpow_of_exponent_le hq (by simpa using he)
      _ = q^2*q^(2*(m : ℝ)+d-r) := by rw [Real.rpow_add hq0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumB (by positivity)

omit [Finite F] in
/-- In the zero-residue branch, a bounded reciprocal pair has y=-x exactly. -/
theorem reciprocal_pair_eq_neg_of_modulus_dvd {M a : F[X]} (hM : M.Monic)
    (ha : M ∣ a) {m : ℕ} (hm : m ≤ M.natDegree) (s : reciprocalPairSolutions M a m) :
    s.val.2.val = -s.val.1.val := by
  have hd : M ∣ s.val.1.val+s.val.2.val := by
    have h := dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha s.val.1.val) s.val.2.val)
      s.property.2.2
    convert h using 1; ring
  have hdeg : (s.val.1.val+s.val.2.val).degree < M.degree := by
    rw [degree_eq_natDegree hM.ne_zero]
    exact (degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨
      (mem_degreeLT.mp s.val.1.property).trans_le (by exact_mod_cast hm),
      (mem_degreeLT.mp s.val.2.property).trans_le (by exact_mod_cast hm)⟩)
  exact eq_neg_of_add_eq_zero_right (eq_zero_of_dvd_of_degree_lt hd hdeg)

/-- The zero-residue branch has at most q^m pairs. -/
theorem card_reciprocal_pairs_of_modulus_dvd {M a : F[X]} (hM : M.Monic)
    (ha : M ∣ a) {m : ℕ} (hm : m ≤ M.natDegree) :
    Nat.card (reciprocalPairSolutions M a m) ≤ Nat.card F ^ m := by
  let : Finite (degreeLT F m) := reciprocal_degreeLT_finite m
  have hi : Function.Injective (fun s : reciprocalPairSolutions M a m => s.val.1) := by
    intro s t h
    apply Subtype.ext
    apply Prod.ext h
    apply Subtype.ext
    rw [reciprocal_pair_eq_neg_of_modulus_dvd hM ha hm s,
      reciprocal_pair_eq_neg_of_modulus_dvd hM ha hm t]
    exact congrArg Neg.neg (congrArg Subtype.val h)
  have h := Nat.card_le_card_of_injective _ hi
  simpa only [Nat.card_congr (degreeLTEquiv F m).toEquiv, Nat.card_fun, Nat.card_fin] using h

/-- Uniform subexponential divisor bounds apply to all bounded witness polynomials. -/
theorem reciprocal_rhs_divisor_bound (η : ℝ) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M u v z : F[X]),
      v^2+u*z*M ≠ 0 → u.natDegree ≤ M.natDegree → v.natDegree ≤ M.natDegree →
      z.natDegree ≤ 2*M.natDegree →
      (Nat.card (monicDivisors (v^2+u*z*M)) : ℝ) ≤
        D * (Nat.card F : ℝ)^(η*(M.natDegree : ℝ)) := by
  obtain ⟨D,hD,hb⟩ := card_monicDivisors_le_const_rpow (F := F) (η/4) (by positivity)
  refine ⟨D,hD,fun M u v z hn hu hv hz => ?_⟩
  have hd : (v^2+u*z*M).natDegree ≤ 4*M.natDegree := by
    apply (reciprocal_factor_rhs_natDegree_le M u v z).trans
    omega
  have hd' : ((v^2+u*z*M).natDegree : ℝ) ≤ 4*(M.natDegree : ℝ) := by exact_mod_cast hd
  have hq : (1 : ℝ) ≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  exact (hb _ hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq (by nlinarith)) hD.le)

/-- Positive-residue pair bound from one uniform divisor estimate. -/
theorem card_reciprocal_pairs_nonzero_bound {η D : ℝ} (hD : 0 < D)
    (hdiv : ∀ (M u v z : F[X]),
      v^2+u*z*M ≠ 0 → u.natDegree ≤ M.natDegree → v.natDegree ≤ M.natDegree →
      z.natDegree ≤ 2*M.natDegree →
      (Nat.card (monicDivisors (v^2+u*z*M)) : ℝ) ≤
        D * (Nat.card F : ℝ)^(η*(M.natDegree : ℝ)))
    {M a : F[X]} (hM : M.Monic) (hsM : Squarefree M) (ha : ¬ M ∣ a)
    {m : ℕ} (hm : 1 ≤ m) (hmr : m ≤ M.natDegree) :
    (Nat.card (reciprocalPairSolutions M a m) : ℝ) ≤
      ((Nat.card F : ℝ)^2 * ((Nat.card F-1 : ℕ) : ℝ) * D) *
      (Nat.card F : ℝ)^(η*(M.natDegree : ℝ)) *
      (1 + (Nat.card F : ℝ)^((3*(m : ℝ)-M.natDegree)/2) +
        (Nat.card F : ℝ)^(2*(m : ℝ)+(gcd M a).natDegree-M.natDegree)) := by
  let L := reciprocalPairCutoff M.natDegree (gcd M a).natDegree m
  let W := reciprocalPairWitnessDegree M.natDegree L m
  have hd := reciprocal_gcd_degree_lt hM ha
  have hL : L < M.natDegree-(gcd M a).natDegree := reciprocalPairCutoff_lt hd m
  have hLr : L < M.natDegree := hL.trans_le (Nat.sub_le _ _)
  obtain ⟨u,v,hv,hvL,_,huL,hav,hMv,_⟩ :=
    exists_polynomial_dirichlet_approximation_strict hM a hLr
  have hu : u ≠ 0 := reciprocal_numerator_ne_zero hM.ne_zero hv (hvL.trans_lt hL) hav
  have hud : u.natDegree ≤ M.natDegree := by
    have h := (natDegree_lt_iff_degree_lt hu).mpr huL
    omega
  have hWd : W ≤ 2*M.natDegree := reciprocalPairWitnessDegree_le hLr.le hmr
  let : Finite (degreeLT F m) := reciprocal_degreeLT_finite m
  let : Finite (reciprocalPairSolutions M a m) := inferInstanceAs
    (Finite {xy : degreeLT F m × degreeLT F m //
      IsCoprime xy.1.val M ∧ IsCoprime xy.2.val M ∧ M ∣ a*xy.1.val*xy.2.val-xy.1.val-xy.2.val})
  have hex (s : reciprocalPairSolutions M a m) :
      ∃ z : degreeLT F (W+1),
        (u*s.val.1.val-v)*(u*s.val.2.val-v) = v^2+u*z.val*M := by
    obtain ⟨z,hz,hfac⟩ := reciprocal_congruence_factorization s.property.2.2 hav
    have hbound := (reciprocal_approximation_degree_budget hM.ne_zero hz huL hvL
      (mem_degreeLT.mp s.val.1.property) (mem_degreeLT.mp s.val.2.property)).1
    have hzW : z.natDegree ≤ W := hbound.trans (reciprocalPairWitnessDegree_bound hLr hm)
    refine ⟨⟨z, mem_degreeLT.mpr ?_⟩,hfac⟩
    by_cases hz0 : z = 0
    · simp [hz0]
    · exact (natDegree_lt_iff_degree_lt hz0).mp (Nat.lt_succ_of_le hzW)
  choose z hz using hex
  have hB (w : degreeLT F (W+1)) :
      (Nat.card (monicDivisors (v^2+u*w.val*M)) : ℝ) ≤
        D*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ)) := by
    apply hdiv M u v w.val (reciprocal_factor_rhs_ne_zero hsM hMv) hud (hvL.trans hLr.le)
    by_cases hw : w.val = 0
    · simp [hw]
    · have h := (natDegree_lt_iff_degree_lt hw).mpr (mem_degreeLT.mp w.property)
      omega
  have hcount := card_reciprocal_pairs_le_witness_bound
    (fun s : reciprocalPairSolutions M a m => s.val.1.val)
    (fun s : reciprocalPairSolutions M a m => s.val.2.val)
    (fun s t h => Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))) hu hsM hMv z hz hB
  have hq : (1 : ℝ) ≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  have hpower := reciprocalPairWitness_pow_le hq (m := m) hd
  calc
    _ ≤ (Nat.card F : ℝ)^(W+1) * ((Nat.card F-1 : ℕ) : ℝ) *
        (D*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ))) := hcount
    _ ≤ ((Nat.card F : ℝ)^2 *
        (1+(Nat.card F : ℝ)^((3*(m : ℝ)-M.natDegree)/2)+
          (Nat.card F : ℝ)^(2*(m : ℝ)+(gcd M a).natDegree-M.natDegree))) *
        ((Nat.card F-1 : ℕ) : ℝ) * (D*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpower (Nat.cast_nonneg _))
        (mul_nonneg hD.le (Real.rpow_nonneg (by positivity) _))
    _ = _ := by ring

/-- The squarefree reciprocal pair estimate, uniform in the modulus, residue and radius. -/
theorem card_reciprocal_pairs_le_const_rpow (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M a : F[X]), M.Monic → Squarefree M → ∀ m : ℕ,
      1 ≤ m → m ≤ M.natDegree →
      (Nat.card (reciprocalPairSolutions M a m) : ℝ) ≤
        C * (Nat.card F : ℝ)^(η*(M.natDegree : ℝ)) *
        (1 + (Nat.card F : ℝ)^((3*(m : ℝ)-M.natDegree)/2) +
          (Nat.card F : ℝ)^(2*(m : ℝ)+(gcd a M).natDegree-M.natDegree)) := by
  obtain ⟨D,hD,hdiv⟩ := reciprocal_rhs_divisor_bound (F := F) η hη
  let A : ℝ := (Nat.card F : ℝ)^2 * ((Nat.card F-1 : ℕ) : ℝ) * D
  let C : ℝ := max 1 A
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCA : A ≤ C := le_max_right _ _
  have hq : (1 : ℝ) ≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  have hq0 : (0 : ℝ) < Nat.card F := lt_of_lt_of_le zero_lt_one hq
  refine ⟨C,lt_of_lt_of_le zero_lt_one hC1,fun M a hM hsM m hm hmr => ?_⟩
  rw [gcd_comm a M]
  by_cases ha : M ∣ a
  · have hg : gcd M a = M := (gcd_eq_left_iff M a hM.normalize_eq_self).mpr ha
    have hcard : (Nat.card (reciprocalPairSolutions M a m) : ℝ) ≤ (Nat.card F : ℝ)^m := by
      exact_mod_cast card_reciprocal_pairs_of_modulus_dvd hM ha hmr
    have hpow : (Nat.card F : ℝ)^m ≤ (Nat.card F : ℝ)^(2*(m : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq (by nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    have hsum : (Nat.card F : ℝ)^(2*(m : ℝ)) ≤
        1+(Nat.card F : ℝ)^((3*(m : ℝ)-M.natDegree)/2)+
          (Nat.card F : ℝ)^(2*(m : ℝ)+(gcd M a).natDegree-M.natDegree) := by
      rw [hg, add_sub_cancel_right]
      have hnon := Real.rpow_nonneg hq0.le ((3*(m : ℝ)-M.natDegree)/2)
      linarith
    have hfactor : 1 ≤ C*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ)) := by
      have hpow1 := Real.one_le_rpow hq (mul_nonneg hη.le (Nat.cast_nonneg M.natDegree))
      nlinarith
    exact (hcard.trans hpow).trans (hsum.trans
      (le_mul_of_one_le_left (by positivity) hfactor))
  · exact (card_reciprocal_pairs_nonzero_bound hD hdiv hM hsM ha hm hmr).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg hq0.le _)) (by positivity))

end
end ChowlaAndTwinPrimeOverFqT
