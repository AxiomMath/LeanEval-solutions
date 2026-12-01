module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs
public import LeanEval.AbsoluteProfiniteRigidity.D1.SquareModPrimes
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# D1 node GLB (helper): a quadratic field satisfying the `ARI` condition embeds in `ℚ(√-3)`

Blueprint node GLB (helper). Main result: `quad_embeds`, together with `exists_sq_eq_neg_three`. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Section 4 (arithmetic equivalence step identifying `K'` with `ℚ(√-3)`).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Polynomial

/-- A monic quadratic polynomial equals `X² + c₁ X + c₀` with its own coefficients. -/
theorem monic_quadratic_form (p : ℚ[X]) (hm : p.Monic) (hd : p.natDegree = 2) :
    p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n
  by_cases hn : n ≤ 2
  · interval_cases n
    · simp
    · simp [coeff_X, coeff_C]
    · have := hm.coeff_natDegree
      rw [hd] at this
      simp [this, coeff_X, coeff_C]
  · push Not at hn
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> first | omega | simp

/-- `KK` contains a square root of `-3`. -/
theorem exists_sq_eq_neg_three : ∃ s : KK, s ^ 2 = -3 := by
  have h := IsSplittingField.splits KK (X ^ 2 + C ((3 : ℕ) : ℚ))
  have hd : ((X ^ 2 + C ((3 : ℕ) : ℚ) : ℚ[X]).map (algebraMap ℚ KK)).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    have : (X ^ 2 + C ((3 : ℕ) : ℚ) : ℚ[X]).degree = 2 := by
      compute_degree!
    rw [this]; decide
  obtain ⟨a, ha⟩ := h.exists_eval_eq_zero hd
  refine ⟨a, ?_⟩
  simp at ha
  linear_combination ha



/-- A quadratic field `L` over `ℚ` in which every integer square in `L` is a square mod each prime `p ≡ 1 mod 3` embeds into `ℚ(√-3)`. -/
theorem quad_embeds {F : Type} [Field F] [CharZero F] (L : IntermediateField ℚ F)
    [FiniteDimensional ℚ L] (h2 : Module.finrank ℚ L ≤ 2)
    (HP : ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ (d : ℤ) (y : L), y ^ 2 = (d : L) →
      IsSquare (d : ZMod p)) :
    Nonempty (L →+* KK) := by
  classical
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ L
  have hdim : pb.dim = Module.finrank ℚ L := (PowerBasis.finrank pb).symm
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hnd : (minpoly ℚ pb.gen).natDegree = pb.dim := pb.natDegree_minpoly
  have hmon : (minpoly ℚ pb.gen).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hcase : pb.dim = 1 ∨ pb.dim = 2 := by omega
  rcases hcase with h1 | h2'
  · obtain ⟨a, hfa⟩ : ∃ a : ℚ, minpoly ℚ pb.gen = X + C a :=
      ⟨_, hmon.eq_X_add_C (hnd.trans h1)⟩
    refine ⟨(pb.lift (algebraMap ℚ KK (-a)) ?_).toRingHom⟩
    rw [hfa]; simp
  · obtain ⟨b, c, hbc⟩ : ∃ b c : ℚ, minpoly ℚ pb.gen = X ^ 2 + C b * X + C c :=
      ⟨_, _, monic_quadratic_form _ hmon (hnd.trans h2')⟩
    set g := pb.gen with hgdef
    have hg : g ^ 2 + algebraMap ℚ L b * g + algebraMap ℚ L c = 0 := by
      have := minpoly.aeval ℚ g
      rw [hbc] at this
      simpa using this
    have hnotmem : ∀ r : ℚ, g ≠ algebraMap ℚ L r := by
      intro r hr
      have := minpoly.natDegree_eq_one_iff.2 ⟨r, hr.symm⟩
      omega
    set D : ℚ := b ^ 2 - 4 * c with hDdef
    set y : L := 2 * g + algebraMap ℚ L b with hydef
    have hy : y ^ 2 = algebraMap ℚ L D := by
      have : algebraMap ℚ L D = (algebraMap ℚ L b) ^ 2 - 4 * algebraMap ℚ L c := by simp [hDdef]
      rw [this]; linear_combination 4 * hg
    have hD0 : D ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hy
      have hy0 : y = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hy
      apply hnotmem (-b / 2)
      have : (2 : L) * g = - algebraMap ℚ L b := by linear_combination hy0
      simp only [map_div₀, map_neg, map_ofNat]
      field_simp
      linear_combination this
    set q : ℕ := D.den with hq
    set d : ℤ := D.num * D.den with hd
    have hq0 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 D.den_ne_zero
    have hDd : (q : ℚ) ^ 2 * D = (d : ℚ) := by
      have := Rat.mul_den_eq_num D
      simp only [hd, hq]; push_cast; rw [← this]; ring
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0] at hDd
      simp at hDd
      rcases hDd with h | h
      · exact D.den_ne_zero h
      · exact hD0 h
    set y' : L := (q : L) * y with hy'
    have hyy : y' ^ 2 = (d : L) := by
      have : (d : L) = algebraMap ℚ L ((q : ℚ) ^ 2 * D) := by rw [hDd]; simp
      rw [this, hy', mul_pow, hy]; simp
    have hsq := isSquare_or_isSquare_neg_three_mul d hd0
      (fun p hp h3 => HP p hp h3 d y' hyy)
    rcases hsq with ⟨m, hm⟩ | ⟨m, hm⟩
    · exfalso
      have hm' : y' ^ 2 = (m : L) ^ 2 := by rw [hyy, hm]; push_cast; ring
      have hgy : g = (y' / q - algebraMap ℚ L b) / 2 := by
        simp only [hy', hydef]; field_simp; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hm' with h | h
      · apply hnotmem (((m : ℚ) / q - b) / 2)
        rw [hgy, h]; simp
      · apply hnotmem (((-m : ℚ) / q - b) / 2)
        rw [hgy, h]; simp
    · obtain ⟨s, hs⟩ := exists_sq_eq_neg_three
      set t : KK := (m : KK) / (3 * q) * s with ht
      have hq0' : (q : KK) ≠ 0 := Nat.cast_ne_zero.2 D.den_ne_zero
      have hqd : (d : KK) = (D : KK) * (q : KK) ^ 2 := by
        have := congrArg (algebraMap ℚ KK) hDd
        simp at this
        rw [← this]; ring
      have hm' : (m : KK) ^ 2 = -3 * (d : KK) := by
        have := congrArg (fun z : ℤ => (z : KK)) hm
        push_cast at this
        linear_combination (-1 : KK) * this
      have htt : t ^ 2 = (D : KK) := by
        simp only [ht]
        have : (3 * (q : KK)) ≠ 0 := by simp [hq0']
        field_simp
        linear_combination s ^ 2 * hm' - 3 * (d : KK) * hs + 9 * hqd
      refine ⟨(pb.lift ((t - (b : KK)) / 2) ?_).toRingHom⟩
      rw [hbc]
      simp only [map_add, map_pow, aeval_X, map_mul, aeval_C]
      have : (D : KK) = (b : KK) ^ 2 - 4 * (c : KK) := by simp [hDdef]
      simp only [eq_ratCast]
      field_simp
      linear_combination htt + this

end AbsoluteProfiniteRigidity.Submission.D1
