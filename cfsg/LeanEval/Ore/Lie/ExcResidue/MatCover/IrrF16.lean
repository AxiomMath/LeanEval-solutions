module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.F16Poly
public import Mathlib.Algebra.Polynomial.Roots
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF16Data

/-!
# Monic irreducible polynomials over `GF16` of degree `1 .. 3`

Codes `m < 16^4` (base-16 digits = coefficients).  A candidate is monic of degree `1..3`, different
from `X`, and (degree `≥ 2`) without roots in `GF16`.  Such polynomials are exactly the monic
irreducibles of degree `≤ 3` other than `X`.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.PolyL CFSG.LeanEval.Ore.ExcResidue.F16

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Horner evaluation of a coefficient list. -/
@[expose] def evalL (l : List GF16) (a : GF16) : GF16 := l.foldr (fun c acc => c + a * acc) 0

lemma eval_toPolyL (l : List GF16) (a : GF16) : (toPolyL l).eval a = evalL l a := by
  induction l with
  | nil => simp [toPolyL, evalL]
  | cons c l ih => simp [toPolyL, evalL, ih] at ih ⊢

/-- No root in `GF16`. -/
@[expose] def noRoot (m : ℕ) : Bool :=
  (List.range 16).all fun a => decide (evalL (unpack16 m) (GF16.ofN a) ≠ 0)

/-- Candidate codes: monic of degree `1..3`, `≠ X`, root-free in degree `≥ 2`. -/
@[expose] def irrCand (m : ℕ) : Bool :=
  let l := unpack16 m
  let d := l.length - 1
  decide (l.getD d 0 = 1) && decide (1 ≤ d) && decide (d ≤ 3) && (decide (d ≠ 1) || decide (m ≠ 16)) &&
    (decide (d < 2) || noRoot m)

lemma coeff_toPoly16 (m j : ℕ) : (toPoly16 m).coeff j = (unpack16 m).getD j 0 :=
  coeff_toPolyL _ _

theorem irr_cls16 (p : GF16[X]) (hm : p.Monic) (hirr : Irreducible p) (hX : p ≠ X)
    (hd : p.natDegree ≤ 3) : ∃ m ∈ (List.range (16 ^ 4)).filter irrCand, p = toPoly16 m := by
  have hpos : 0 < p.natDegree := hirr.natDegree_pos
  obtain ⟨m, hmlt, hpm⟩ := exists_toPoly16 p (by omega)
  have hm5 : m < 16 ^ 5 := lt_of_lt_of_le hmlt (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [toPoly16_zero] at hpm
    rw [hpm] at hpos; simp at hpos
  have hlen : (unpack16 m).length - 1 = p.natDegree := by
    rw [hpm, natDegree_toPoly16 m hm0 hm5]
  have hlead : (unpack16 m).getD ((unpack16 m).length - 1) 0 = 1 := by
    rw [hlen, ← coeff_toPoly16, ← hpm]
    have := hm.coeff_natDegree
    exact this
  refine ⟨m, ?_, hpm⟩
  rw [List.mem_filter]
  refine ⟨List.mem_range.mpr hmlt, ?_⟩
  simp only [irrCand, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hlead, by omega⟩, by omega⟩, ?_⟩, ?_⟩
  · by_cases h1 : (unpack16 m).length - 1 = 1
    · right
      intro hm16
      apply hX
      rw [hpm, hm16]
      have h16 : toPoly16 16 = X := by
        have e : unpack16 16 = [GF16.ofN 0, GF16.ofN 1] := rfl
        have e0 : GF16.ofN 0 = 0 := rfl
        have e1 : GF16.ofN 1 = 1 := rfl
        simp [toPoly16, e, toPolyL, e0, e1]
      exact h16
    · left; exact h1
  · by_cases h2 : (unpack16 m).length - 1 < 2
    · left; exact h2
    · right
      simp only [noRoot, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro a _ h0
      have hroot : p.IsRoot (GF16.ofN a) := by
        rw [Polynomial.IsRoot.def, hpm]; unfold toPoly16; rw [eval_toPolyL]; exact h0
      have := Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot
      rw [Polynomial.degree_eq_natDegree hirr.ne_zero] at this
      have : p.natDegree = 1 := by exact_mod_cast this
      omega

set_option maxRecDepth 1000000 in
theorem irrBits16_eq : (List.range (16 ^ 4)).filter irrCand = irrBits16 := by decide +kernel

theorem irr_cls16' (p : GF16[X]) (hm : p.Monic) (hirr : Irreducible p) (hX : p ≠ X)
    (hd : p.natDegree ≤ 3) : ∃ m ∈ irrBits16, p = toPoly16 m := by
  obtain ⟨m, hm, h⟩ := irr_cls16 p hm hirr hX hd
  exact ⟨m, irrBits16_eq ▸ hm, h⟩

end CFSG.LeanEval.Ore.ExcResidue
