module

public import LeanEval.Ore.Lie.GLCore.ExcGlue
public import LeanEval.Ore.Lie.GLCore.ExcConj
public import LeanEval.Ore.Lie.GLCore.Identity

/-!
The standard transvection `fromBlocks 1 R₀ 0 1` has cyclic factorisations of characteristic polynomial
`g * h` for coprime `g`, `h`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem isUnit_det_of_isCyc {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι K} {f : K[X]}
    (hB : IsCyc B f) (h0 : f.coeff 0 ≠ 0) : IsUnit B.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, hB.1]
  exact (isUnit_one.neg.pow _).mul (isUnit_iff_ne_zero.2 h0)

theorem cycFact_std {g h : K[X]} (hg : g.Monic) (hh : h.Monic) (hcop : IsCoprime g h)
    (hg0 : g.coeff 0 ≠ 0) (hh0 : h.coeff 0 ≠ 0) (R : Matrix (Fin h.natDegree) (Fin g.natDegree) K) :
    CycFact (h * g) (fromBlocks (1 : Matrix (Fin h.natDegree) (Fin h.natDegree) K) R 0 1) := by
  obtain ⟨Ch, hCh⟩ := exists_isCyc (K := K) (ι := Fin h.natDegree) hh (by simp)
  obtain ⟨Cg, hCg⟩ := exists_isCyc (K := K) (ι := Fin g.natDegree) hg (by simp)
  have hdh := isUnit_det_of_isCyc hCh hh0
  have hdg := isUnit_det_of_isCyc hCg hg0
  set s := fromBlocks Ch 0 0 Cg with hs
  set s' := fromBlocks Ch (-(R * Cg)) 0 Cg with hs'
  have hdet : IsUnit s'.det := by
    rw [hs', Matrix.det_fromBlocks_zero₂₁]; exact hdh.mul hdg
  have hprod : fromBlocks (1 : Matrix (Fin h.natDegree) (Fin h.natDegree) K) R 0 1 * s' = s := by
    rw [hs', hs, fromBlocks_multiply]
    simp
  refine ⟨s, s'⁻¹, Matrix.isUnit_nonsing_inv_det _ hdet, ?_,
    isCyc_upper_coprime hcop.symm Ch hCh Cg hCg 0, ?_⟩
  · rw [← hprod, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  · rw [Matrix.nonsing_inv_nonsing_inv _ hdet]
    exact isCyc_upper_coprime hcop.symm Ch hCh Cg hCg _

end CFSG.LeanEval.Ore.GLCore
