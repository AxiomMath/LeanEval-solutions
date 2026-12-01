module

public import LeanEval.Ore.Lie.TwistedE6.G.PropE12c
public import LeanEval.Ore.Lie.GaussAbstract.Avoid2
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# ²E₆ I3(C), double edge `1 – 2`, layer (c2): the two-variable polynomial of `y_{α₃}(w) y_{α₅}(θ w)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Steinberg.Adjoint CFSG.LeanEval.Ore.GaussAbstract Polynomial

open CFSG.LeanEval.Ore.Chev (Fjk AdjRoot idxH idxNeg idxNegPair eRow eCol rootVec_inl_apply Ay Fmat Emat Ymat
  Xmat Ecoord ddeg)

section Poly

variable {k : Type} [Field k]

abbrev PR2 (k : Type) [Field k] := MvPolynomial (Fin 2) k

/-- embed a one-variable polynomial in the `i`-th variable -/
@[expose] def pemb2 (i : Fin 2) (q : k[X]) : PR2 k := q.eval₂ MvPolynomial.C (MvPolynomial.X i)

theorem eval_pemb2 (u : Fin 2 → k) (i : Fin 2) (q : k[X]) :
    MvPolynomial.eval u (pemb2 i q) = q.eval (u i) := by
  unfold pemb2
  rw [Polynomial.hom_eval₂, MvPolynomial.eval_X]
  have h : (MvPolynomial.eval u).comp MvPolynomial.C = RingHom.id k :=
    RingHom.ext fun a => by simp
  rw [h]
  rfl

theorem degreeOf_pemb2 (l i : Fin 2) (q : k[X]) :
    (pemb2 i q).degreeOf l ≤ if l = i then q.natDegree else 0 := by
  classical
  unfold pemb2
  rw [Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
  by_cases h : l = i
  · subst h
    simp only [MvPolynomial.degreeOf_X, if_true, mul_one]
    have := Finset.mem_range.1 hm
    omega
  · simp [MvPolynomial.degreeOf_X, h]

/-- the `k[X]`-matrix of `y_j(X)` in `E₆` -/
@[expose] def PAm6 (j : Fin Tag.E6.rank) : Matrix (Fin (nLab Tag.E6)) (Fin (nLab Tag.E6)) k[X] :=
  (Ay Tag.E6 j).map (Polynomial.map (Int.castRingHom k))

theorem eval_PAm6 (j : Fin Tag.E6.rank) (w : k) (a b : Fin (nLab Tag.E6)) :
    (PAm6 j a b).eval w = Ymat (K := k) j w a b := by
  simp only [PAm6, Matrix.map_apply, Polynomial.eval_map, Ymat]
  rw [CFSG.LeanEval.Ore.Chev.natMat_yUnit]

theorem natDegree_PAm6 (j : Fin Tag.E6.rank) (a b : Fin (nLab Tag.E6)) :
    (PAm6 (k := k) j a b).natDegree ≤ 2 :=
  (Polynomial.natDegree_map_le).trans (CFSG.LeanEval.Ore.Chev.natDegree_Ay_le_two (by decide) j a b)

/-- the two-variable polynomial `Σ (Q r a) (Y₂(X₀) Y₄(X₁))_{a c}` -/
@[expose] def Rp (Q : Matrix (Fin (nLab Tag.E6)) (Fin (nLab Tag.E6)) k) (r c : Fin (nLab Tag.E6)) : PR2 k :=
  ∑ b, ∑ a, MvPolynomial.C (Q r a) * (pemb2 0 (PAm6 (nd 2) a b) * pemb2 1 (PAm6 (nd 4) b c))

theorem eval_Rp (Q : Matrix (Fin (nLab Tag.E6)) (Fin (nLab Tag.E6)) k) (r c : Fin (nLab Tag.E6))
    (u : Fin 2 → k) :
    MvPolynomial.eval u (Rp Q r c) = (Q * (Ymat (nd 2) (u 0) * Ymat (nd 4) (u 1))) r c := by
  simp only [Rp, map_sum, map_mul, MvPolynomial.eval_C, eval_pemb2, eval_PAm6, Matrix.mul_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]

theorem degreeOf_Rp (Q : Matrix (Fin (nLab Tag.E6)) (Fin (nLab Tag.E6)) k) (r c : Fin (nLab Tag.E6))
    (l : Fin 2) : (Rp Q r c).degreeOf l ≤ 2 := by
  unfold Rp
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h0 := degreeOf_pemb2 l 0 (PAm6 (k := k) (nd 2) a b)
  have h1 := degreeOf_pemb2 l 1 (PAm6 (k := k) (nd 4) b c)
  have n0 := natDegree_PAm6 (k := k) (nd 2) a b
  have n1 := natDegree_PAm6 (k := k) (nd 4) b c
  fin_cases l <;> simp at h0 h1 ⊢ <;> omega

end Poly

end CFSG.LeanEval.Ore.TwistedE6Core
