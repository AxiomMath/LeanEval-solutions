module

import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.HyperplaneMain
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup

set_option maxSynthPendingDepth 3

/-!
# A hyperplane section is an ample `ℚ`-Cartier divisor (`IsAmpleDiv`)

For a closed immersion `ι : X → ℙ^{n-1}_K` of an integral Noetherian scheme, the hyperplane
divisor `hypDiv ι j` is finitely supported and `IsAmpleDiv`: at `x`, pick `i` with `x_i ∉ pt ι x`;
then `div (x_i/x_j) + hypDiv ι j = formDiv ι x_i` has complement of support `ι⁻¹ D₊(x_i)`, which is
affine as `D₊(x_i)` is affine in `Proj` and `ι` is a closed immersion.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Pdeg

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {K : Type u} [Field K] {n : ℕ}
  {ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) K)} [IsClosedImmersion ι]

private theorem hypDiv_isFin [TopologicalSpace.NoetherianSpace X] {j : Fin n}
    (hj : (MvPolynomial.X j : MvPolynomial (Fin n) K) ∉ pt ι (genericPoint X)) :
    (hypDiv ι j).IsFin := by
  refine (finite_codimOne_mem_pt (ι := ι) (MvPolynomial.isHomogeneous_X K j) hj).subset ?_
  intro y hy
  exact (formDiv_ne_zero_iff (MvPolynomial.isHomogeneous_X K j) hj y).1 hy

private theorem hypDiv_isAmpleDiv {j : Fin n}
    (hj : (MvPolynomial.X j : MvPolynomial (Fin n) K) ∉ pt ι (genericPoint X)) :
    IsAmpleDiv (hypDiv ι j) := by
  intro x
  obtain ⟨i, hi⟩ := exists_X_notMem_pt ι x
  have hiP : (MvPolynomial.X i : MvPolynomial (Fin n) K) ∉ pt ι (genericPoint X) :=
    notMem_pt_generic hi
  have hF := MvPolynomial.isHomogeneous_X K i
  have hj1 := pow_notMem_pt hj 1
  set f : X.functionField := quot ι (MvPolynomial.X i : MvPolynomial (Fin n) K)
    (MvPolynomial.X j ^ 1) hF (hX_pow j 1) hj1 with hfdef
  have hf0 : f ≠ 0 := fun h => hiP ((quot_eq_zero_iff _ _ _).1 h)
  have hdiv : divisorOf f + (1 : ℕ) • hypDiv ι j = formDiv ι (MvPolynomial.X i) hF := by
    funext y
    have := formDiv_sub_smul (ι := ι) hF hiP hj y
    simp only [Pi.add_apply, one_smul, divisorOf]
    simp only [Nat.cast_one, one_mul] at this
    rw [← this]; ring
  refine ⟨1, le_rfl, f, hf0, ?_, ?_⟩
  · rw [hdiv]; exact fun y => formDiv_nonneg hF y
  · refine ⟨ι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin n) K)
      (MvPolynomial.X i), ?_, ?_, ?_⟩
    · exact (Proj.isAffineOpen_basicOpen _ _
        ((MvPolynomial.mem_homogeneousSubmodule _ _).2 hF) Nat.one_pos).preimage ι
    · exact (Proj.mem_basicOpen _ _ _).2 hi
    · rw [hdiv, supp_formDiv hF hiP]
      ext y
      simp only [Scheme.Hom.coe_preimage, Set.mem_preimage, SetLike.mem_coe, Set.mem_compl_iff,
        Set.mem_setOf_eq]
      exact Proj.mem_basicOpen _ _ _

/-- An ample divisor with finite support exists on a normal projective variety. -/
theorem exists_isAmpleDiv_fin {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) : ∃ H : Div X, H.IsFin ∧ IsAmpleDiv H := by
  have hproj := hX.proj
  haveI := isNoetherian_of_isProjectiveHom hproj
  obtain ⟨n, ι, hι, -⟩ := hproj
  haveI := hι
  obtain ⟨j, hj⟩ := exists_X_notMem_pt ι (genericPoint X)
  exact ⟨hypDiv ι j, hypDiv_isFin hj, hypDiv_isAmpleDiv hj⟩

end KLOS.Pdeg

end
