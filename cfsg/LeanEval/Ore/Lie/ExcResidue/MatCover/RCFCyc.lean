module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Minpoly.Field
public import LeanEval.Ore.Lie.ExcResidue.MatCover.RCFStatement

/-!
# Rational canonical form: the cyclic module `K[X]/(f)`

Multiplication by `X` on `K[X]/(f)` (`xMul`), identified with `AdjoinRoot f` (`qEquiv`); first step towards
the rational canonical form `rcf_basis` (`RCFBasis`) used by the matrix-cover argument.
-/

open Polynomial Module CFSG.LeanEval.Ore.ExcResidue

public section
noncomputable section

variable {K : Type} [Field K]

/-- Multiplication by `X` on `K[X]/(f)` as a `K`-linear map. -/
@[expose] def xMul (f : K[X]) : (K[X] ⧸ (K[X] ∙ f)) →ₗ[K] (K[X] ⧸ (K[X] ∙ f)) :=
  DistribSMul.toLinearMap K _ (X : K[X])

/-- The identification of the module quotient with `AdjoinRoot`. -/
@[expose] def qEquiv (f : K[X]) : (K[X] ⧸ (K[X] ∙ f)) ≃ₗ[K] AdjoinRoot f where
  toFun := fun x => x
  invFun := fun x => x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

lemma qEquiv_xMul (f : K[X]) (g : K[X] ⧸ (K[X] ∙ f)) :
    qEquiv f (xMul f g) = AdjoinRoot.root f * qEquiv f g := by
  induction g using Submodule.Quotient.induction_on with
  | _ g =>
    show Submodule.Quotient.mk (X • g) = AdjoinRoot.root f * AdjoinRoot.mk f g
    rw [smul_eq_mul, ← AdjoinRoot.mk_X, ← map_mul]
    rfl

lemma cyc (f : K[X]) (hf : f.Monic) :
    ∃ b : Basis (Fin f.natDegree) K (K[X] ⧸ (K[X] ∙ f)),
      LinearMap.toMatrix b b (xMul f) = compMat f := by
  have hf0 : f ≠ 0 := hf.ne_zero
  let pb := AdjoinRoot.powerBasis hf0
  have hd : pb.dim = f.natDegree := AdjoinRoot.powerBasis_dim hf0
  have hg : pb.gen = AdjoinRoot.root f := AdjoinRoot.powerBasis_gen hf0
  have hm : pb.minpolyGen = f := by
    have h1 : pb.minpolyGen = minpoly K pb.gen := PowerBasis.minpolyGen_eq pb
    rw [h1, hg, AdjoinRoot.minpoly_root hf0, hf.leadingCoeff]; simp
  have hL := pb.leftMulMatrix
  rw [hm] at hL
  refine ⟨(pb.basis.reindex (finCongr hd)).map (qEquiv f).symm, ?_⟩
  ext i j
  have h2 := congrFun (congrFun hL (Fin.cast hd.symm i)) (Fin.cast hd.symm j)
  rw [Algebra.leftMulMatrix_apply, hg] at h2
  rw [LinearMap.toMatrix_apply]
  simp only [Basis.map_repr, Basis.map_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
    Basis.reindex_apply, Basis.repr_reindex_apply, finCongr_symm, finCongr_apply]
  rw [LinearMap.toMatrix_apply] at h2
  rw [LinearEquiv.trans_apply, qEquiv_xMul, LinearEquiv.apply_symm_apply, Basis.repr_reindex_apply]
  simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply'] at h2
  simp only [finCongr_symm, finCongr_apply] at h2 ⊢
  rw [h2]
  unfold compMat
  simp only [Matrix.of_apply, hd, Fin.val_cast]
  have := i.isLt
  split_ifs <;> first | omega | simp
