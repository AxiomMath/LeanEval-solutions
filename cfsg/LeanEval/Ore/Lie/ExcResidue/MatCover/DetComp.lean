module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.RCFCyc
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.PowerBasis

/-!
# Determinant of the companion matrix
-/

public section
noncomputable section
open Polynomial Module CFSG.LeanEval.Ore.ExcResidue

namespace CFSG.LeanEval.Ore.ExcResidue

variable {K : Type} [Field K]

theorem det_compMat (f : K[X]) (hf : f.Monic) :
    (compMat f).det = (-1) ^ f.natDegree * f.coeff 0 := by
  obtain ⟨b, hb⟩ := cyc f hf
  rw [← hb, LinearMap.det_toMatrix]
  have hf0 : f ≠ 0 := hf.ne_zero
  let pb := AdjoinRoot.powerBasis hf0
  have hd : pb.dim = f.natDegree := AdjoinRoot.powerBasis_dim hf0
  have hg : pb.gen = AdjoinRoot.root f := AdjoinRoot.powerBasis_gen hf0
  have hm : minpoly K pb.gen = f := by
    rw [hg, AdjoinRoot.minpoly_root hf0, hf.leadingCoeff]; simp
  have h1 : ((qEquiv f : _ →ₗ[K] _) ∘ₗ xMul f ∘ₗ ((qEquiv f).symm : _ →ₗ[K] _)) =
      Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.root f) := by
    refine LinearMap.ext fun g => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, qEquiv_xMul, LinearEquiv.apply_symm_apply]
    rfl
  rw [← LinearMap.det_conj (xMul f) (qEquiv f), h1, ← Algebra.norm_apply, ← hg,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm, hd]

end CFSG.LeanEval.Ore.ExcResidue
