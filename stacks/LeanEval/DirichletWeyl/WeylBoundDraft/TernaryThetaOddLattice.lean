module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MultidimensionalPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaEuclidean
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddLattice
open Module MeasureTheory TernaryThetaEuclidean
open scoped RealInnerProductSpace FourierTransform

def spacing (N : ℕ) (i : Fin 3) : ℝ := if i=0 then 3 else if i=2 then N else 1

lemma spacing_ne_zero (N : ℕ) [NeZero N] (i : Fin 3) : spacing N i≠0 := by
  unfold spacing
  split_ifs
  · norm_num
  · exact_mod_cast NeZero.ne N
  · norm_num

def basis (N : ℕ) [NeZero N] : Basis (Fin 3) ℝ Space :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.unitsSMul
    (fun i => Units.mk0 (spacing N i) (spacing_ne_zero N i))

def lattice (N : ℕ) [NeZero N] : Submodule ℤ Space := Submodule.span ℤ (Set.range (basis N))

instance lattice_discrete (N : ℕ) [NeZero N] : DiscreteTopology (lattice N) := by unfold lattice;infer_instance
instance lattice_full (N : ℕ) [NeZero N] : IsZLattice ℝ (lattice N) := by unfold lattice;infer_instance

def intBasis (N : ℕ) [NeZero N] : Basis (Fin 3) ℤ (lattice N) := (basis N).restrictScalars ℤ

lemma basis_apply (N : ℕ) [NeZero N] (i : Fin 3) :
    basis N i=spacing N i • EuclideanSpace.basisFun (Fin 3) ℝ i := by
  simp [basis,Basis.unitsSMul_apply,Units.smul_def]

lemma intBasis_coe (N : ℕ) [NeZero N] (i : Fin 3) : (intBasis N i:Space)=basis N i :=
  Basis.restrictScalars_apply _ _ _

lemma intBasis_real (N : ℕ) [NeZero N] : (intBasis N).ofZLatticeBasis ℝ (lattice N)=basis N := by
  ext i
  rw [Basis.ofZLatticeBasis_apply,intBasis_coe]

/-- Actual covolume of the auxiliary sublattice [[3a,b],[Nc,-3a]] in ambient product Lebesgue measure. -/
lemma covolume (N : ℕ) [NeZero N] : ZLattice.covolume (lattice N)=3*(N:ℝ) := by
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume (intBasis N)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,MultidimensionalPoisson.std_fundamental_volume,mul_one]
  have he : ((↑) ∘ intBasis N)=basis N := by funext i;exact intBasis_coe N i
  rw [he,basis,Basis.det_unitsSMul_self]
  simp [spacing,Fin.prod_univ_three,abs_of_nonneg (show (0:ℝ)≤N from Nat.cast_nonneg N)]

def integerEquiv (N : ℕ) [NeZero N] : (Fin 3→ℤ) ≃ lattice N := (intBasis N).equivFun.toEquiv.symm

lemma integerEquiv_coe (N : ℕ) [NeZero N] (n : Fin 3→ℤ) :
    (integerEquiv N n:Space)=vector ![3*(n 0:ℝ),(n 1:ℝ),(N:ℝ)*(n 2:ℝ)] := by
  change (((intBasis N).equivFun.symm n:lattice N):Space)=_
  rw [Basis.equivFun_symm_apply,AddSubmonoidClass.coe_finsetSum]
  ext j
  simp only [SetLike.val_smul,intBasis_coe,basis_apply]
  fin_cases j <;> simp [vector,
    spacing,Fin.sum_univ_succ,EuclideanSpace.basisFun_apply,mul_comm]

def dualIntegerEquiv (N : ℕ) [NeZero N] : (Fin 3→ℤ) ≃ LatticePoisson.dualLattice (lattice N) :=
  (LatticePoisson.dualLatticeEquiv (lattice N) (intBasis N)).symm

lemma dualBasis_apply (N : ℕ) [NeZero N] (i : Fin 3) :
    LatticePoisson.dualBasisR (lattice N) (intBasis N) i=
      (spacing N i)⁻¹ • EuclideanSpace.basisFun (Fin 3) ℝ i := by
  ext j
  have h := LatticePoisson.inner_dualBasisR (lattice N) (intBasis N)
    (EuclideanSpace.basisFun (Fin 3) ℝ j) i
  rw [EuclideanSpace.basisFun_inner,LatticePoisson.latticeEquivFun_apply,intBasis_real,
    basis,Basis.repr_unitsSMul] at h
  simpa [Units.smul_def,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply,PiLp.single_apply,eq_comm] using h

lemma dualIntegerEquiv_coe (N : ℕ) [NeZero N] (m : Fin 3→ℤ) :
    (dualIntegerEquiv N m:Space)=vector ![(m 0:ℝ)/3,(m 1:ℝ),(m 2:ℝ)/(N:ℝ)] := by
  rw [LatticePoisson.dualLatticeEquiv_symm_repr (lattice N) (intBasis N)]
  have he : LatticePoisson.dualLatticeEquiv (lattice N) (intBasis N) (dualIntegerEquiv N m)=m :=
    Equiv.apply_symm_apply _ _
  rw [he]
  ext j
  fin_cases j <;> simp [dualBasis_apply,spacing,EuclideanSpace.basisFun_apply,
    vector,Fin.sum_univ_succ,div_eq_mul_inv,mul_comm]

/-- Coordinate enumeration of affine Poisson on the actual auxiliary index-three sublattice. -/
lemma affine_poisson (N : ℕ) [NeZero N] (f : SchwartzMap Space ℂ) (a : Space) :
    (∑'n : Fin 3→ℤ,f (a+vector ![3*(n 0:ℝ),(n 1:ℝ),(N:ℝ)*(n 2:ℝ)]))=
      (3*(N:ℂ))⁻¹*∑'m : Fin 3→ℤ,𝓕 (f:Space→ℂ) (vector ![(m 0:ℝ)/3,(m 1:ℝ),(m 2:ℝ)/(N:ℝ)])*
        MultidimensionalPoisson.phase a (vector ![(m 0:ℝ)/3,(m 1:ℝ),(m 2:ℝ)/(N:ℝ)]) := by
  have h := MultidimensionalPoisson.affine_poisson (lattice N) f a
  rw [covolume] at h
  rw [←(integerEquiv N).tsum_eq (fun n : lattice N => f (a+(n:Space))),
    ←(dualIntegerEquiv N).tsum_eq (fun m : LatticePoisson.dualLattice (lattice N) =>
      𝓕 (f:Space→ℂ) (m:Space)*MultidimensionalPoisson.phase a (m:Space))] at h
  simpa only [integerEquiv_coe,dualIntegerEquiv_coe,Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_ofNat] using h

end DirichletWeylBound.TernaryThetaOddLattice
