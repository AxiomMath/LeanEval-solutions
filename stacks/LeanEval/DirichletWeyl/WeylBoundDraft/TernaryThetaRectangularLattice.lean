module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MultidimensionalPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaEuclidean

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularLattice
open Module MeasureTheory TernaryThetaEuclidean
open scoped RealInnerProductSpace FourierTransform

def spacing (A N : ℕ) (i : Fin 3) : ℝ := if i=0 then A else if i=2 then N else 1

lemma spacing_ne_zero (A N : ℕ) [NeZero A] [NeZero N] (i : Fin 3) : spacing A N i≠0 := by
  unfold spacing
  split_ifs
  · exact_mod_cast NeZero.ne A
  · exact_mod_cast NeZero.ne N
  · norm_num

def basis (A N : ℕ) [NeZero A] [NeZero N] : Basis (Fin 3) ℝ Space :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.unitsSMul
    (fun i => Units.mk0 (spacing A N i) (spacing_ne_zero A N i))

def lattice (A N : ℕ) [NeZero A] [NeZero N] : Submodule ℤ Space := Submodule.span ℤ (Set.range (basis A N))

instance lattice_discrete (A N : ℕ) [NeZero A] [NeZero N] : DiscreteTopology (lattice A N) := by unfold lattice;infer_instance
instance lattice_full (A N : ℕ) [NeZero A] [NeZero N] : IsZLattice ℝ (lattice A N) := by unfold lattice;infer_instance

def intBasis (A N : ℕ) [NeZero A] [NeZero N] : Basis (Fin 3) ℤ (lattice A N) := (basis A N).restrictScalars ℤ

lemma basis_apply (A N : ℕ) [NeZero A] [NeZero N] (i : Fin 3) :
    basis A N i=spacing A N i • EuclideanSpace.basisFun (Fin 3) ℝ i := by
  simp [basis,Basis.unitsSMul_apply,Units.smul_def]

lemma intBasis_coe (A N : ℕ) [NeZero A] [NeZero N] (i : Fin 3) : (intBasis A N i:Space)=basis A N i :=
  Basis.restrictScalars_apply _ _ _

lemma intBasis_real (A N : ℕ) [NeZero A] [NeZero N] : (intBasis A N).ofZLatticeBasis ℝ (lattice A N)=basis A N := by
  ext i
  rw [Basis.ofZLatticeBasis_apply,intBasis_coe]

/-- Actual covolume of the rectangular sublattice [[Aa,b],[Nc,-Aa]] in ambient product Lebesgue measure. -/
lemma covolume (A N : ℕ) [NeZero A] [NeZero N] : ZLattice.covolume (lattice A N)=(A:ℝ)*(N:ℝ) := by
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume (intBasis A N)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,MultidimensionalPoisson.std_fundamental_volume,mul_one]
  have he : ((↑) ∘ intBasis A N)=basis A N := by funext i;exact intBasis_coe A N i
  rw [he,basis,Basis.det_unitsSMul_self]
  simp [spacing,Fin.prod_univ_three,abs_of_nonneg (show (0:ℝ)≤N from Nat.cast_nonneg N),abs_of_nonneg (show (0:ℝ)≤A from Nat.cast_nonneg A)]

def integerEquiv (A N : ℕ) [NeZero A] [NeZero N] : (Fin 3→ℤ) ≃ lattice A N := (intBasis A N).equivFun.toEquiv.symm

lemma integerEquiv_coe (A N : ℕ) [NeZero A] [NeZero N] (n : Fin 3→ℤ) :
    (integerEquiv A N n:Space)=vector ![(A:ℝ)*(n 0:ℝ),(n 1:ℝ),(N:ℝ)*(n 2:ℝ)] := by
  change (((intBasis A N).equivFun.symm n:lattice A N):Space)=_
  rw [Basis.equivFun_symm_apply,AddSubmonoidClass.coe_finsetSum]
  ext j
  simp only [SetLike.val_smul,intBasis_coe,basis_apply]
  fin_cases j <;> simp [vector,
    spacing,Fin.sum_univ_succ,EuclideanSpace.basisFun_apply,mul_comm]

def dualIntegerEquiv (A N : ℕ) [NeZero A] [NeZero N] : (Fin 3→ℤ) ≃ LatticePoisson.dualLattice (lattice A N) :=
  (LatticePoisson.dualLatticeEquiv (lattice A N) (intBasis A N)).symm

lemma dualBasis_apply (A N : ℕ) [NeZero A] [NeZero N] (i : Fin 3) :
    LatticePoisson.dualBasisR (lattice A N) (intBasis A N) i=
      (spacing A N i)⁻¹ • EuclideanSpace.basisFun (Fin 3) ℝ i := by
  ext j
  have h := LatticePoisson.inner_dualBasisR (lattice A N) (intBasis A N)
    (EuclideanSpace.basisFun (Fin 3) ℝ j) i
  rw [EuclideanSpace.basisFun_inner,LatticePoisson.latticeEquivFun_apply,intBasis_real,
    basis,Basis.repr_unitsSMul] at h
  simpa [Units.smul_def,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply,PiLp.single_apply,eq_comm] using h

lemma dualIntegerEquiv_coe (A N : ℕ) [NeZero A] [NeZero N] (m : Fin 3→ℤ) :
    (dualIntegerEquiv A N m:Space)=vector ![(m 0:ℝ)/(A:ℝ),(m 1:ℝ),(m 2:ℝ)/(N:ℝ)] := by
  rw [LatticePoisson.dualLatticeEquiv_symm_repr (lattice A N) (intBasis A N)]
  have he : LatticePoisson.dualLatticeEquiv (lattice A N) (intBasis A N) (dualIntegerEquiv A N m)=m :=
    Equiv.apply_symm_apply _ _
  rw [he]
  ext j
  fin_cases j <;> simp [dualBasis_apply,spacing,EuclideanSpace.basisFun_apply,
    vector,Fin.sum_univ_succ,div_eq_mul_inv,mul_comm]

/-- Coordinate enumeration of affine Poisson on the actual rectangular sublattice. -/
lemma affine_poisson (A N : ℕ) [NeZero A] [NeZero N] (f : SchwartzMap Space ℂ) (a : Space) :
    (∑'n : Fin 3→ℤ,f (a+vector ![(A:ℝ)*(n 0:ℝ),(n 1:ℝ),(N:ℝ)*(n 2:ℝ)]))=
      ((A:ℂ)*(N:ℂ))⁻¹*∑'m : Fin 3→ℤ,𝓕 (f:Space→ℂ) (vector ![(m 0:ℝ)/(A:ℝ),(m 1:ℝ),(m 2:ℝ)/(N:ℝ)])*
        MultidimensionalPoisson.phase a (vector ![(m 0:ℝ)/(A:ℝ),(m 1:ℝ),(m 2:ℝ)/(N:ℝ)]) := by
  have h := MultidimensionalPoisson.affine_poisson (lattice A N) f a
  rw [covolume] at h
  rw [←(integerEquiv A N).tsum_eq (fun n : lattice A N => f (a+(n:Space))),
    ←(dualIntegerEquiv A N).tsum_eq (fun m : LatticePoisson.dualLattice (lattice A N) =>
      𝓕 (f:Space→ℂ) (m:Space)*MultidimensionalPoisson.phase a (m:Space))] at h
  simpa only [integerEquiv_coe,dualIntegerEquiv_coe,Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_ofNat] using h

end DirichletWeylBound.TernaryThetaRectangularLattice
