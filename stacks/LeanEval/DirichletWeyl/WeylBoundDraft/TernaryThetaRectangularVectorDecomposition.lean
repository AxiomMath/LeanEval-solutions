module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorDecomposition
open UpperHalfPlane TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic TernaryThetaRectangularVectorKernel

lemma scale_injective (M N : ℕ) [NeZero M] [NeZero N] : Function.Injective (scale M N) := by
  intro v w h
  have hN : (N:ℤ)≠0 := by exact_mod_cast NeZero.ne N
  funext i
  fin_cases i
  · have hh := congrFun h 0
    change (2*(M:ℤ)^2)*v 0=(2*(M:ℤ)^2)*w 0 at hh
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℤ)≠0) (pow_ne_zero 2 (by exact_mod_cast NeZero.ne M))) hh
  · exact mul_left_cancel₀ hN (congrFun h 1)
  · exact mul_left_cancel₀ hN (congrFun h 2)

lemma residue_shift (M N : ℕ) (r : Residues M N) (w : Fin 3→ℤ) :
    residue M N (representative M N r+scale M N w)=r := by
  rw [map_add,residue_representative,(residue_zero_iff M N _).mpr ⟨w,rfl⟩,add_zero]

lemma coset_bijective (M N : ℕ) [NeZero M] [NeZero N] :
    Function.Bijective (fun p : Residues M N × (Fin 3→ℤ) => representative M N p.1+scale M N p.2) := by
  constructor
  · rintro ⟨r,v⟩ ⟨s,w⟩ h
    have hrs : r=s := by simpa only [residue_shift] using congrArg (residue M N) h
    subst s
    exact Prod.ext rfl (scale_injective M N (add_left_cancel h))
  · intro v
    obtain ⟨w,hw⟩ := residue_eq_exists_shift M N v (representative M N (residue M N v))
      (residue_representative M N (residue M N v)).symm
    exact ⟨(residue M N v,w),hw.symm⟩

/-- Every actual dual lattice point occurs in exactly one residue coset and one integral translate. -/
def cosetEquiv (M N : ℕ) [NeZero M] [NeZero N] : Residues M N × (Fin 3→ℤ) ≃ (Fin 3→ℤ) :=
  Equiv.ofBijective (fun p => representative M N p.1+scale M N p.2) (coset_bijective M N)

lemma cosetEquiv_apply (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (w : Fin 3→ℤ) :
    cosetEquiv M N (r,w)=representative M N r+scale M N w := rfl

lemma summable_coset_weight (M N : ℕ) [NeZero M] [NeZero N] (z τ : ℍ) (A : Residues M N→ℂ) :
    Summable (fun p : Residues M N × (Fin 3→ℤ) => A p.1*term M N p.1 z τ p.2) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun p => norm_nonneg (A p.1*term M N p.1 z τ p.2))).mpr
  constructor
  · intro r
    exact ((TernaryThetaRectangularVectorKernel.summable M N r z τ).mul_left (A r)).norm
  · exact hasSum_fintype _ |>.summable

/-- Exact finite-residue decomposition of the actual dual lattice sum. -/
lemma sum_dual_cosets (M N : ℕ) [NeZero M] [NeZero N] (z τ : ℍ) (A : Residues M N→ℂ) :
    (∑'v : Fin 3→ℤ,A (residue M N v)*TernaryThetaOddSchwartz.test z τ (realParameter M N v))=
      ∑r : Residues M N,A r*raw M N r z τ := by
  rw [←(cosetEquiv M N).tsum_eq]
  have he : (fun p : Residues M N × (Fin 3→ℤ) =>
      A (residue M N (cosetEquiv M N p))*TernaryThetaOddSchwartz.test z τ (realParameter M N (cosetEquiv M N p)))=
    (fun p => A p.1*term M N p.1 z τ p.2) := by
    funext p
    rw [cosetEquiv_apply,residue_shift]
    rfl
  rw [he,(summable_coset_weight M N z τ A).tsum_prod]
  rw [tsum_fintype (f:=fun r : Residues M N => ∑'w : Fin 3→ℤ,A r*term M N r z τ w)]
  apply Finset.sum_congr rfl
  intro r _
  change (∑'w : Fin 3→ℤ,A r*term M N r z τ w)=A r*(∑'w : Fin 3→ℤ,term M N r z τ w)
  exact tsum_mul_left

end DirichletWeylBound.TernaryThetaRectangularVectorDecomposition
