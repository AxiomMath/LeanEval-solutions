module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetKernel

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaCosetDecomposition
open UpperHalfPlane TernaryThetaDiscriminant TernaryThetaCosetArithmetic TernaryThetaCosetKernel

lemma scale_injective (N : ℕ) [NeZero N] : Function.Injective (scale N) := by
  intro v w h
  have hN : (N:ℤ)≠0 := by exact_mod_cast NeZero.ne N
  funext i
  fin_cases i
  · have hh := congrFun h 0
    change 2*v 0=2*w 0 at hh
    exact mul_left_cancel₀ (by norm_num : (2:ℤ)≠0) hh
  · exact mul_left_cancel₀ hN (congrFun h 1)
  · exact mul_left_cancel₀ hN (congrFun h 2)

lemma residue_shift (N : ℕ) (r : Residues N) (w : Fin 3→ℤ) :
    residue N (representative N r+scale N w)=r := by
  rw [map_add,residue_representative,(residue_zero_iff N _).mpr ⟨w,rfl⟩,add_zero]

lemma coset_bijective (N : ℕ) [NeZero N] :
    Function.Bijective (fun p : Residues N × (Fin 3→ℤ) => representative N p.1+scale N p.2) := by
  constructor
  · rintro ⟨r,v⟩ ⟨s,w⟩ h
    have hrs : r=s := by simpa only [residue_shift] using congrArg (residue N) h
    subst s
    exact Prod.ext rfl (scale_injective N (add_left_cancel h))
  · intro v
    obtain ⟨w,hw⟩ := residue_eq_exists_shift N v (representative N (residue N v))
      (residue_representative N (residue N v)).symm
    exact ⟨(residue N v,w),hw.symm⟩

/-- Every actual dual lattice point occurs in exactly one residue coset and one integral translate. -/
def cosetEquiv (N : ℕ) [NeZero N] : Residues N × (Fin 3→ℤ) ≃ (Fin 3→ℤ) :=
  Equiv.ofBijective (fun p => representative N p.1+scale N p.2) (coset_bijective N)

lemma cosetEquiv_apply (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3→ℤ) :
    cosetEquiv N (r,w)=representative N r+scale N w := rfl

lemma summable_coset_weight (N : ℕ) [NeZero N] (z τ : ℍ) (A : Residues N→ℂ) :
    Summable (fun p : Residues N × (Fin 3→ℤ) => A p.1*term N p.1 z τ p.2) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun p => norm_nonneg (A p.1*term N p.1 z τ p.2))).mpr
  constructor
  · intro r
    exact ((TernaryThetaCosetKernel.summable N r z τ).mul_left (A r)).norm
  · exact hasSum_fintype _ |>.summable

/-- Exact finite-residue decomposition of the actual dual lattice sum. -/
lemma sum_dual_cosets (N : ℕ) [NeZero N] (z τ : ℍ) (A : Residues N→ℂ) :
    (∑'v : Fin 3→ℤ,A (residue N v)*TernaryThetaPartialDerivatives.scalarTerm z τ.re τ.im (realParameter N v))=
      ∑r : Residues N,A r*raw N r z τ := by
  rw [←(cosetEquiv N).tsum_eq]
  have he : (fun p : Residues N × (Fin 3→ℤ) =>
      A (residue N (cosetEquiv N p))*TernaryThetaPartialDerivatives.scalarTerm z τ.re τ.im (realParameter N (cosetEquiv N p)))=
    (fun p => A p.1*term N p.1 z τ p.2) := by
    funext p
    rw [cosetEquiv_apply,residue_shift]
    rfl
  rw [he,(summable_coset_weight N z τ A).tsum_prod]
  rw [tsum_fintype (f:=fun r : Residues N => ∑'w : Fin 3→ℤ,A r*term N r z τ w)]
  apply Finset.sum_congr rfl
  intro r _
  change (∑'w : Fin 3→ℤ,A r*term N r z τ w)=A r*(∑'w : Fin 3→ℤ,term N r z τ w)
  exact tsum_mul_left

end DirichletWeylBound.TernaryThetaCosetDecomposition
