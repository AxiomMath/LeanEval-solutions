module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourcePhases
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationProjector

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineSourceSpace
open CongruenceSubgroup TernaryThetaAffineCoordinates TernaryThetaAffineIndex
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorPhase
open TernaryThetaRectangularVectorTranslation TernaryThetaRectangularVectorIsometry
open TernaryThetaAffineSourceAction TernaryThetaAffineSourcePhases

/-- Finite image of the ACTUAL original source group; not an abstract auxiliary action. -/
def image (N : ℕ) [NeZero N] : Subgroup (Equiv.Perm (Residues (width N) (period N))) :=
  (representation N).range

def fixed (N : ℕ) [NeZero N] : Submodule ℂ (Residues (width N) (period N)→ℂ) :=
  FinitePermutationProjector.fixed (image N)

lemma mem_fixed (N : ℕ) [NeZero N] (U : Residues (width N) (period N)→ℂ) :
    U∈fixed N ↔ ∀g : Gamma0 N,∀r,U (act g r)=U r := by
  constructor
  · intro h g r
    exact h ⟨representation N g,⟨g,rfl⟩⟩ r
  · intro h k r
    obtain ⟨g,hg⟩ := k.property
    rw [←hg]
    exact h g r

lemma image_fixes_affine (N : ℕ) [NeZero N] (h : image N) : h.val (residueIndex N)=residueIndex N := by
  obtain ⟨g,hg⟩ := h.property
  rw [←hg]
  exact affine_index_fixed g

lemma affine_delta_mem (N : ℕ) [NeZero N] : Pi.single (residueIndex N) (1:ℂ)∈fixed N :=
  FinitePermutationProjector.delta_mem_fixed (image N) (residueIndex N) (image_fixes_affine N)

/-- The actual source-invariance orthogonal projector on the full refined finite component space. -/
def project (N : ℕ) [NeZero N] : (Residues (width N) (period N)→ℂ) →ₗ[ℂ]
    (Residues (width N) (period N)→ℂ) := FinitePermutationProjector.linear (image N)

lemma project_mem (N : ℕ) [NeZero N] (U : Residues (width N) (period N)→ℂ) : project N U∈fixed N :=
  FinitePermutationProjector.project_mem_fixed (image N) U

lemma project_idempotent (N : ℕ) [NeZero N] (U : Residues (width N) (period N)→ℂ) :
    project N (project N U)=project N U := FinitePermutationProjector.project_idempotent (image N) U

lemma project_self_adjoint (N : ℕ) [NeZero N] (U V : Residues (width N) (period N)→ℂ) :
    FinitePermutationProjector.gram (project N U) V=FinitePermutationProjector.gram U (project N V) :=
  FinitePermutationProjector.project_self_adjoint (image N) U V

lemma project_affine (N : ℕ) [NeZero N] (U : Residues (width N) (period N)→ℂ) :
    project N U (residueIndex N)=U (residueIndex N) :=
  FinitePermutationProjector.project_fixed_coordinate (image N) (residueIndex N) (image_fixes_affine N) U

/-- Exact unnormalized synthesis operator in the genuine target S laws. -/
def S (N : ℕ) [NeZero N] : (Residues (width N) (period N)→ℂ) →ₗ[ℂ]
    (Residues (width N) (period N)→ℂ) where
  toFun := transform (width N) (period N)
  map_add' U V := by funext r;simp [transform,mul_add,Finset.sum_add_distrib]
  map_smul' c U := by
    funext r
    simp only [transform,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro s _
    ring

/-- Exact diagonal operator in the genuine target T laws. -/
def T (N : ℕ) [NeZero N] : (Residues (width N) (period N)→ℂ) →ₗ[ℂ]
    (Residues (width N) (period N)→ℂ) where
  toFun U r := tPhase (width N) (period N) r*U r
  map_add' U V := by funext r;exact mul_add _ _ _
  map_smul' c U := by funext r;change _*(c*_) = c*(_*_);ring

lemma S_project (N : ℕ) [NeZero N] (U : Residues (width N) (period N)→ℂ) :
    S N (project N U)=project N (S N U) := by
  apply FinitePermutationProjector.commute (image N) (S N) _ U
  intro h V
  obtain ⟨g,hg⟩ := h.property
  rw [←hg]
  exact transform_pull g V

lemma T_project (N : ℕ) [NeZero N] (U : Residues (width N) (period N)→ℂ) :
    T N (project N U)=project N (T N U) := by
  apply FinitePermutationProjector.commute (image N) (T N) _ U
  intro h V
  obtain ⟨g,hg⟩ := h.property
  rw [←hg]
  exact T_pull g V

lemma S_mem_fixed (N : ℕ) [NeZero N] {U : Residues (width N) (period N)→ℂ} (hU : U∈fixed N) :
    S N U∈fixed N := by
  have he := FinitePermutationProjector.project_eq_self (image N) hU
  change project N U=U at he
  rw [←he,S_project]
  exact project_mem N _

lemma T_mem_fixed (N : ℕ) [NeZero N] {U : Residues (width N) (period N)→ℂ} (hU : U∈fixed N) :
    T N U∈fixed N := by
  have he := FinitePermutationProjector.project_eq_self (image N) hU
  change project N U=U at he
  rw [←he,T_project]
  exact project_mem N _

end DirichletWeylBound.TernaryThetaAffineSourceSpace
