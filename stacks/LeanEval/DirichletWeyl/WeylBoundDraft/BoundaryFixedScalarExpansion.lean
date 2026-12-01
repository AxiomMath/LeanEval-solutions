module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomScalarCharacter
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomExpansion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryFixedScalarExpansion
open Classical Complex BoundaryAtomData BoundaryScalarProjection
variable {q : ℕ} [NeZero q]

/-- An original atom with the specified actual scalar character and genuine inducing data. -/
def FixedAtom (χ ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ) : Prop :=
  Atom q χ K∧HasCharacter ψ K∧InducingPairData.Admissible χ ψ

def generated (χ ψ : DirichletCharacter ℂ q) : Submodule ℂ (ZMod q×ZMod q→ℂ) :=
  Submodule.span ℂ {K | FixedAtom χ ψ K}

lemma project_mem (χ ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ)
    (hK : K∈BoundaryAtomData.generated χ) : project ψ K∈generated χ ψ := by
  refine Submodule.span_induction (p:=fun K _=>project ψ K∈generated χ ψ) ?_ ?_ ?_ ?_ hK
  · intro A hA
    obtain ⟨φ,hφ,aφ⟩ := BoundaryAtomScalarCharacter.exists_character hA
    rw [project_eigen ψ φ A hφ]
    by_cases h : φ=ψ
    · subst φ
      rw [ite_eq_left rfl]
      exact Submodule.subset_span ⟨hA,hφ,aφ⟩
    · rw [ite_eq_right h]
      exact Submodule.zero_mem _
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro A B hA hB hPA hPB
    rw [map_add]
    exact Submodule.add_mem _ hPA hPB
  · intro z A hA hPA
    rw [map_smul]
    exact Submodule.smul_mem _ z hPA

lemma mem (χ ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ)
    (hK : K∈BoundaryAtomData.generated χ) (hψ : HasCharacter ψ K) : K∈generated χ ψ := by
  have h := project_mem χ ψ K hK
  rwa [project_fixed ψ K hψ] at h

/-- A single finite list of original atoms has the SAME actual scalar character; its coefficients
are fixed before any analytic parameter or Fourier index is supplied. -/
lemma finite_sum (χ ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ)
    (hK : K∈BoundaryAtomData.generated χ) (hψ : HasCharacter ψ K) :
    ∃ C : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}→₀ℂ,
      (C.sum fun A z=>z•A.val)=K := by
  apply Finsupp.mem_span_range_iff_exists_finsupp.mp
  have he : Set.range (fun A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}=>A.val)=
      {A | FixedAtom χ ψ A} := by ext A;simp
  rw [he]
  exact mem χ ψ K hK hψ

end DirichletWeylBound.BoundaryFixedScalarExpansion
