module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterCosetGeneration
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CosetStabilizerBridge

@[expose] public section

/-!
# The explicit sister coset action is `model12F`

The finite certificate for the sister subgroup supplies twelve left-coset
states.  This file records the small final permutation that labels those
states in the normal form used by the degree-twelve model list.
-/

namespace Submission.Section7SisterCosetRelabelling

open Submission.BianchiPresentationGenerators
open Submission.Section7CosetStabilizerBridge
open Submission.Section7LowIndexModels
open Submission.Section7SisterCosetGeneration
open Submission.Section7SisterFiniteIndex

noncomputable section

/-- Relabel the twelve certified sister cosets into the normal form used by
`model12F`. -/
def sisterModel12FRelabelling : Equiv.Perm (Fin 12) where
  toFun := ![4, 10, 11, 3, 0, 5, 9, 8, 1, 6, 7, 2]
  invFun := ![4, 8, 11, 3, 0, 5, 9, 10, 7, 6, 1, 2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem sisterModel12FRelabelling_x (i : Fin 12) :
    sisterModel12FRelabelling (sisterLeftCosetX i) =
      model12F.x (sisterModel12FRelabelling i) := by
  fin_cases i <;> decide

theorem sisterModel12FRelabelling_y (i : Fin 12) :
    sisterModel12FRelabelling (sisterLeftCosetY i) =
      model12F.y (sisterModel12FRelabelling i) := by
  fin_cases i <;> decide

theorem sisterModel12FRelabelling_z (i : Fin 12) :
    sisterModel12FRelabelling (sisterLeftCosetZ i) =
      model12F.z (sisterModel12FRelabelling i) := by
  fin_cases i <;> decide

/-- The concrete labelling of left cosets for which the three Bianchi
generators act as `model12F`. -/
noncomputable def sisterModel12FCosetEquiv :
    (PSL3 ⧸ sisterSubgroup) ≃ Fin 12 :=
  sisterLeftCosetStateEquiv.symm.trans sisterModel12FRelabelling

@[simp] theorem sisterModel12FCosetEquiv_state (i : Fin 12) :
    sisterModel12FCosetEquiv (sisterLeftCosetState i) =
      sisterModel12FRelabelling i := by
  simp [sisterModel12FCosetEquiv, ← sisterLeftCosetStateEquiv_apply]

private theorem sisterRelabelledCosetAction_x_apply (i : Fin 12) :
    relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv x
        (sisterModel12FRelabelling i) =
      model12F.x (sisterModel12FRelabelling i) := by
  calc
    relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv x
        (sisterModel12FRelabelling i) =
        relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv x
          (sisterModel12FCosetEquiv (sisterLeftCosetState i)) :=
      congrArg _ (sisterModel12FCosetEquiv_state i).symm
    _ = sisterModel12FCosetEquiv (x • sisterLeftCosetState i) :=
      relabelledCosetAction_apply sisterSubgroup sisterModel12FCosetEquiv
        x (sisterLeftCosetState i)
    _ = sisterModel12FCosetEquiv
        (sisterLeftCosetState (sisterLeftCosetX i)) := by
      rw [x_smul_sisterLeftCosetState]
    _ = sisterModel12FRelabelling (sisterLeftCosetX i) :=
      sisterModel12FCosetEquiv_state _
    _ = model12F.x (sisterModel12FRelabelling i) :=
      sisterModel12FRelabelling_x i

private theorem sisterRelabelledCosetAction_y_apply (i : Fin 12) :
    relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv y
        (sisterModel12FRelabelling i) =
      model12F.y (sisterModel12FRelabelling i) := by
  calc
    relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv y
        (sisterModel12FRelabelling i) =
        relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv y
          (sisterModel12FCosetEquiv (sisterLeftCosetState i)) :=
      congrArg _ (sisterModel12FCosetEquiv_state i).symm
    _ = sisterModel12FCosetEquiv (y • sisterLeftCosetState i) :=
      relabelledCosetAction_apply sisterSubgroup sisterModel12FCosetEquiv
        y (sisterLeftCosetState i)
    _ = sisterModel12FCosetEquiv
        (sisterLeftCosetState (sisterLeftCosetY i)) := by
      rw [y_smul_sisterLeftCosetState]
    _ = sisterModel12FRelabelling (sisterLeftCosetY i) :=
      sisterModel12FCosetEquiv_state _
    _ = model12F.y (sisterModel12FRelabelling i) :=
      sisterModel12FRelabelling_y i

private theorem sisterRelabelledCosetAction_z_apply (i : Fin 12) :
    relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv z
        (sisterModel12FRelabelling i) =
      model12F.z (sisterModel12FRelabelling i) := by
  calc
    relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv z
        (sisterModel12FRelabelling i) =
        relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv z
          (sisterModel12FCosetEquiv (sisterLeftCosetState i)) :=
      congrArg _ (sisterModel12FCosetEquiv_state i).symm
    _ = sisterModel12FCosetEquiv (z • sisterLeftCosetState i) :=
      relabelledCosetAction_apply sisterSubgroup sisterModel12FCosetEquiv
        z (sisterLeftCosetState i)
    _ = sisterModel12FCosetEquiv
        (sisterLeftCosetState (sisterLeftCosetZ i)) := by
      rw [z_smul_sisterLeftCosetState]
    _ = sisterModel12FRelabelling (sisterLeftCosetZ i) :=
      sisterModel12FCosetEquiv_state _
    _ = model12F.z (sisterModel12FRelabelling i) :=
      sisterModel12FRelabelling_z i

theorem sisterRelabelledCosetAction_x :
    relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv x =
      model12F.x := by
  apply Equiv.ext
  intro j
  simpa using sisterRelabelledCosetAction_x_apply
    (sisterModel12FRelabelling.symm j)

theorem sisterRelabelledCosetAction_y :
    relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv y =
      model12F.y := by
  apply Equiv.ext
  intro j
  simpa using sisterRelabelledCosetAction_y_apply
    (sisterModel12FRelabelling.symm j)

theorem sisterRelabelledCosetAction_z :
    relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv z =
      model12F.z := by
  apply Equiv.ext
  intro j
  simpa using sisterRelabelledCosetAction_z_apply
    (sisterModel12FRelabelling.symm j)

/-- The three named Bianchi generators act on the sister cosets by the
distinguished degree-twelve model. -/
theorem sisterRelabelledCosetAction_generators :
    relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv x =
        model12F.x ∧
      relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv y =
        model12F.y ∧
      relabelledCosetAction sisterSubgroup sisterModel12FCosetEquiv z =
        model12F.z :=
  ⟨sisterRelabelledCosetAction_x,
    sisterRelabelledCosetAction_y,
    sisterRelabelledCosetAction_z⟩

/-- The precise source-side premise needed to recognize another index-twelve
subgroup of the same Bianchi group as the sister subgroup.  Establishing this
premise from a completion correspondence is deliberately kept separate. -/
def HasModel12FCosetAction (H : Subgroup PSL3) : Prop :=
  ∃ eH : (PSL3 ⧸ H) ≃ Fin 12,
    relabelledCosetAction H eH x = model12F.x ∧
      relabelledCosetAction H eH y = model12F.y ∧
      relabelledCosetAction H eH z = model12F.z

theorem sisterSubgroup_hasModel12FCosetAction :
    HasModel12FCosetAction sisterSubgroup :=
  ⟨sisterModel12FCosetEquiv,
    sisterRelabelledCosetAction_generators⟩

/-- Within the fixed ambient Bianchi group, equality of the three explicitly
relabelled coset generators identifies the corresponding stabilizers. -/
theorem nonempty_subgroupMulEquivSisterSubgroupOfModel12F
    (H : Subgroup PSL3) (hH : HasModel12FCosetAction H) :
    Nonempty (H ≃* sisterSubgroup) := by
  rcases hH with ⟨eH, hx, hy, hz⟩
  refine ⟨subgroupMulEquivOfSameRelabelledGenerators
    bianchi_generators H sisterSubgroup
      eH sisterModel12FCosetEquiv ?_⟩
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl
  · exact hx.trans sisterRelabelledCosetAction_x.symm
  · exact hy.trans sisterRelabelledCosetAction_y.symm
  · exact hz.trans sisterRelabelledCosetAction_z.symm

end

end Submission.Section7SisterCosetRelabelling
