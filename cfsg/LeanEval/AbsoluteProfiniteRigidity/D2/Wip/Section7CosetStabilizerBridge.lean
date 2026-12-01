module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiPresentationGenerators
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# Recovering subgroups from relabelled coset actions

Two subgroups whose transitive coset actions become the same permutation
representation after relabelling are abstractly isomorphic.  The base cosets
may be sent to different points; transitivity conjugates their stabilizers.
-/

open Group

namespace Submission.Section7CosetStabilizerBridge

open Submission.BianchiPresentationGenerators

noncomputable section

universe u

/-- The permutation representation obtained by transporting the left-coset
action through a chosen labelling. -/
def relabelledCosetAction {G : Type u} [Group G] {n : ℕ}
    (H : Subgroup G) (e : (G ⧸ H) ≃ Fin n) :
    G →* Equiv.Perm (Fin n) :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))

@[simp] theorem relabelledCosetAction_apply {G : Type u} [Group G]
    {n : ℕ} (H : Subgroup G) (e : (G ⧸ H) ≃ Fin n)
    (g : G) (a : G ⧸ H) :
    relabelledCosetAction H e g (e a) = e (g • a) := by
  simp [relabelledCosetAction, Equiv.permCongr_apply]

/-- Equality on an algebraic generating set determines two relabelled coset
actions. -/
theorem relabelledCosetAction_eq_of_eqOn_generators
    {G : Type u} [Group G] {n : ℕ} {S : Set G}
    (hS : Subgroup.closure S = ⊤)
    (H K : Subgroup G)
    (eH : (G ⧸ H) ≃ Fin n) (eK : (G ⧸ K) ≃ Fin n)
    (hgen : ∀ g ∈ S,
      relabelledCosetAction H eH g = relabelledCosetAction K eK g) :
    relabelledCosetAction H eH = relabelledCosetAction K eK := by
  apply MonoidHom.eq_of_eqOn_dense hS
  intro g hg
  exact hgen g hg

/-- If the transported coset permutation representations agree, their point
stabilizers are conjugate and hence the original subgroups are isomorphic. -/
noncomputable def subgroupMulEquivOfRelabelledCosetActionEq
    {G : Type u} [Group G] {n : ℕ}
    (H K : Subgroup G)
    (eH : (G ⧸ H) ≃ Fin n) (eK : (G ⧸ K) ≃ Fin n)
    (haction : relabelledCosetAction H eH =
      relabelledCosetAction K eK) :
    H ≃* K := by
  let rho : G →* Equiv.Perm (Fin n) := relabelledCosetAction H eH
  letI : MulAction G (Fin n) := MulAction.compHom (Fin n) rho
  let oH : Fin n := eH (↑(1 : G) : G ⧸ H)
  let oK : Fin n := eK (↑(1 : G) : G ⧸ K)
  have hstabH : MulAction.stabilizer G oH = H := by
    ext g
    rw [MulAction.mem_stabilizer_iff]
    change rho g oH = oH ↔ g ∈ H
    change relabelledCosetAction H eH g
        (eH (↑(1 : G) : G ⧸ H)) =
      eH (↑(1 : G) : G ⧸ H) ↔ g ∈ H
    rw [relabelledCosetAction_apply]
    constructor
    · intro hg
      have hfix : g • (↑(1 : G) : G ⧸ H) =
          (↑(1 : G) : G ⧸ H) := eH.injective hg
      rw [← MulAction.stabilizer_quotient H]
      exact MulAction.mem_stabilizer_iff.mpr hfix
    · intro hg
      apply congrArg eH
      apply MulAction.mem_stabilizer_iff.mp
      rw [MulAction.stabilizer_quotient]
      exact hg
  have hstabK : MulAction.stabilizer G oK = K := by
    ext g
    rw [MulAction.mem_stabilizer_iff]
    change rho g oK = oK ↔ g ∈ K
    rw [show rho = relabelledCosetAction K eK by exact haction]
    change relabelledCosetAction K eK g
        (eK (↑(1 : G) : G ⧸ K)) =
      eK (↑(1 : G) : G ⧸ K) ↔ g ∈ K
    rw [relabelledCosetAction_apply]
    constructor
    · intro hg
      have hfix : g • (↑(1 : G) : G ⧸ K) =
          (↑(1 : G) : G ⧸ K) := eK.injective hg
      rw [← MulAction.stabilizer_quotient K]
      exact MulAction.mem_stabilizer_iff.mpr hfix
    · intro hg
      apply congrArg eK
      apply MulAction.mem_stabilizer_iff.mp
      rw [MulAction.stabilizer_quotient]
      exact hg
  let hexists :=
    MulAction.IsPretransitive.exists_smul_eq (M := G) (α := G ⧸ H)
      (↑(1 : G) : G ⧸ H) (eH.symm oK)
  let g : G := Classical.choose hexists
  have hg : g • (↑(1 : G) : G ⧸ H) = eH.symm oK :=
    Classical.choose_spec hexists
  have horbit : oK = g • oH := by
    change oK = rho g oH
    rw [show rho = relabelledCosetAction H eH by rfl]
    rw [relabelledCosetAction_apply, hg, eH.apply_symm_apply]
  exact (MulEquiv.subgroupCongr hstabH).symm |>.trans
    ((MulAction.stabilizerEquivStabilizer horbit).trans
      (MulEquiv.subgroupCongr hstabK))

/-- Convenient generator-level form of the stabilizer bridge. -/
noncomputable def subgroupMulEquivOfSameRelabelledGenerators
    {G : Type u} [Group G] {n : ℕ} {S : Set G}
    (hS : Subgroup.closure S = ⊤)
    (H K : Subgroup G)
    (eH : (G ⧸ H) ≃ Fin n) (eK : (G ⧸ K) ≃ Fin n)
    (hgen : ∀ g ∈ S,
      relabelledCosetAction H eH g = relabelledCosetAction K eK g) :
    H ≃* K :=
  subgroupMulEquivOfRelabelledCosetActionEq H K eH eK
    (relabelledCosetAction_eq_of_eqOn_generators hS H K eH eK hgen)

end

end Submission.Section7CosetStabilizerBridge
