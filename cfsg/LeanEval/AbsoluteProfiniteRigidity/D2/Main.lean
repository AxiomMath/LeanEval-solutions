module

public import LeanEval.AbsoluteProfiniteRigidity.D2.SurjectiveOfProfiniteIso
public import LeanEval.AbsoluteProfiniteRigidity.Basic

/-! # D2 (BMRS §7): a representation with non-virtually-solvable image is onto

The proof is the ported development (`Submission/D2/Wip/`), glued in
`D2/SurjectiveOfProfiniteIso.lean`; here we only weaken "not virtually solvable" to "infinite". -/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D2

open Group

/-- A subgroup that is not virtually solvable is infinite (its trivial subgroup would otherwise
have finite index). -/
theorem infinite_of_notVirtuallySolvable {G : Type} [Group G] {L : Subgroup G}
    (h : NotVirtuallySolvable L) : Infinite L := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  haveI : (⊥ : Subgroup L).FiniteIndex := inferInstance
  exact h ⊥ this (_root_.isSolvable_of_comm fun a b => Subsingleton.elim _ _)

theorem surjective_of_notVirtuallySolvable' (Δ : Type) [Group Δ] [FG Δ] [ResiduallyFinite Δ]
    (e : profiniteCompletion Δ ≃ₜ* profiniteCompletion Γ) (ρ : Δ →* Γ)
    (hρ : NotVirtuallySolvable ρ.range) : Function.Surjective ρ :=
  MonoidHom.range_eq_top.mp (wip_range_eq_top Δ e ρ (infinite_of_notVirtuallySolvable hρ))

end AbsoluteProfiniteRigidity.Submission.D2
