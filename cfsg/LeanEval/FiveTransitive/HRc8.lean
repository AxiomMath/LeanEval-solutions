module

public import LeanEval.FiveTransitive.HRc7

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

namespace HRc

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] (D : HRc K F I)
  [Fintype I] [Fintype F] [Finite K]

/-- **Index bound** for subgroups of a group carrying a radical (no Levi factor needed). -/
theorem index_bound {p : ℕ} [Fact p.Prime] [CharP F p] (Dg : Subgroup K)
    (hcard : Nat.card D.E = Fintype.card F ^ (Fintype.card I + 1))
    (hDE : ∀ d ∈ Dg, HeisCtr.cj d D.E = D.E) (hDA : ∀ d ∈ Dg, HeisCtr.cj d D.A = D.A)
    (hDZ : ∀ d ∈ Dg, HeisCtr.cj d D.Z = D.Z)
    (hconj : ∀ Z0 : Subgroup K, Z0 ≤ D.Z → Z0 ≠ D.Z →
      Nat.card Z0 ≤ Nat.card (Set.range fun d : Dg => HeisCtr.cj d.1 Z0))
    (hnc : ∀ M : Subgroup K, M.Normal → D.Z ≤ M → M = ⊤)
    (N : Subgroup K) (hN : N ≠ ⊤) :
    Fintype.card F * Fintype.card F ^ (D.nP / 2) ≤ N.index := by
  classical
  haveI : Finite (K ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have hZnf : ∃ y : K ⧸ N, D.Z ⊓ MulAction.stabilizer K y ≠ D.Z := by
    by_contra hcon
    push Not at hcon
    have hker : D.Z ≤ (MulAction.toPermHom K (K ⧸ N)).ker := by
      intro z hz
      rw [MonoidHom.mem_ker]
      ext y
      have h1 : z ∈ D.Z ⊓ MulAction.stabilizer K y := by rw [hcon y]; exact hz
      exact MulAction.mem_stabilizer_iff.mp h1.2
    have htop := hnc _ inferInstance hker
    apply hN
    rw [eq_top_iff]
    intro g _
    have : g ∈ (MulAction.toPermHom K (K ⧸ N)).ker := by rw [htop]; trivial
    rw [MonoidHom.mem_ker] at this
    have h2 := congrArg (fun σ => σ ((1 : K) : K ⧸ N)) this
    simp only [MulAction.toPermHom_apply, Equiv.Perm.coe_one, id_eq] at h2
    have h3 : (QuotientGroup.mk (g * 1) : K ⧸ N) = QuotientGroup.mk 1 := h2
    rw [mul_one, QuotientGroup.eq, mul_one] at h3
    simpa using N.inv_mem h3
  obtain ⟨y, hy⟩ := D.orbit_bound_noL (p := p) Dg hcard hDE hDA hDZ hconj hZnf
  refine hy.trans ?_
  calc (MulAction.orbit K y).ncard ≤ (Set.univ : Set (K ⧸ N)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = N.index := by rw [Set.ncard_univ]; rfl

end HRc

end CFSG.Applications.LeanEval.FiveTransitive
