module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Split
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Count
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDA_Fibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDA_Dim

set_option maxSynthPendingDepth 3

/-!
# Leaf A: weighted fibre cardinality of a dominant map of curves (finite étale over a dense open)

See `RDLeaves.lean` for the plan.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.RDG

/-- (A) -/
theorem fibre_weighted_card {k : Type u} [Field k] [CharZero k] {C Γ : Scheme.{u}}
    [IsIntegral C] [IsIntegral Γ] [Nontrivial Γ]
    (pC : C ⟶ Spec (.of k)) (pΓ : Γ ⟶ Spec (.of k))
    [LocallyOfFiniteType pC] [LocallyOfFiniteType pΓ] [IsLocallyNoetherian Γ] [QuasiCompact pΓ]
    (hΓ : topologicalKrullDim Γ = 1)
    (g : C ⟶ Γ) (hg : g ≫ pΓ = pC) [LocallyQuasiFinite g] [QuasiCompact g]
    (hdom : g (genericPoint C) = genericPoint Γ) :
    ∃ S : Set Γ, S.Finite ∧ ∀ t : Γ, IsClosed ({t} : Set Γ) → t ∉ S →
      (g ⁻¹' {t}).Finite ∧ (∀ z ∈ g ⁻¹' {t}, IsClosed ({z} : Set C)) ∧
      ∑ᶠ z ∈ g ⁻¹' {t}, Stacks.EtaleCohomology.residueDegree pC z =
        Stacks.EtaleCohomology.residueDegree pΓ t * fieldDeg g hdom := by
  obtain ⟨U, -, hne, hU, hUY, hfin, het⟩ := KLOS.Split.exists_affine_finite_etale hg hdom ⊤
    ⟨genericPoint Γ, trivial⟩
  haveI : Nonempty U := hne.to_subtype
  haveI : IsDomain Γ(Γ, U) := inferInstance
  haveI : CompactSpace Γ := QuasiCompact.compactSpace_of_compactSpace pΓ
  haveI : AlgebraicGeometry.IsNoetherian Γ := ⟨⟩
  have hfinS : ((U : Set Γ)ᶜ).Finite := by
    refine finite_of_ne_univ_closed hΓ.le _ U.isOpen.isClosed_compl ?_
    intro h
    obtain ⟨x, hx⟩ := hne
    have : x ∈ ((U : Set Γ)ᶜ) := h ▸ Set.mem_univ x
    exact this hx
  refine ⟨(U : Set Γ)ᶜ, hfinS, fun t hcl ht => ?_⟩
  have htU : t ∈ U := by simpa using ht
  have := fibre_main pC pΓ g hg hU hUY hfin het t htU hcl
  rw [KLOS.Split.fieldDeg_eq_finrank hg hdom U hU hne hUY hfin]
  exact this


end KLOS.Lift6410.RDG

end
