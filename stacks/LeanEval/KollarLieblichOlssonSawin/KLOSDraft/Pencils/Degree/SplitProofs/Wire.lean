module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaves

set_option maxSynthPendingDepth 3

/-!
# Wiring for `Split.lean`: closed points with split fibre of the right cardinality
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

namespace Split

variable {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [Nontrivial X] {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)}
    [LocallyOfFiniteType fX] [LocallyOfFiniteType fY] {π : Y ⟶ X} (hπ : π ≫ fX = fY)
    [LocallyQuasiFinite π] [QuasiCompact π]

include hπ in
/-- Every nonempty open of `X` contains a closed completely split point whose fibre has exactly
`[K(Y):K(X)]` points. -/
theorem exists_split_point (hdom : π (genericPoint Y) = genericPoint X) (V : X.Opens)
    (hV : (V : Set X).Nonempty) :
    ∃ t : X, t ∈ V ∧ IsClosed ({t} : Set X) ∧ IsCompletelySplitAt π t ∧
      (π ⁻¹' {t}).Finite ∧ (π ⁻¹' {t}).ncard = fieldDeg π hdom := by
  obtain ⟨U, hUV, hne, hU, hUY, hfin, het⟩ := exists_affine_finite_etale hπ hdom V hV
  obtain ⟨_, hft, hna⟩ := affine_data hπ U hU hne
  have hinj := appLE_injective hπ hdom U hne
  letI : Algebra Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  haveI : Nonempty U := hne.to_subtype
  haveI : IsDomain Γ(X, U) := inferInstance
  haveI : Nonempty (π ⁻¹ᵁ U) := by
    have : genericPoint X ∈ (U : Set X) := (genericPoint_spec X).mem_open_set_iff U.isOpen |>.2 (by simpa using hne)
    exact ⟨⟨genericPoint Y, by simpa [hdom] using this⟩⟩
  haveI : IsDomain Γ(Y, π ⁻¹ᵁ U) := inferInstance
  haveI : Module.Finite Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := hfin
  haveI : Algebra.Etale Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := het
  haveI : FaithfulSMul Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := (faithfulSMul_iff_algebraMap_injective Γ(X, U) Γ(Y, π ⁻¹ᵁ U)).2 hinj
  obtain ⟨m, hm, -, hs⟩ := exists_maximal_split (B := Γ(Y, π ⁻¹ᵁ U)) hna (1 : Γ(X, U)) one_ne_zero
  obtain ⟨t, htU, hcl, hsp, hfi, hcard⟩ := split_of_isSplitAlg hπ U hU hUY hfin m _ hs
  refine ⟨t, hUV htU, hcl, hsp, hfi, ?_⟩
  rw [hcard, fieldDeg_eq_finrank hπ hdom U hU hne hUY hfin]

end Split

end KLOS

end
