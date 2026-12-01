module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Wire

set_option maxSynthPendingDepth 3

/-!
# Completely split points and the degree as maximal fibre cardinality (book 6.2.1, 6.2.2, 6.2.4)

All three are proved nodes (cluster P-deg).  `fieldDeg π` is `[K(Y) : K(X)]` for a dominant
morphism of integral schemes; `IsCompletelySplitAt π t` says the fibre over `t` is a reduced
disjoint union of copies of `Spec κ(t)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

/-- **Book 6.2.1 / 6.2.2** (char 0): a quasi-finite dominant morphism of integral `k`-varieties
(`k` of characteristic 0, hence perfect, infinite) and `X` of dimension `≥ 1`
(`[Nontrivial X]`; for `X = Spec ℚ`, `Y = Spec ℚ(i)` the statement is false) is completely split over a dense set of closed
points of the target. -/
theorem dense_completelySplit {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [Nontrivial X] (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType fX] [LocallyOfFiniteType fY] (π : Y ⟶ X) (hπ : π ≫ fX = fY)
    [LocallyQuasiFinite π] [QuasiCompact π] (hdom : π (genericPoint Y) = genericPoint X) :
    Dense {t : X | IsClosed ({t} : Set X) ∧ IsCompletelySplitAt π t} := by
  rw [dense_iff_inter_open]
  intro W hW hne
  obtain ⟨t, htW, hcl, hsp, -⟩ := Split.exists_split_point hπ hdom ⟨W, hW⟩ hne
  exact ⟨t, htW, hcl, hsp⟩

/-- **Book 6.2.4** (char 0): for a generically finite dominant morphism `Y → X` of integral
`k`-varieties with `X` normal, the degree `[K(Y):K(X)]` is the maximal cardinality of a finite
fibre over a closed point. -/
theorem fieldDeg_eq_iSup_card {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsNormal X] [Nontrivial X] (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType fX] [LocallyOfFiniteType fY] (π : Y ⟶ X) (hπ : π ≫ fX = fY)
    (hdom : π (genericPoint Y) = genericPoint X) [LocallyQuasiFinite π] [QuasiCompact π]
    [IsSeparated π] :
    (fieldDeg π hdom : ℕ∞) = ⨆ (t : X) (_ : IsClosed ({t} : Set X) ∧ (π ⁻¹' {t}).Finite),
      ((π ⁻¹' {t}).ncard : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨t, -, hcl, -, hfi, hcard⟩ :=
      Split.exists_split_point hπ hdom ⊤ ⟨genericPoint X, trivial⟩
    calc (fieldDeg π hdom : ℕ∞) = ((π ⁻¹' {t}).ncard : ℕ∞) := by rw [hcard]
      _ ≤ _ := le_iSup₂_of_le t ⟨hcl, hfi⟩ le_rfl
  · refine iSup₂_le fun t _ => ?_
    haveI : LocallyOfFiniteType π := by subst hπ; exact LocallyOfFiniteType.of_comp (f := π) (g := fX) inferInstance
    exact_mod_cast Split.ncard_fibre_le_fieldDeg hdom t

end KLOS

end
