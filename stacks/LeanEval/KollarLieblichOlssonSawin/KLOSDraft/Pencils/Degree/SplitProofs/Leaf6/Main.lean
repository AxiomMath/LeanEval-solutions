module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf6.FieldDegLeft
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf6.FieldDegRight
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf6.FiniteCase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf6.IntegralModel
public import StacksFrontier.AlgebraicGeometry.FiniteFactorization.Basic

set_option maxSynthPendingDepth 3

/-!
# Leaf 6: `#fibre ≤ [K(Y):K(X)]` from Zariski's main theorem
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Split.L6

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

theorem fieldDeg_congr {π π' : Y ⟶ X} (e : π = π') (h : π (genericPoint Y) = genericPoint X)
    (h' : π' (genericPoint Y) = genericPoint X) : fieldDeg π h = fieldDeg π' h' := by
  subst e; rfl

theorem ncard_fibre_le_fieldDeg_main {π : Y ⟶ X} [IsNormal X] [IsSeparated π]
    [LocallyQuasiFinite π] [QuasiCompact π] [LocallyOfFiniteType π]
    (hdom : π (genericPoint Y) = genericPoint X) (t : X) :
    (π ⁻¹' {t}).ncard ≤ fieldDeg π hdom := by
  obtain ⟨W, hW, htW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := t) trivial
  haveI : IsAffine W.toScheme := hW
  have hWne : (W : Set X).Nonempty := ⟨t, htW⟩
  haveI : Nonempty W := hWne.to_subtype
  have hηW : genericPoint X ∈ (W : Set X) :=
    (genericPoint_spec X).mem_open_set_iff W.isOpen |>.2 (by simpa using hWne)
  haveI : Nonempty (π ⁻¹ᵁ W) := ⟨⟨genericPoint Y, by simpa [hdom] using hηW⟩⟩
  let πW : (π ⁻¹ᵁ W).toScheme ⟶ W.toScheme := π ∣_ W
  haveI : QuasiCompact πW := inferInstance
  obtain ⟨T, j, π', hj, -, hπ', hfac⟩ :=
    Stacks.FiniteFactorization.exists_isOpenImmersion_isFinite_factorization πW
  obtain ⟨T₀, hT₀, j₀, π₀, hj₀, hπ₀, hfac₀⟩ := exists_integral_finite_model j π'
  haveI := hT₀
  have hηY : genericPoint Y ∈ ((π ⁻¹ᵁ W : Y.Opens) : Set Y) := by simpa [hdom] using hηW
  let Yι : (π ⁻¹ᵁ W).toScheme ⟶ Y := (π ⁻¹ᵁ W).ι
  have hηY' : Yι (genericPoint (π ⁻¹ᵁ W).toScheme) = genericPoint Y :=
    genericPoint_eq_of_isOpenImmersion Yι
  have hηW' : W.ι (genericPoint W.toScheme) = genericPoint X := genericPoint_eq_of_isOpenImmersion W.ι
  have hres : πW ≫ W.ι = Yι ≫ π := morphismRestrict_ι π W
  have hdomW : πW (genericPoint (π ⁻¹ᵁ W).toScheme) = genericPoint W.toScheme := by
    apply W.ι.isOpenEmbedding.injective
    rw [hηW']
    have := congrArg (fun f => f (genericPoint (π ⁻¹ᵁ W).toScheme)) hres
    simp only [Scheme.Hom.comp_apply] at this ⊢
    rw [this, hηY', hdom]
  have hjη : j₀ (genericPoint (π ⁻¹ᵁ W).toScheme) = genericPoint T₀ := genericPoint_eq_of_isOpenImmersion j₀
  have hdom₀ : π₀ (genericPoint T₀) = genericPoint W.toScheme := by
    rw [← hjη]
    have := congrArg (fun f => f (genericPoint (π ⁻¹ᵁ W).toScheme)) hfac₀
    simp only [Scheme.Hom.comp_apply] at this
    rw [← Scheme.Hom.comp_apply, hfac₀, ← hfac]; exact hdomW
  haveI := hπ₀
  have hfinite : (π₀ ⁻¹' {(⟨t, htW⟩ : W.toScheme)}).Finite :=
    Scheme.Hom.finite_preimage_singleton π₀ _
  have hbound := ncard_fibre_le_fieldDeg_finite π₀ hdom₀ ⟨t, htW⟩
  have hmap : (π ⁻¹' {t}).ncard ≤ (π₀ ⁻¹' {(⟨t, htW⟩ : W.toScheme)}).ncard := by
    refine Set.ncard_le_ncard_of_injOn
      (fun y => if h : y ∈ ((π ⁻¹ᵁ W : Y.Opens) : Set Y) then j₀ ⟨y, h⟩ else genericPoint T₀)
      ?_ ?_ hfinite
    · intro y hy
      have hyW : y ∈ ((π ⁻¹ᵁ W : Y.Opens) : Set Y) := by
        show π y ∈ (W : Set X)
        rw [show π y = t from hy]; exact htW
      simp only [hyW, dif_pos, Set.mem_preimage, Set.mem_singleton_iff]
      have h1 : π₀ (j₀ ⟨y, hyW⟩) = πW ⟨y, hyW⟩ :=
        congrArg (fun f => f ⟨y, hyW⟩) (hfac₀.trans hfac.symm)
      rw [h1]
      apply W.ι.isOpenEmbedding.injective
      have e := congrArg (fun f => f ⟨y, hyW⟩) hres
      exact e.trans (show π y = t from hy)
    · intro y hy y' hy' hyy
      have hyW : y ∈ ((π ⁻¹ᵁ W : Y.Opens) : Set Y) := by
        show π y ∈ (W : Set X)
        rw [show π y = t from hy]; exact htW
      have hyW' : y' ∈ ((π ⁻¹ᵁ W : Y.Opens) : Set Y) := by
        show π y' ∈ (W : Set X)
        rw [show π y' = t from hy']; exact htW
      simp only [hyW, hyW', dif_pos] at hyy
      have := j₀.isOpenEmbedding.injective hyy
      exact congrArg Subtype.val this
  have hdeg : fieldDeg π₀ hdom₀ = fieldDeg π hdom := by
    have h1 : (j₀ ≫ π₀) (genericPoint (π ⁻¹ᵁ W).toScheme) = genericPoint W.toScheme := by
      rw [Scheme.Hom.comp_apply, hjη, hdom₀]
    have hh : (πW ≫ W.ι) (genericPoint (π ⁻¹ᵁ W).toScheme) = genericPoint X := by
      rw [Scheme.Hom.comp_apply, hdomW, hηW']
    have hh' : (Yι ≫ π) (genericPoint (π ⁻¹ᵁ W).toScheme) = genericPoint X := by
      rw [← hres]; exact hh
    calc fieldDeg π₀ hdom₀ = fieldDeg (j₀ ≫ π₀) h1 :=
          (fieldDeg_comp_isOpenImmersion_left j₀ π₀ hdom₀ h1).symm
      _ = fieldDeg πW hdomW := fieldDeg_congr (hfac₀.trans hfac.symm) _ _
      _ = fieldDeg (πW ≫ W.ι) hh := (fieldDeg_comp_isOpenImmersion_right πW W.ι hdomW hh).symm
      _ = fieldDeg (Yι ≫ π) hh' := fieldDeg_congr hres _ _
      _ = fieldDeg π hdom := fieldDeg_comp_isOpenImmersion_left Yι π hdom hh'
  rw [← hdeg]
  exact hmap.trans hbound

end KLOS.Split.L6

end
