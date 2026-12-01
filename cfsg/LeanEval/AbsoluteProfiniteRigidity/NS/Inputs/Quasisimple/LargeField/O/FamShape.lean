module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.StdUnif

/-!
# Block-monomial similarities have the `ShapeOK` shape (node `om_lf_famshape`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open NikolovSegal.Quasisimple.LargeField.AutForm

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}

theorem oSimMat_entry (f : OI m κ ≃ Fin d) (g : coordinateSemilinearGroup d K) (p q : OI m κ) :
    ((oSimMat f g : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) p q =
      (g.left : Matrix (Fin d) (Fin d) K) (f p) (f q) := by
  unfold oSimMat
  rw [reindexMatrixEquiv_symm_val]
  simp [Matrix.reindex_apply]

/-- Hyperbolic indices of `Fin n ⊕ Fin n ⊕ κ'`. -/
@[expose] def xyzHyp (n : ℕ) (κ' : Type) : (Fin n ⊕ Fin n ⊕ κ') → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr _) => False

theorem shapeOK_xyz {n : ℕ} {κ' : Type} [Fintype κ'] [DecidableEq κ'] {d : ℕ}
    (eI : (Fin n ⊕ Fin n ⊕ κ') ≃ Fin d) (g : coordinateSemilinearGroup d K)
    (hmono : IsBlockMonomial eI (xyzHyp n κ') {1} g) :
    ShapeOK (oSimMat ((obr_eXYZ n κ').symm.trans eI) g) := by
  obtain ⟨π, hπ, h⟩ := hmono
  rw [Set.mem_singleton_iff] at hπ
  subst hπ
  have key : ∀ p q : OI n κ', ((oSimMat ((obr_eXYZ n κ').symm.trans eI) g : GL (OI n κ') K) :
      Matrix (OI n κ') (OI n κ') K) p q ≠ 0 →
      ((xyzHyp n κ' ((obr_eXYZ n κ').symm p) ∧ (obr_eXYZ n κ').symm q = (obr_eXYZ n κ').symm p) ∨
       (¬ xyzHyp n κ' ((obr_eXYZ n κ').symm p) ∧ ¬ xyzHyp n κ' ((obr_eXYZ n κ').symm q))) := by
    intro p q hne
    rw [oSimMat_entry] at hne
    exact h _ _ (by simpa using hne)
  refine ⟨fun i q hne => ?_, fun i q hne => ?_, fun k q hne => ?_⟩
  · rcases key _ _ hne with ⟨-, hq⟩ | ⟨hh, -⟩
    · exact (obr_eXYZ n κ').symm.injective (by simpa using hq)
    · exact absurd trivial (by simpa [obr_eXYZ, xyzHyp] using hh)
  · rcases key _ _ hne with ⟨-, hq⟩ | ⟨hh, -⟩
    · exact (obr_eXYZ n κ').symm.injective (by simpa using hq)
    · exact absurd trivial (by simpa [obr_eXYZ, xyzHyp] using hh)
  · rcases key _ _ hne with ⟨hh, -⟩ | ⟨-, hq⟩
    · simp [obr_eXYZ, xyzHyp] at hh
    · rcases q with (i | l) | i
      · simp [obr_eXYZ, xyzHyp] at hq
      · exact ⟨l, rfl⟩
      · simp [obr_eXYZ, xyzHyp] at hq

theorem shapeOK_plus {m : ℕ} {d : ℕ} (eI : (Fin (m + 1) ⊕ Fin (m + 1)) ≃ Fin d)
    (g : coordinateSemilinearGroup d K) (i₀ : Fin (m + 1)) (hi₀ : i₀.val = m)
    (hmono : IsBlockMonomial eI (fun _ => True)
      {1, Equiv.swap (Sum.inl i₀) (Sum.inr i₀)} g) :
    ShapeOK (κ := Fin 2) (oSimMat ((obr_ePlus m).symm.trans eI) g) := by
  obtain rfl : i₀ = Fin.last m := Fin.ext hi₀
  obtain ⟨π, hπ, h⟩ := hmono
  have key : ∀ p q : OI m (Fin 2), ((oSimMat ((obr_ePlus m).symm.trans eI) g : GL (OI m (Fin 2)) K) :
      Matrix (OI m (Fin 2)) (OI m (Fin 2)) K) p q ≠ 0 →
      (obr_ePlus m).symm q = π ((obr_ePlus m).symm p) := by
    intro p q hne
    rw [oSimMat_entry] at hne
    rcases h _ _ (by simpa using hne) with ⟨-, hq⟩ | ⟨hh, -⟩
    · exact hq
    · exact absurd trivial hh
  have hfix : ∀ a : Fin (m + 1) ⊕ Fin (m + 1), a ≠ Sum.inl (Fin.last m) → a ≠ Sum.inr (Fin.last m) →
      π a = a := by
    intro a h1 h2
    rcases hπ with rfl | rfl
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hlast : ∀ a : Fin (m + 1) ⊕ Fin (m + 1), (a = Sum.inl (Fin.last m) ∨ a = Sum.inr (Fin.last m)) →
      (π a = Sum.inl (Fin.last m) ∨ π a = Sum.inr (Fin.last m)) := by
    intro a ha
    rcases hπ with rfl | rfl
    · exact ha
    · rcases ha with rfl | rfl <;> simp
  refine ⟨fun i q hne => ?_, fun i q hne => ?_, fun k q hne => ?_⟩
  · have := key _ _ hne
    rw [hfix] at this
    · exact (obr_ePlus m).symm.injective this
    · simp [obr_ePlus]
    · simp [obr_ePlus]
  · have := key _ _ hne
    rw [hfix] at this
    · exact (obr_ePlus m).symm.injective this
    · simp [obr_ePlus]
    · simp [obr_ePlus]
  · have := key _ _ hne
    have hk : (obr_ePlus m).symm (Sum.inl (Sum.inr k)) = Sum.inl (Fin.last m) ∨
        (obr_ePlus m).symm (Sum.inl (Sum.inr k)) = Sum.inr (Fin.last m) := by
      fin_cases k <;> simp [obr_ePlus]
    have hq := hlast _ hk
    rw [← this] at hq
    have e1 : (obr_ePlus m) (Sum.inl (Fin.last m)) = Sum.inl (Sum.inr 0) := by simp [obr_ePlus]
    have e2 : (obr_ePlus m) (Sum.inr (Fin.last m)) = Sum.inl (Sum.inr 1) := by simp [obr_ePlus]
    rcases hq with hq | hq
    · exact ⟨0, by rw [← e1, ← hq]; simp⟩
    · exact ⟨1, by rw [← e2, ← hq]; simp⟩

end NikolovSegal.Quasisimple.LargeField.O
