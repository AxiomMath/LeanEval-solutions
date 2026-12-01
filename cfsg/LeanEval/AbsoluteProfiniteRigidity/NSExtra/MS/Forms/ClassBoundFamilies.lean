module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.ClassBound
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.ClassBoundSmall
public import CFSG.Adapters.TauCetiLieModels
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.Families

/-!
# Forms families: `Classical/Families.lean` leaves

`BLUEPRINT-MSForms.md` §5.  Final wiring of the APR forms overlay.  This file combines the large-rank
bound `classBoundT_stated_large` (`ClassBound.lean`; natural schemes plus minimal index bounds) and the
small-rank bound `classBoundT_stated_small` (`ClassBoundSmall.lean`; bounded-dimension engine) into
`classBoundT_stated_forms`, a uniform `ClassBoundT` for all stated classical models
(`PSU`, `PSp`, `PΩ` odd / plus / minus).  Via the corpus Lie models (`CFSG.Models.lieModel_*`,
`CFSG/Adapters/TauCetiLieModels.lean`) it then proves statements
`MS.classBoundT_twistedA`, `_typeB`, `_typeC`, `_typeD`, `_twistedD` and the entry point
`classBoundT_lie_classical'` used by `MS/Assembly.lean`.
This is the class bound of Mann–Shalev / Nikolov–Segal (Ann. Math. 165 (2007), arXiv 1102.3037) for the
classical families.  The file contains no `sorry`; its dependencies on unproved results are inherited
from vendored leaves (see the status table of the blueprint).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open CFSG.Open CFSG.Models TauCeti

universe u

/-- A positive-rank `LieModel` is a `StatedClassicalModel`. -/
theorem statedClassicalModel_of_lieModel_forms {G : Type} [Group G] {t : StatedLieTag}
    {n p f : ℕ} (h : LieModel G t n p f) (hn : 0 < n) : StatedClassicalModel G t n p f := by
  rcases h with ⟨_, h | ⟨rfl, _⟩⟩
  · exact h
  · exact absurd hn (lt_irrefl 0)

/-- All forms families. -/
theorem classBoundT_stated_forms (hCFSG : TauCeti.ClassificationStatement.{u}) : ∃ C : ℕ,
    ∀ (G : Type) [Group G] (t : StatedLieTag) (n p f : ℕ), StatedClassicalModel G t n p f →
      (t = .PSU ∨ t = .PSp ∨ t = .POmegaOdd ∨ t = .POmegaPlus ∨ t = .POmegaMinus) →
      ClassBoundT C (ULift.{u} G) := by
  obtain ⟨C1, h1⟩ := classBoundT_stated_large hCFSG
  obtain ⟨C2, h2⟩ := classBoundT_stated_small hCFSG
  refine ⟨max C1 C2, fun G _ t n p f hm ht => ?_⟩
  by_cases hn : n ≤ 4
  · exact (h2 G t n p f hm ht hn).mono (le_max_right _ _)
  · have hn5 : 5 ≤ n := by omega
    refine (h1 G t n p f hm ?_).mono (le_max_left _ _)
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, hn5⟩
    · exact .inr (.inl ⟨rfl, by omega⟩)
    · exact .inr (.inr (.inl ⟨rfl, by omega⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl, hn5⟩)))
    · exact .inr (.inr (.inr (.inr ⟨rfl, by omega⟩)))

/-- `MS.classBoundT_twistedA`. -/
theorem classBoundT_twistedA_forms (hCFSG : TauCeti.ClassificationStatement.{u}) : ∃ C₀ : ℕ,
    ∀ d : ValidLieTypeIndex, (∃ r q, d.1 = .twistedA r q) → ClassBoundT C₀ (ULift.{u} d.Group) := by
  obtain ⟨C, h⟩ := classBoundT_stated_forms hCFSG
  refine ⟨C, fun d ⟨r, q, hd⟩ => ?_⟩
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hr := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  have e : ValidLieTypeIndex.Group ⟨_, hv⟩ ≃* ValidLieTypeIndex.Group ⟨_, hv⟩ := MulEquiv.refl _
  exact h _ .PSU _ _ _ (statedClassicalModel_of_lieModel_forms (lieModel_twistedA r q hv e) (by simp at hr; omega)) (by simp)

/-- `MS.classBoundT_typeB`. -/
theorem classBoundT_typeB_forms (hCFSG : TauCeti.ClassificationStatement.{u}) : ∃ C₀ : ℕ,
    ∀ d : ValidLieTypeIndex, (∃ r q, d.1 = .B r q) → ClassBoundT C₀ (ULift.{u} d.Group) := by
  obtain ⟨C, h⟩ := classBoundT_stated_forms hCFSG
  refine ⟨C, fun d ⟨r, q, hd⟩ => ?_⟩
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hr := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  have e : ValidLieTypeIndex.Group ⟨_, hv⟩ ≃* ValidLieTypeIndex.Group ⟨_, hv⟩ := MulEquiv.refl _
  rcases lieModel_B r q hv e with m | m
  · exact h _ .PSp _ _ _ (statedClassicalModel_of_lieModel_forms m (by simp at hr; omega)) (by simp)
  · exact h _ .POmegaOdd _ _ _ (statedClassicalModel_of_lieModel_forms m (by simp at hr; omega)) (by simp)

/-- `MS.classBoundT_typeC`. -/
theorem classBoundT_typeC_forms (hCFSG : TauCeti.ClassificationStatement.{u}) : ∃ C₀ : ℕ,
    ∀ d : ValidLieTypeIndex, (∃ r q, d.1 = .C r q) → ClassBoundT C₀ (ULift.{u} d.Group) := by
  obtain ⟨C, h⟩ := classBoundT_stated_forms hCFSG
  refine ⟨C, fun d ⟨r, q, hd⟩ => ?_⟩
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hr := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  have e : ValidLieTypeIndex.Group ⟨_, hv⟩ ≃* ValidLieTypeIndex.Group ⟨_, hv⟩ := MulEquiv.refl _
  exact h _ .PSp _ _ _ (statedClassicalModel_of_lieModel_forms (lieModel_C r q hv e) (by simp at hr; omega)) (by simp)

/-- `MS.classBoundT_typeD`. -/
theorem classBoundT_typeD_forms (hCFSG : TauCeti.ClassificationStatement.{u}) : ∃ C₀ : ℕ,
    ∀ d : ValidLieTypeIndex, (∃ r q, d.1 = .D r q) → ClassBoundT C₀ (ULift.{u} d.Group) := by
  obtain ⟨C, h⟩ := classBoundT_stated_forms hCFSG
  refine ⟨C, fun d ⟨r, q, hd⟩ => ?_⟩
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hr := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  have e : ValidLieTypeIndex.Group ⟨_, hv⟩ ≃* ValidLieTypeIndex.Group ⟨_, hv⟩ := MulEquiv.refl _
  exact h _ .POmegaPlus _ _ _ (statedClassicalModel_of_lieModel_forms (lieModel_D r q hv e) (by simp at hr; omega)) (by simp)

/-- `MS.classBoundT_twistedD`. -/
theorem classBoundT_twistedD_forms (hCFSG : TauCeti.ClassificationStatement.{u}) : ∃ C₀ : ℕ,
    ∀ d : ValidLieTypeIndex, (∃ r q, d.1 = .twistedD r q) → ClassBoundT C₀ (ULift.{u} d.Group) := by
  obtain ⟨C, h⟩ := classBoundT_stated_forms hCFSG
  refine ⟨C, fun d ⟨r, q, hd⟩ => ?_⟩
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hr := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  have e : ValidLieTypeIndex.Group ⟨_, hv⟩ ≃* ValidLieTypeIndex.Group ⟨_, hv⟩ := MulEquiv.refl _
  exact h _ .POmegaMinus _ _ _ (statedClassicalModel_of_lieModel_forms (lieModel_twistedD r q hv e) (by simp at hr; omega)) (by simp)

/-- `MS.classBoundT_lie_classical` with the forms families from this overlay (type `A`
from `classBoundT_typeA`). -/
theorem classBoundT_lie_classical' (hCFSG : TauCeti.ClassificationStatement.{u}) :
    ∃ C₀ : ℕ, ∀ d : ValidLieTypeIndex, NikolovSegal.MS.LieClassical d →
      ClassBoundT C₀ (ULift.{u} d.Group) := by
  obtain ⟨C1, h1⟩ := NikolovSegal.MS.classBoundT_typeA hCFSG
  obtain ⟨C2, h2⟩ := classBoundT_twistedA_forms hCFSG
  obtain ⟨C3, h3⟩ := classBoundT_typeB_forms hCFSG
  obtain ⟨C4, h4⟩ := classBoundT_typeC_forms hCFSG
  obtain ⟨C5, h5⟩ := classBoundT_typeD_forms hCFSG
  obtain ⟨C6, h6⟩ := classBoundT_twistedD_forms hCFSG
  refine ⟨max C1 (max C2 (max C3 (max C4 (max C5 C6)))), fun d hd => ?_⟩
  obtain ⟨d, hv⟩ := d
  cases d with
  | A r q => exact (h1 ⟨_, hv⟩ ⟨r, q, rfl⟩).mono (by omega)
  | twistedA r q => exact (h2 ⟨_, hv⟩ ⟨r, q, rfl⟩).mono (by omega)
  | B r q => exact (h3 ⟨_, hv⟩ ⟨r, q, rfl⟩).mono (by omega)
  | C r q => exact (h4 ⟨_, hv⟩ ⟨r, q, rfl⟩).mono (by omega)
  | D r q => exact (h5 ⟨_, hv⟩ ⟨r, q, rfl⟩).mono (by omega)
  | twistedD r q => exact (h6 ⟨_, hv⟩ ⟨r, q, rfl⟩).mono (by omega)
  | _ => exact absurd hd (by simp [NikolovSegal.MS.LieClassical])

end NikolovSegal.MS.Forms
