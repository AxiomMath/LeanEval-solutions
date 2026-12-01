module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedPiecesDefs
public import StacksFrontier.AlgebraicGeometry.Variety.Geometric.ReducedTFAE
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.PerfectClosure

set_option maxSynthPendingDepth 3

/-!
# Pieces P1–P3: the affine cover, finite type, geometric reducedness
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.ProjectiveFromSections

universe u

namespace KLOS

variable {k : Type u} [Field k] {N : ℕ} {Z : Scheme.{u}} {L : Z.Modules}

variable [Stacks.Ample.IsInvertibleModule Z L]

/-- **P1.** Finitely many affine opens `V a ≤ nvCover s (j a)` cover `Z`. -/
theorem exists_piece_cover (f : Z ⟶ Spec (.of k)) [QuasiCompact f]
    (s : Fin (N + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s) :
    ∃ (𝒜 : Type u) (_ : Finite 𝒜) (V : 𝒜 → Z.Opens) (j : 𝒜 → Fin (N + 1)),
      (∀ a, V a ≤ nvCover s (j a)) ∧ (∀ a, IsAffineOpen (V a)) ∧ ⨆ a, V a = ⊤ := by
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace f
  have hx : ∀ x : Z, ∃ (i : Fin (N + 1)) (U : Z.Opens), IsAffineOpen U ∧ x ∈ U ∧
      U ≤ nvCover s i := by
    intro x
    obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks s hs x
    obtain ⟨U, hUa, hxU, hUle⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens) hi
    exact ⟨i, U, hUa, hxU, hUle⟩
  choose i U hU hxU hUle using hx
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set Z))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  refine ⟨t, inferInstance, fun a => U a, fun a => i a, fun a => hUle a, fun a => hU a, ?_⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxy⟩

/-- **P2.** The coordinate ring of an affine open is of finite type over `k`. -/
theorem piece_finiteType (f : Z ⟶ Spec (.of k)) [LocallyOfFiniteType f] (V : Z.Opens)
    (hV : IsAffineOpen V) : Algebra.FiniteType k (PieceRing f V) := by
  have h := HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ (by simp)
  have h' : RingHom.FiniteType ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V (by simp)).hom := by
    rw [CommRingCat.hom_comp]
    exact h.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  exact h' 

/-- **P3.** The coordinate ring of an affine open is geometrically reduced over `k`. -/
theorem piece_geometricallyReduced (f : Z ⟶ Spec (.of k)) [GeometricallyReduced f] (V : Z.Opens)
    (hV : IsAffineOpen V) : Algebra.IsGeometricallyReduced k (PieceRing f V) := by
  obtain ⟨p, hp⟩ := ExpChar.exists k
  let K := AlgebraicClosure k
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have : PerfectRing K p := PerfectRing.ofSurjective K p fun x =>
    ⟨_, (IsAlgClosed.exists_pow_nat_eq x (expChar_pos K p)).choose_spec⟩
  have : ExpChar (perfectClosure k K) p := inferInstance
  have : PerfectRing (perfectClosure k K) p := inferInstance
  have : IsPerfectClosure (algebraMap k (perfectClosure k K)) p := inferInstance
  have T := geometricallyReduced_tfae k p f (perfectClosure k K) K
  dsimp only at T
  have h17 := T.out 1 7
  have h := h17.mp ‹GeometricallyReduced f› ⟨V, hV⟩
  exact h

end KLOS

end
