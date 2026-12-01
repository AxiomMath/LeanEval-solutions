module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Basic
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Descent

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P3a: a finite affine trivialising cover of an invertible module
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Stacks.SheafOfModules

universe u

namespace KLOS.Descent.Glue

/-- A quasi-compact scheme has a finite cover by affine opens on which an invertible module is
trivialised by a section (and by its restrictions). -/
theorem exists_finite_affine_trivialising_cover (Y : Scheme.{u}) [CompactSpace Y] (L : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    [IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L] :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → Y.Opens) (a : ∀ i, L.val.obj (op (V i))),
      (∀ i, IsAffineOpen (V i)) ∧ (⨆ i, V i) = ⊤ ∧
      ∀ i (V' : Y.Opens) (h : V' ≤ V i),
        Function.Bijective fun c : Y.presheaf.obj (op V') => c • L.val.map (homOfLE h).op (a i) := by
  have hex : ∀ y : Y, ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V) (a : L.val.obj (op V)),
      ∀ (V' : Y.Opens) (h : V' ≤ V),
        Function.Bijective fun c : Y.presheaf.obj (op V') => c • L.val.map (homOfLE h).op a := by
    intro y
    have : ∀ z : Y.toRingedSpace.carrier, IsLocalRing (TensorStalkRingedSpace.ringStalk Y.toRingedSpace z) :=
      fun z => Y.isLocalRing z
    obtain ⟨W, hyW, a, hbij⟩ := exists_bijective_smul_of_isInvertible (X := Y.toRingedSpace) L y
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ :=
      (Y.isBasis_affineOpens).exists_subset_of_mem_open hyW W.isOpen
    have hVW' : V ≤ W := hVW
    refine ⟨V, hyV, hV, L.val.map (homOfLE hVW').op a, fun V' h => ?_⟩
    have := hbij V' (h.trans hVW')
    have e : L.val.map (homOfLE h).op (L.val.map (homOfLE hVW').op a) =
        L.val.map (homOfLE (h.trans hVW')).op a := by
      rw [← L.val.map_comp_apply]
      exact L.val.congr_map_apply (Subsingleton.elim _ _) a
    rw [e]
    exact this
  choose V hyV hVaff a hbij using hex
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y : Y => ((V y : Y.Opens) : Set Y))
    (fun y => (V y).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, hyV y⟩)
  refine ⟨{y // y ∈ t}, inferInstance, fun i => V i.1, fun i => a i.1, fun i => hVaff i.1, ?_,
    fun i => hbij i.1⟩
  refine top_le_iff.1 fun y _ => ?_
  have := ht (Set.mem_univ y)
  simp only [Set.mem_iUnion] at this
  obtain ⟨z, hz, hyz⟩ := this
  exact Opens.mem_iSup.2 ⟨⟨z, hz⟩, hyz⟩

end KLOS.Descent.Glue

end
