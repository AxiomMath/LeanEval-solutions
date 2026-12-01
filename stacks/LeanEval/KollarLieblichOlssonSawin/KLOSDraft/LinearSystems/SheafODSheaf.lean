module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODDef

set_option maxSynthPendingDepth 3

/-!
# `𝒪(D)` as an `𝒪_X`-module
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (D : Div X)

open Classical in
/-- Restriction `𝒪(D)(U) → 𝒪(D)(V)`: the identity on `K(X)` (and `0` on the empty open). -/
def odRes {U V : X.Opens} (h : V ≤ U) (g : odGroup D U) : odGroup D V :=
  if hV : (V : Set X).Nonempty then ⟨g.1, ODCond.mono h hV g.2⟩ else 0

theorem odRes_val_of_nonempty {U V : X.Opens} (h : V ≤ U) (hV : (V : Set X).Nonempty)
    (g : odGroup D U) : (odRes D h g).1 = g.1 := by
  unfold odRes; rw [dif_pos hV]

theorem odRes_of_empty {U V : X.Opens} (h : V ≤ U) (hV : ¬ (V : Set X).Nonempty)
    (g : odGroup D U) : odRes D h g = 0 := by
  unfold odRes; rw [dif_neg hV]

open Classical in
theorem odRes_val {U V : X.Opens} (h : V ≤ U) (g : odGroup D U) :
    (odRes D h g).1 = if (V : Set X).Nonempty then g.1 else 0 := by
  by_cases hV : (V : Set X).Nonempty
  · rw [if_pos hV, odRes_val_of_nonempty D h hV]
  · rw [if_neg hV, odRes_of_empty D h hV]; rfl

/-- Restriction as an additive map. -/
def odResHom {U V : X.Opens} (h : V ≤ U) : odGroup D U →+ odGroup D V where
  toFun := odRes D h
  map_zero' := by
    apply Subtype.ext; rw [odRes_val]; split_ifs <;> rfl
  map_add' g g' := by
    apply Subtype.ext
    simp only [odRes_val, AddSubgroup.coe_add]
    split_ifs <;> simp

theorem odRes_self {U : X.Opens} (g : odGroup D U) : odRes D le_rfl g = g := by
  apply Subtype.ext
  rw [odRes_val]
  split_ifs with h
  · rfl
  · exact (odGroup_eq_zero_of_isEmpty D (fun ⟨x⟩ => h ⟨x.1, x.2⟩) g).symm

theorem odRes_trans {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (g : odGroup D U) :
    odRes D h' (odRes D h g) = odRes D (h'.trans h) g := by
  apply Subtype.ext
  simp only [odRes_val]
  by_cases hW : (W : Set X).Nonempty
  · have hV : (V : Set X).Nonempty := hW.mono h'
    rw [if_pos hW, if_pos hV, if_pos hW]
  · rw [if_neg hW, if_neg hW]

/-- The underlying presheaf of abelian groups of `𝒪(D)`. -/
def odPresheaf : TopCat.Presheaf Ab X where
  obj U := AddCommGrpCat.of (odGroup D U.unop)
  map {U V} f := AddCommGrpCat.ofHom (odResHom D (leOfHom f.unop))
  map_id U := by
    ext g
    exact congrArg Subtype.val (odRes_self D g)
  map_comp {U V W} f g := by
    ext x
    exact congrArg Subtype.val (odRes_trans D (leOfHom f.unop) (leOfHom g.unop) x).symm

theorem genericPoint_mem_of_nonempty (W : X.Opens) (hW : (W : Set X).Nonempty) :
    genericPoint X ∈ W :=
  ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using hW)

theorem odPresheaf_isSheaf : (odPresheaf D).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcompat
  change ∀ i, odGroup D (U i) at sf
  by_cases hex : ∃ i, (U i : Set X).Nonempty
  swap
  · have hemp : ∀ i, ¬ (U i : Set X).Nonempty := fun i h => hex ⟨i, h⟩
    have hs : ∀ i, (sf i).1 = 0 := fun i =>
      odGroup_eq_zero_of_isEmpty D (fun ⟨x⟩ => hemp i ⟨x.1, x.2⟩) (sf i)
    have hemp' : ¬ ((iSup U : X.Opens) : Set X).Nonempty := by
      rintro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact hemp i ⟨x, hi⟩
    refine ⟨0, fun i => ?_, fun s' _ => ?_⟩
    · apply Subtype.ext
      change (odRes D (le_iSup U i) (0 : odGroup D (iSup U))).1 = _
      rw [odRes_val, if_neg (hemp i)]
      exact (hs i).symm
    · apply Subtype.ext
      exact odGroup_eq_zero_of_isEmpty D (fun ⟨x⟩ => hemp' ⟨x.1, x.2⟩) s'
  obtain ⟨i₀, hi₀⟩ := hex
  have hval : ∀ i, (U i : Set X).Nonempty → (sf i).1 = (sf i₀).1 := by
    intro i hi
    have hne : ((U i ⊓ U i₀ : X.Opens) : Set X).Nonempty :=
      ⟨genericPoint X, genericPoint_mem_of_nonempty _ hi, genericPoint_mem_of_nonempty _ hi₀⟩
    have := congrArg Subtype.val (hcompat i i₀)
    change (odRes D inf_le_left (sf i)).1 = (odRes D inf_le_right (sf i₀)).1 at this
    rwa [odRes_val_of_nonempty D inf_le_left hne, odRes_val_of_nonempty D inf_le_right hne] at this
  have hcond : ODCond D (iSup U) (sf i₀).1 := by
    by_cases h0 : (sf i₀).1 = 0
    · exact Or.inl h0
    refine Or.inr ⟨?_, fun Z hZ => ?_⟩
    · obtain ⟨x, hx⟩ := hi₀
      exact ⟨x, TopologicalSpace.Opens.mem_iSup.mpr ⟨i₀, hx⟩⟩
    · obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hZ
      have := (sf i).2
      rw [hval i ⟨_, hi⟩] at this
      exact (this.resolve_left h0).2 Z hi
  refine ⟨⟨(sf i₀).1, hcond⟩, fun i => ?_, fun s' hs' => ?_⟩
  · apply Subtype.ext
    by_cases hi : (U i : Set X).Nonempty
    · exact (odRes_val_of_nonempty D (le_iSup U i) hi _).trans (hval i hi).symm
    · exact (odRes_val D (le_iSup U i) _).trans (by
        rw [if_neg hi]
        exact (odGroup_eq_zero_of_isEmpty D (fun ⟨x⟩ => hi ⟨x.1, x.2⟩) (sf i)).symm)
  · apply Subtype.ext
    have := congrArg Subtype.val (hs' i₀)
    change (odRes D (le_iSup U i₀) (s' : odGroup D (iSup U))).1 = _ at this
    exact (odRes_val_of_nonempty D (le_iSup U i₀) hi₀ _).symm.trans this

end KLOS

end
