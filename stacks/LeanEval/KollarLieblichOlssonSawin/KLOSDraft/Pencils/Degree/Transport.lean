module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Transport

set_option maxSynthPendingDepth 3

/-!
# Transport of pencil data along a homeomorphism (book §6.4, "topological" remarks)

All statements say that the purely topological notions `IsTPencilWith`, `tDeg`,
`InGeneralPosition`, compatible/complete/ample families, `interComps`, `liftDeg`, `IsSelection`
and `pDeg` are invariant under `TPencil.map φ`.  Easy nodes (each ≈ one short lemma).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X Y : Scheme.{u}} (φ : X ≃ₜ Y)

theorem codimOneEquiv_symm_image (D : Set (CodimOne X)) :
    codimOneEquiv φ.symm '' (codimOneEquiv φ '' D) = D := by
  rw [Set.image_image, codimOneEquiv_symm]; simp

theorem closure_singleton_map_deg (x : X) : closure {φ x} = φ '' closure {x} := by
  rw [← Set.image_singleton]; exact (φ.image_closure _).symm

theorem isTPencilWith_of_map {𝒟 : Set (Set (CodimOne X))} {B' : Set Y}
    (h : IsTPencilWith (TPencil.map φ 𝒟) B') : IsTPencilWith 𝒟 (φ.symm '' B') := by
  have := isTPencilWith_map φ.symm h
  rwa [TPencil.map_symm_map] at this

theorem interComps_map_aux (D : Set (CodimOne X)) (z w : X) (h : w ∈ interComps D z) :
    φ w ∈ interComps (codimOneEquiv φ '' D) (φ z) := by
  have hD : tSupp (codimOneEquiv φ '' D) = φ '' tSupp D := tSupp_image φ D
  have hA : closure {φ z} ∩ tSupp (codimOneEquiv φ '' D) = φ '' (closure {z} ∩ tSupp D) := by
    rw [hD, closure_singleton_map_deg, Set.image_inter φ.injective]
  have hA' : closure {z} ∩ tSupp D = φ.symm '' (closure {φ z} ∩ tSupp (codimOneEquiv φ '' D)) := by
    rw [hA, Set.image_image]; simp
  obtain ⟨⟨hirr, hsub⟩, hmax⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [closure_singleton_map_deg]; exact hirr.image _ φ.continuous.continuousOn
  · rw [closure_singleton_map_deg, hA]; exact Set.image_mono hsub
  · intro y ⟨hyirr, hysub⟩ hle
    have h1 : φ.symm '' y ⊆ closure {z} ∩ tSupp D := by
      rw [hA']; exact Set.image_mono hysub
    have h2 : closure {w} ⊆ φ.symm '' y := by
      rintro x hx
      refine ⟨φ x, hle ?_, by simp⟩
      rw [closure_singleton_map_deg]; exact ⟨x, hx, rfl⟩
    have h3 := hmax ⟨hyirr.image _ φ.symm.continuous.continuousOn, h1⟩ h2
    intro x hx
    have := h3 ⟨x, hx, rfl⟩
    rw [closure_singleton_map_deg]
    refine ⟨φ.symm x, this, by simp⟩

theorem height_homeo (x : X) : height (φ x) = height x := by
  have := height_orderIso (homeoOrderIso φ) x
  exact this

theorem tSupp_map (S : Set (CodimOne X)) : tSupp (codimOneEquiv φ '' S) = φ '' tSupp S := by
  exact tSupp_image φ S

theorem isTPencilWith_map_deg {𝒟 : Set (Set (CodimOne X))} {B : Set X} :
    IsTPencilWith (TPencil.map φ 𝒟) (φ '' B) ↔ IsTPencilWith 𝒟 B := by
  refine ⟨fun h => ?_, isTPencilWith_map φ⟩
  have := isTPencilWith_map φ.symm h
  rwa [TPencil.map_symm_map, Set.image_image, Set.image_congr (g := id) (by simp), Set.image_id]
    at this

theorem isTPencil_map_deg {𝒟 : Set (Set (CodimOne X))} :
    IsTPencil (TPencil.map φ 𝒟) ↔ IsTPencil 𝒟 := by
  refine ⟨fun h => ?_, isTPencil_map φ⟩
  have := isTPencil_map φ.symm h
  rwa [TPencil.map_symm_map] at this

theorem tDeg_map (𝒟 : Set (Set (CodimOne X))) (c : X) :
    tDeg (TPencil.map φ 𝒟) (φ c) = tDeg 𝒟 c := by
  unfold tDeg
  rw [TPencil.map_apply, iSup_image]
  refine iSup_congr fun D => iSup_congr fun _ => ?_
  rw [tSupp_image, ← Set.image_singleton, ← φ.image_closure, ← Set.image_inter φ.injective,
    φ.injective.encard_image, Set.finite_image_iff φ.injective.injOn]

theorem inGeneralPosition_map_deg {𝒟 : Set (Set (CodimOne X))} {B : Set X} (z : X) :
    InGeneralPosition (TPencil.map φ 𝒟) (φ '' B) (φ z) ↔ InGeneralPosition 𝒟 B z := by
  refine ⟨fun h => ?_, inGeneralPosition_map φ⟩
  have := inGeneralPosition_map φ.symm h
  rwa [TPencil.map_symm_map, Set.image_image, Set.image_congr (g := id) (by simp), Set.image_id,
    Homeomorph.symm_apply_apply] at this

theorem isCompatibleFamily_map {P : Set (Set (Set (CodimOne X)))} (h : IsCompatibleFamily P) :
    IsCompatibleFamily (TPencil.map φ '' P) := by
  rintro _ ⟨𝒟₁, h1, rfl⟩ _ ⟨𝒟₂, h2, rfl⟩
  obtain ⟨a, b, ha, hb, hab⟩ := h 𝒟₁ h1 𝒟₂ h2
  refine ⟨a, b, ha, hb, fun c hc B B' hB hB' hdisj => ?_⟩
  have hc' : IsCurvePt (φ.symm c) := by
    unfold IsCurvePt at *
    rw [height_homeo φ.symm]; exact hc
  have hd : Disjoint (closure {φ.symm c}) (φ.symm '' B ∪ φ.symm '' B') := by
    rw [closure_singleton_map_deg φ.symm, ← Set.image_union, Set.disjoint_image_iff φ.symm.injective]
    exact hdisj
  have := hab (φ.symm c) hc' _ _ (isTPencilWith_of_map φ hB) (isTPencilWith_of_map φ hB') hd
  have e1 := tDeg_map φ 𝒟₁ (φ.symm c)
  have e2 := tDeg_map φ 𝒟₂ (φ.symm c)
  simp only [Homeomorph.apply_symm_apply] at e1 e2
  rw [e1, e2]; exact this

theorem isCompleteFamily_map {P : Set (Set (Set (CodimOne X)))} (h : IsCompleteFamily P) :
    IsCompleteFamily (TPencil.map φ '' P) := by
  intro Z'
  obtain ⟨𝒟, hP, B, hB, hGP⟩ := h (Z'.image φ.symm)
  refine ⟨_, ⟨𝒟, hP, rfl⟩, φ '' B, isTPencilWith_map φ hB, fun z' hz' => ?_⟩
  have := inGeneralPosition_map φ (hGP (φ.symm z') (Finset.mem_image_of_mem _ hz'))
  simpa using this

theorem isAmpleFamily_map {P : Set (Set (Set (CodimOne X)))} (h : IsAmpleFamily P) :
    IsAmpleFamily (TPencil.map φ '' P) := by
  intro p q hp hq hne
  have hp' : IsClosed ({φ.symm p} : Set X) := by simpa using φ.symm.isClosedMap _ hp
  have hq' : IsClosed ({φ.symm q} : Set X) := by simpa using φ.symm.isClosedMap _ hq
  obtain ⟨𝒟, hP, B, hB, hpB, hqB⟩ := h _ _ hp' hq' (fun e => hne (φ.symm.injective e))
  refine ⟨_, ⟨𝒟, hP, rfl⟩, φ '' B, isTPencilWith_map φ hB, ⟨_, hpB, by simp⟩, ?_⟩
  rintro ⟨b, hb, hbq⟩
  have : b = φ.symm q := by rw [← hbq]; simp
  exact hqB (this ▸ hb)

theorem interComps_map (D : Set (CodimOne X)) (z : X) :
    interComps (codimOneEquiv φ '' D) (φ z) = φ '' interComps D z := by
  ext w'
  constructor
  · intro hw
    have := interComps_map_aux φ.symm _ (φ z) w' hw
    rw [codimOneEquiv_symm_image, Homeomorph.symm_apply_apply] at this
    exact ⟨_, this, by simp⟩
  · rintro ⟨w, hw, rfl⟩
    exact interComps_map_aux φ D z w hw

theorem liftDeg_map (𝒟 : Set (Set (CodimOne X))) (g : X → ℝ) (z : X) :
    liftDeg (TPencil.map φ 𝒟) (g ∘ φ.symm) (φ z) = liftDeg 𝒟 g z := by
  unfold liftDeg
  have hinj : Function.Injective (fun S : Set (CodimOne X) => codimOneEquiv φ '' S) :=
    Set.image_injective.2 (codimOneEquiv φ).injective
  have key := genmin_comp (OrderIso.refl EReal) (ι := 𝒟) (κ := TPencil.map φ 𝒟)
    (fun D : 𝒟 => ∑ᶠ w ∈ interComps D.1 z, g w)
    (fun D' : TPencil.map φ 𝒟 => ∑ᶠ w ∈ interComps D'.1 (φ z), (g ∘ φ.symm) w)
    (Equiv.Set.image (fun S : Set (CodimOne X) => codimOneEquiv φ '' S) 𝒟 hinj :
      𝒟 ≃ TPencil.map φ 𝒟) (by
      intro D
      simp only [OrderIso.refl_apply, EReal.coe_eq_coe_iff]
      show _ = ∑ᶠ w ∈ interComps (codimOneEquiv φ '' D.1) (φ z), (g ∘ φ.symm) w
      rw [interComps_map, finsum_mem_image φ.injective.injOn]
      simp)
  rw [key]; rfl

/-- Transport of a selection of pencils. -/
def selMap (σ : Finset X → Set (Set (CodimOne X))) : Finset Y → Set (Set (CodimOne Y)) :=
  fun Z' => TPencil.map φ (σ (Z'.image φ.symm))

theorem isSelection_map {P : Set (Set (Set (CodimOne X)))} {E : Finset X}
    {σ : Finset X → Set (Set (CodimOne X))} (h : IsSelection P E σ) :
    IsSelection (TPencil.map φ '' P) (E.image φ) (selMap φ σ) := by
  intro Z'
  obtain ⟨hP, B, hB, hGP⟩ := h (Z'.image φ.symm)
  refine ⟨⟨_, hP, rfl⟩, φ '' B, isTPencilWith_map φ hB, fun z' hz' => ?_⟩
  have hz : φ.symm z' ∈ Z'.image φ.symm ∪ E := by
    rcases Finset.mem_union.1 hz' with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h1)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h1
      rw [Homeomorph.symm_apply_apply]; exact Finset.mem_union_right _ he
  have := inGeneralPosition_map φ (hGP _ hz)
  rw [Homeomorph.apply_symm_apply] at this
  exact this

theorem pDeg_map (σ : Finset X → Set (Set (CodimOne X))) (N : ℕ → X) (r : ℕ) (z : X) :
    pDeg (selMap φ σ) (fun r => φ (N r)) r (φ z) = pDeg σ N r z := by
  induction r using Nat.strong_induction_on generalizing z with
  | _ r ih =>
    match r, ih with
    | 0, _ => simp [pDeg]
    | 1, _ =>
      have hs : (Finset.image φ.symm {φ z, φ (N 1)}) = {z, N 1} := by
        simp [Finset.image_insert]
      simp only [pDeg, selMap, hs]
      rw [tDeg_map, tDeg_map]
    | r + 2, ih =>
      have hs : (Finset.image φ.symm {φ z, φ (N (r + 2))}) = {z, N (r + 2)} := by
        simp [Finset.image_insert]
      have hg : pDeg (selMap φ σ) (fun r => φ (N r)) (r + 1) = pDeg σ N (r + 1) ∘ φ.symm := by
        funext y
        have := ih (r + 1) (by omega) (φ.symm y)
        simpa using this
      simp only [pDeg, selMap, hs]
      rw [hg, liftDeg_map, liftDeg_map]

end KLOS

end
