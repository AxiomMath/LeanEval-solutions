module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilDiag

set_option maxSynthPendingDepth 3

/-!
# Weil's extension theorem: the bridge between extension of `Φ₀` and the local subring

General (abstract) form of (D3): `T` integral over `S`, `Y/S` separated and locally of finite
presentation, `Φ₀ : T₀ ⟶ Y` an `S`-morphism from a nonempty open of `T`, `V ⊆ Y` an affine open
containing the image of one point of `T₀`.  The generic point map of `Φ₀` factors through `V`
giving a ring map `ρ : Γ(Y, V) ⟶ K(T)`, and `Φ₀` extends over a neighbourhood of `w` iff
`ρ(Γ(Y,V)) ⊆ 𝒪_{T,w}`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace KLOS.AV

variable {S T Y : Scheme.{u}} (pT : T ⟶ S) (pY : Y ⟶ S) [IsIntegral T]
  (T₀ : T.Opens) (hT₀ : (T₀ : Set T).Nonempty) (Φ₀ : (T₀ : Scheme.{u}) ⟶ Y)

theorem fromSpecStalkOfMem_specializes {v : T} (hv : v ∈ T₀) (p : Spec (T.presheaf.stalk v)) :
    T₀.fromSpecStalkOfMem v hv p ⤳ ⟨v, hv⟩ := by
  have h : T.fromSpecStalk v p ⤳ v := by
    have : T.fromSpecStalk v p ∈ Set.range (T.fromSpecStalk v) := ⟨p, rfl⟩
    rw [Scheme.range_fromSpecStalk] at this
    exact this
  have e : T₀.ι (T₀.fromSpecStalkOfMem v hv p) = T.fromSpecStalk v p := by
    rw [← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι]
  refine (T₀.ι.isOpenEmbedding.isInducing.specializes_iff).mp ?_
  rw [e]
  exact h

theorem genMap_mem {V : Y.Opens} (hV₀ : ∃ (v : T) (hv : v ∈ T₀), Φ₀ ⟨v, hv⟩ ∈ V)
    (p : Spec (T.presheaf.stalk (genericPoint T))) : genMap T₀ hT₀ Φ₀ p ∈ V := by
  obtain ⟨v, hv, hΦ⟩ := hV₀
  have hη := weil_genericPoint_mem T₀ hT₀
  have h1 : T₀.fromSpecStalkOfMem (genericPoint T) hη p ⤳ ⟨genericPoint T, hη⟩ :=
    fromSpecStalkOfMem_specializes T₀ hη p
  have h2 : (⟨genericPoint T, hη⟩ : T₀) ⤳ ⟨v, hv⟩ := by
    refine (T₀.ι.isOpenEmbedding.isInducing.specializes_iff).mp ?_
    exact (genericPoint_spec T).specializes trivial
  have h3 := (h1.trans h2).map Φ₀.continuous
  exact h3.mem_open V.2 hΦ

variable {V : Y.Opens} (hV : IsAffineOpen V)

theorem genMap_eq_specMap_comp (v : T) (hv : v ∈ T₀) :
    genMap T₀ hT₀ Φ₀ =
      Spec.map (T.presheaf.stalkSpecializes (genericPoint_specializes v)) ≫
        (T₀.fromSpecStalkOfMem v hv ≫ Φ₀) := by
  have hη := weil_genericPoint_mem T₀ hT₀
  have : T₀.fromSpecStalkOfMem (genericPoint T) hη =
      Spec.map (T.presheaf.stalkSpecializes (genericPoint_specializes v)) ≫
        T₀.fromSpecStalkOfMem v hv := by
    rw [← cancel_mono T₀.ι]
    simp [Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  rw [genMap, this, Category.assoc]

/-- (D3a) If `Φ₀` is defined at `v` with value in `V`, then the generic ring map lands in the
local subring at `v`. -/
theorem bridge_mem_localSubring
    {ρ : Γ(Y, V) ⟶ T.presheaf.stalk (genericPoint T)}
    (hρ : genMap T₀ hT₀ Φ₀ = Spec.map ρ ≫ hV.fromSpec)
    (v : T) (hv : v ∈ T₀) (hΦ : Φ₀ ⟨v, hv⟩ ∈ V) (r : Γ(Y, V)) :
    ρ r ∈ localSubring T v := by
  have hmem : ∀ p, (T₀.fromSpecStalkOfMem v hv ≫ Φ₀) p ∈ V := fun p => by
    have h1 := (fromSpecStalkOfMem_specializes T₀ hv p).map Φ₀.continuous
    exact h1.mem_open V.2 hΦ
  obtain ⟨τ, hτ⟩ := exists_spec_lift hV (T₀.fromSpecStalkOfMem v hv ≫ Φ₀) hmem
  have h2 := genMap_eq_specMap_comp T₀ hT₀ Φ₀ v hv
  rw [hτ, ← Category.assoc, ← Spec.map_comp] at h2
  rw [hρ] at h2
  have h3 := spec_lift_unique hV h2
  refine ⟨τ.hom r, ?_⟩
  rw [h3]
  rfl

/-- The generic point map factors through the affine chart `V`, giving a ring map
`ρ : Γ(Y, V) ⟶ K(T)`. -/
theorem exists_genRingMap (hV₀ : ∃ (v : T) (hv : v ∈ T₀), Φ₀ ⟨v, hv⟩ ∈ V) :
    ∃ ρ : Γ(Y, V) ⟶ T.presheaf.stalk (genericPoint T),
      genMap T₀ hT₀ Φ₀ = Spec.map ρ ≫ hV.fromSpec :=
  exists_spec_lift hV _ (genMap_mem T₀ hT₀ Φ₀ hV₀)

/-- (D3b) If the generic ring map lands in the local subring at `w`, then `Φ₀` extends over a
neighbourhood of `w`. -/
theorem exists_extension_of_mem_localSubring {R : CommRingCat.{u}} (pT : T ⟶ Spec R)
    (pY : Y ⟶ Spec R) [LocallyOfFinitePresentation pY] [IsSeparated pY]
    (hΦ₀ : Φ₀ ≫ pY = T₀.ι ≫ pT)
    {ρ : Γ(Y, V) ⟶ T.presheaf.stalk (genericPoint T)}
    (hρ : genMap T₀ hT₀ Φ₀ = Spec.map ρ ≫ hV.fromSpec)
    (w : T) (hw : ∀ r, ρ r ∈ localSubring T w) :
    ∃ (N : T.Opens) (_ : w ∈ N) (Ψ : (N : Scheme.{u}) ⟶ Y), Ψ ≫ pY = N.ι ≫ pT ∧
      T.homOfLE (inf_le_left : N ⊓ T₀ ≤ N) ≫ Ψ = T.homOfLE (inf_le_right : N ⊓ T₀ ≤ T₀) ≫ Φ₀ := by
  set σ := T.presheaf.stalkSpecializes (genericPoint_specializes w) with hσ
  have hinj : Function.Injective σ.hom := stalkSpecializes_generic_injective T w
  have hmono : Mono σ := ConcreteCategory.mono_of_injective σ hinj
  have hinj' : Function.Injective σ.hom.rangeRestrict := fun a b h =>
    hinj (congrArg Subtype.val h)
  let e := RingEquiv.ofBijective σ.hom.rangeRestrict ⟨hinj', σ.hom.rangeRestrict_surjective⟩
  let τ : Γ(Y, V) ⟶ T.presheaf.stalk w :=
    CommRingCat.ofHom (e.symm.toRingHom.comp (ρ.hom.codRestrict σ.hom.range hw))
  have hτσ : τ ≫ σ = ρ := by
    ext r
    have key : ∀ y : σ.hom.range, σ.hom (e.symm y) = y := fun y =>
      congrArg Subtype.val (e.apply_symm_apply y)
    exact key (ρ.hom.codRestrict σ.hom.range hw r)
  let t : Spec (T.presheaf.stalk w) ⟶ Y := Spec.map τ ≫ hV.fromSpec
  have hgen : Spec.map σ ≫ t = genMap T₀ hT₀ Φ₀ := by
    rw [hρ, ← hτσ]; simp [t]
  have hη := weil_genericPoint_mem T₀ hT₀
  have ht : t ≫ pY = T.fromSpecStalk w ≫ pT := by
    obtain ⟨a₁, ha₁⟩ := Spec.map_surjective (t ≫ pY)
    obtain ⟨a₂, ha₂⟩ := Spec.map_surjective (T.fromSpecStalk w ≫ pT)
    have key : Spec.map σ ≫ (t ≫ pY) = Spec.map σ ≫ (T.fromSpecStalk w ≫ pT) := by
      rw [← Category.assoc, hgen, genMap, Category.assoc, hΦ₀, ← Category.assoc,
        Scheme.Opens.fromSpecStalkOfMem_ι, hσ, Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    rw [← ha₁, ← ha₂, ← Spec.map_comp, ← Spec.map_comp] at key
    rw [← ha₁, ← ha₂]
    exact congrArg Spec.map ((cancel_mono σ).mp (Spec.map_injective key))
  exact exists_extension_of_lift pT pY T₀ hT₀ Φ₀ hΦ₀ w t ht hgen

end KLOS.AV

end
