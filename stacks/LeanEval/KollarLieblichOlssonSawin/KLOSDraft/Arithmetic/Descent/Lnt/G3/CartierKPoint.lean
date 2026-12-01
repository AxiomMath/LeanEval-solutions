module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.CartierLocus
public import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierBaseChange

set_option maxSynthPendingDepth 3

/-!
# `K`-points of the Cartier locus

Let `f : X ⟶ Spec K`, `g : W ⟶ Spec K`, `Y = X ×_K W`, `p : Y ⟶ W` the second projection and
`Z ⊆ Y` a closed subscheme flat and locally of finite presentation over `W`.  A `K`-point
`w : Spec K ⟶ W` of `W` defines the closed subscheme `Z_w = Z.comap ι_w ⊆ X`.  We show that `w`
lies in the Cartier locus iff `Z_w` is an effective Cartier divisor, and that then the class of
`𝒪(Z_w)` is the restriction of the class of `𝒪(Z)` on `X ×_K (Cartier locus)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Stacks.Divisors

universe u

namespace KLOS.Descent.Lnt.G3

theorem isPullback_of_comp_mono {C : Type*} [Category C] {X V Y B S : C} (ιV : X ⟶ V)
    (m : V ⟶ Y) [Mono m] (a : X ⟶ S) (p : Y ⟶ B) (w : S ⟶ B)
    (h : IsPullback (ιV ≫ m) a p w) : IsPullback ιV a (m ≫ p) w := by
  refine IsPullback.of_isLimit' ⟨by rw [← Category.assoc]; exact h.w⟩
    (PullbackCone.isLimitAux' _ fun s => ?_)
  have hs : (s.fst ≫ m) ≫ p = s.snd ≫ w := by rw [Category.assoc]; exact s.condition
  refine ⟨h.lift (s.fst ≫ m) s.snd hs, ?_, h.lift_snd _ _ hs, ?_⟩
  · apply (cancel_mono m).1
    show (h.lift (s.fst ≫ m) s.snd hs ≫ ιV) ≫ m = s.fst ≫ m
    rw [Category.assoc]
    exact h.lift_fst (s.fst ≫ m) s.snd hs
  · intro l hl1 hl2
    have hl1' : l ≫ ιV = s.fst := hl1
    have hl2' : l ≫ a = s.snd := hl2
    refine h.hom_ext ?_ ?_
    · rw [h.lift_fst]
      exact (Category.assoc l ιV m).symm.trans (by rw [hl1'])
    · rw [h.lift_snd]
      exact hl2'

variable {K : Type u} [Field K] {X W : Scheme.{u}} (f : X ⟶ Spec (.of K)) (g : W ⟶ Spec (.of K))

/-- The `K`-point `w : Spec K ⟶ W` (a section of `g`) as a morphism `X ⟶ X ×_K W`. -/
def kpointInclusion (w : Spec (.of K) ⟶ W) (hw : w ≫ g = 𝟙 _) : X ⟶ pullback f g :=
  pullback.lift (𝟙 X) (f ≫ w) (by simp [hw])

variable (w : Spec (.of K) ⟶ W) (hw : w ≫ g = 𝟙 _)

theorem isPullback_kpointInclusion :
    IsPullback (kpointInclusion f g w hw) f (pullback.snd f g) w := by
  have h1 : IsPullback (kpointInclusion f g w hw ≫ pullback.fst f g) f f (w ≫ g) := by
    have : kpointInclusion f g w hw ≫ pullback.fst f g = 𝟙 X := by exact pullback.lift_fst _ _ _
    rw [this, hw]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact IsPullback.of_right h1 (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f g)

variable [Flat f] [LocallyOfFinitePresentation f] [UniversallyClosed f]
  (Z : (pullback f g).IdealSheafData)
  [Flat (Z.subschemeι ≫ pullback.snd f g)]
  [LocallyOfFinitePresentation (Z.subschemeι ≫ pullback.snd f g)]

/-- The open subscheme `X ×_K (Cartier locus)` of `X ×_K W`. -/
abbrev cartierPreimage : (pullback f g).Opens :=
  pullback.snd f g ⁻¹ᵁ
    (⟨cartierLocus (pullback.snd f g) Z, isOpen_cartierLocus (pullback.snd f g) Z⟩ : W.Opens)

theorem range_kpointInclusion_subset (t : Spec (.of K))
    (ht : w t ∈ cartierLocus (pullback.snd f g) Z) :
    Set.range (kpointInclusion f g w hw) ⊆ Set.range (cartierPreimage f g Z).ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  have h1 : pullback.snd f g (kpointInclusion f g w hw x) = w (f x) := by
    have := congrArg (fun m => m x) (isPullback_kpointInclusion f g w hw).w
    simpa using this
  have h2 : f x = t := Subsingleton.elim _ _
  show pullback.snd f g (kpointInclusion f g w hw x) ∈ cartierLocus (pullback.snd f g) Z
  rw [h1, h2]
  exact ht

/-- The `K`-point inclusion `X ⟶ X ×_K W` factors through `X ×_K (Cartier locus)`. -/
def kpointLift (t : Spec (.of K)) (ht : w t ∈ cartierLocus (pullback.snd f g) Z) :
    X ⟶ (cartierPreimage f g Z).toScheme :=
  IsOpenImmersion.lift (cartierPreimage f g Z).ι _ (range_kpointInclusion_subset f g w hw Z t ht)

theorem kpointLift_ι (t : Spec (.of K)) (ht : w t ∈ cartierLocus (pullback.snd f g) Z) :
    kpointLift f g w hw Z t ht ≫ (cartierPreimage f g Z).ι = kpointInclusion f g w hw :=
  IsOpenImmersion.lift_fac _ _ _

theorem isEffectiveCartierDivisor_comap_kpointLift (t : Spec (.of K))
    (ht : w t ∈ cartierLocus (pullback.snd f g) Z) :
    IsEffectiveCartierDivisor ((Z.comap (cartierPreimage f g Z).ι).comap
      (kpointLift f g w hw Z t ht)) := by
  have hsq : IsPullback (kpointLift f g w hw Z t ht) f ((cartierPreimage f g Z).ι ≫
      pullback.snd f g) w :=
    isPullback_of_comp_mono _ _ _ _ _ (by
      rw [kpointLift_ι]; exact isPullback_kpointInclusion f g w hw)
  have := flat_comap_open (pullback.snd f g) Z (cartierPreimage f g Z)
  exact isEffectiveCartierDivisor_comap_of_isPullback _ _ hsq.flip _
    (isRelativeEffectiveCartierDivisor_preimage_cartierLocus (pullback.snd f g) Z).1

theorem isEffectiveCartierDivisor_comap_kpointInclusion (t : Spec (.of K))
    (ht : w t ∈ cartierLocus (pullback.snd f g) Z) :
    IsEffectiveCartierDivisor (Z.comap (kpointInclusion f g w hw)) := by
  have := isEffectiveCartierDivisor_comap_kpointLift f g w hw Z t ht
  rwa [← Scheme.IdealSheafData.comap_comp, kpointLift_ι] at this

/-- For a `K`-point in the Cartier locus, the class of `𝒪(Z_w)` is the restriction of the class
of `𝒪(Z)` on `X ×_K (Cartier locus)`. -/
theorem picardClass_kpoint (t : Spec (.of K)) (ht : w t ∈ cartierLocus (pullback.snd f g) Z)
    [IsEffectiveCartierDivisor (Z.comap (cartierPreimage f g Z).ι)]
    [IsEffectiveCartierDivisor (Z.comap (kpointInclusion f g w hw))] :
    Stacks.Picard.schemePullbackClass (kpointLift f g w hw Z t ht)
      (picardClass (Z.comap (cartierPreimage f g Z).ι)) =
      picardClass (Z.comap (kpointInclusion f g w hw)) := by
  haveI : IsPullbackDefined (kpointLift f g w hw Z t ht) (Z.comap (cartierPreimage f g Z).ι) :=
    isEffectiveCartierDivisor_comap_kpointLift f g w hw Z t ht
  rw [schemePullbackClass_picardClass]
  exact picardClass_congr (by rw [← Scheme.IdealSheafData.comap_comp, kpointLift_ι])

/-- A `K`-point whose divisor `Z_w ⊆ X` is effective Cartier lies in the Cartier locus. -/
theorem mem_cartierLocus_of_isEffectiveCartierDivisor_comap (t : Spec (.of K))
    (h : IsEffectiveCartierDivisor (Z.comap (kpointInclusion f g w hw))) :
    w t ∈ cartierLocus (pullback.snd f g) Z := by
  have hwe : w = Spec.map ((Scheme.SpecToEquivOfField K W) w).2 ≫
      W.fromSpecResidueField ((Scheme.SpecToEquivOfField K W) w).1 := by
    conv_lhs => rw [← (Scheme.SpecToEquivOfField K W).symm_apply_apply w]
    rw [Scheme.SpecToEquivOfField_symm_apply]
  generalize (Scheme.SpecToEquivOfField K W) w = xφ at hwe
  obtain ⟨x, φ⟩ := xφ
  simp only at hwe
  have hx : w t = x := by
    rw [hwe]
    simp
  subst hx
  refine mem_cartierLocus_of_fibre _ Z ?_
  set r : Spec (.of K) ⟶ Spec (W.residueField (w t)) := Spec.map φ with hr
  -- `r` is an isomorphism: `φ` is a section of `K → κ(w t)`
  have hriso : IsIso r := by
    set ψ : CommRingCat.of K ⟶ W.residueField (w t) :=
      Spec.preimage (W.fromSpecResidueField (w t) ≫ g) with hψ
    have h1 : Spec.map (ψ ≫ φ) = Spec.map (𝟙 _) := by
      rw [Spec.map_comp, Spec.map_id, hψ, Spec.map_preimage, ← Category.assoc, ← hwe, hw]
    have h2 : ψ ≫ φ = 𝟙 _ := Spec.map_injective h1
    have : IsIso φ := by
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨φ.hom.injective, fun a => ⟨ψ.hom a, ?_⟩⟩
      simpa using ConcreteCategory.congr_hom h2 a
    exact inferInstanceAs (IsIso (Spec.map φ))
  set p : pullback f g ⟶ W := pullback.snd f g with hp
  have hcomm : kpointInclusion f g w hw ≫ p = (f ≫ r) ≫ W.fromSpecResidueField (w t) := by
    rw [Category.assoc, ← hwe]
    exact pullback.lift_snd _ _ _
  let it : X ⟶ p.fiber (w t) := pullback.lift (kpointInclusion f g w hw) (f ≫ r) hcomm
  have hit : it ≫ p.fiberι (w t) = kpointInclusion f g w hw := pullback.lift_fst _ _ _
  have hsq : IsPullback it f (p.fiberToSpecResidueField (w t)) r := by
    have h12 : IsPullback (it ≫ p.fiberι (w t)) f p (r ≫ W.fromSpecResidueField (w t)) := by
      rw [hit, ← hwe]
      exact isPullback_kpointInclusion f g w hw
    exact IsPullback.of_right h12 (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p _)
  have : IsIso it := hsq.isIso_fst_of_isIso
  have h' : IsEffectiveCartierDivisor ((Z.comap (p.fiberι (w t))).comap it) := by
    rw [← Scheme.IdealSheafData.comap_comp, hit]
    exact h
  have h'' := isPullbackDefined_of_flat (inv it) _ h'
  change IsEffectiveCartierDivisor (((Z.comap (p.fiberι (w t))).comap it).comap (inv it)) at h''
  rwa [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id] at h''

/-- A `K`-point lies in the Cartier locus iff the divisor it defines on `X` is effective Cartier. -/
theorem kpoint_mem_cartierLocus_iff (t : Spec (.of K)) :
    w t ∈ cartierLocus (pullback.snd f g) Z ↔
      IsEffectiveCartierDivisor (Z.comap (kpointInclusion f g w hw)) :=
  ⟨isEffectiveCartierDivisor_comap_kpointInclusion f g w hw Z t,
    mem_cartierLocus_of_isEffectiveCartierDivisor_comap f g w hw Z t⟩

end KLOS.Descent.Lnt.G3

end
