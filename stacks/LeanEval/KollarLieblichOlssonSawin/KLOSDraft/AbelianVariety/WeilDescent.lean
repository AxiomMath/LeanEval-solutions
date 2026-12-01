module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilBridge

set_option maxSynthPendingDepth 3

/-!
# Weil's extension theorem over a general field, from the algebraically closed case

Descent of definedness along a flat surjective morphism `p : X' ⟶ X` of integral schemes.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace KLOS.AV

/-- Algebraic core: if `f : R → R'` is faithfully flat, `R ⊆ K` with fraction field `K`, and
`x ∈ K` becomes an element of (the image of) `R'` in `K'`, then `x ∈ R`. -/
theorem mem_range_of_faithfullyFlat {R R' K K' : Type*} [CommRing R] [CommRing R'] [CommRing K] [IsDomain K]
    [CommRing K'] (f : R →+* R') (hf : f.FaithfullyFlat) (σ : R →+* K) (σ' : R' →+* K')
    (hσ' : Function.Injective σ') (ι : K →+* K') (hσ : ∀ x : K, ∃ a b : R, σ b ≠ 0 ∧ σ b * x = σ a)
    (hcomm : ι.comp σ = σ'.comp f) (x : K) (hx : ι x ∈ σ'.range) : x ∈ σ.range := by
  obtain ⟨a, b, hb, hab⟩ := hσ x
  obtain ⟨y, hy⟩ := hx
  have h1 : σ' (f a) = σ' (f b * y) := by
    have e1 : σ' (f a) = ι (σ a) := by rw [← RingHom.comp_apply, ← hcomm]; rfl
    have e2 : σ' (f b) = ι (σ b) := by rw [← RingHom.comp_apply, ← hcomm]; rfl
    rw [e1, map_mul, e2, hy, ← hab, map_mul]
  have h2 : f a = f b * y := hσ' h1
  letI := f.toAlgebra
  haveI : Module.FaithfullyFlat R R' := (RingHom.faithfullyFlat_algebraMap_iff).mp hf
  have h3 : a ∈ Ideal.span {b} := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := R') (Ideal.span {b}), Ideal.map_span,
      Set.image_singleton, Ideal.mem_comap, Ideal.mem_span_singleton]
    exact ⟨y, h2⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp h3 |>.imp fun c hc => hc.symm
  refine ⟨c, ?_⟩
  rw [map_mul] at hab
  exact (mul_left_cancel₀ hb (by rw [hab]; ring)).symm


theorem genericPoint_image_eq {X X' : Scheme.{u}} [IsIntegral X] [IsIntegral X'] (p : X' ⟶ X)
    [Surjective p] : p (genericPoint X') = genericPoint X := by
  have h1 := (genericPoint_spec X').image p.continuous
  have h2 : closure (p '' Set.univ) = Set.univ := by
    rw [Set.image_univ, (Scheme.Hom.surjective p).range_eq, closure_univ]
  rw [h2] at h1
  exact h1.eq (genericPoint_spec X)

theorem descent_local_extension_of_mem_range {R : CommRingCat.{u}} {X X' Y : Scheme.{u}}
    [IsIntegral X]
    [IsIntegral X'] (pX : X ⟶ Spec R) (pY : Y ⟶ Spec R) [LocallyOfFinitePresentation pY]
    [IsSeparated pY] (p : X' ⟶ X) [Flat p] (T₀ : X.Opens)
    (hT₀ : (T₀ : Set X).Nonempty) (Φ₀ : (T₀ : Scheme.{u}) ⟶ Y) (hΦ₀ : Φ₀ ≫ pY = T₀.ι ≫ pX)
    (g : X' ⟶ Y) (hg : (p ⁻¹ᵁ T₀).ι ≫ g = p.resLE T₀ (p ⁻¹ᵁ T₀) le_rfl ≫ Φ₀) (z : X) (hz : z ∈ Set.range p) :
    ∃ (N : X.Opens) (_ : z ∈ N) (Ψ : (N : Scheme.{u}) ⟶ Y), Ψ ≫ pY = N.ι ≫ pX ∧
      X.homOfLE (inf_le_left : N ⊓ T₀ ≤ N) ≫ Ψ = X.homOfLE (inf_le_right : N ⊓ T₀ ≤ T₀) ≫ Φ₀ := by
  obtain ⟨z', rfl⟩ := hz
  set η' := genericPoint X' with hη'def
  set η := genericPoint X with hηdef
  have hη : p η' = η := by
    have hgen : Specializes η (p z') := genericPoint_specializes _
    obtain ⟨y, hy, hyp⟩ := (Flat.generalizingMap p) hgen
    have h1 : Specializes η' y := genericPoint_specializes y
    have h2 : Specializes (p η') (p y) := h1.map p.continuous
    rw [hyp] at h2
    exact ((genericPoint_specializes (p η')).antisymm h2).eq.symm
  -- an affine open `V` containing `g z'`
  obtain ⟨_, ⟨V, hV, rfl⟩, hgzV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (g z')) isOpen_univ
  have hVaff : IsAffineOpen V := hV
  -- the open `p⁻¹ T₀` is nonempty
  have hne : ((p ⁻¹ᵁ T₀ : X'.Opens) : Set X').Nonempty := by
    exact ⟨η', by show p η' ∈ T₀; rw [hη]; exact weil_genericPoint_mem T₀ hT₀⟩
  have hgV : ((g ⁻¹ᵁ V : X'.Opens) : Set X').Nonempty := ⟨z', hgzV⟩
  obtain ⟨u', -, hu'1, hu'2⟩ := (PreirreducibleSpace.isPreirreducible_univ (X := X'))
    _ _ (g ⁻¹ᵁ V).2 (p ⁻¹ᵁ T₀).2 ⟨z', trivial, hgzV⟩ (by obtain ⟨w, hw⟩ := hne; exact ⟨w, trivial, hw⟩)
  have hV₀ : ∃ (v : X) (hv : v ∈ T₀), Φ₀ ⟨v, hv⟩ ∈ V := by
    refine ⟨p u', hu'2, ?_⟩
    let x : ((p ⁻¹ᵁ T₀ : X'.Opens) : Scheme.{u}) := ⟨u', hu'2⟩
    have e1 : g u' = Φ₀ (p.resLE T₀ (p ⁻¹ᵁ T₀) le_rfl x) := by
      have h1 : ((p ⁻¹ᵁ T₀).ι ≫ g) x = (p.resLE T₀ (p ⁻¹ᵁ T₀) le_rfl ≫ Φ₀) x := by rw [hg]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
      exact h1
    have e2 : p.resLE T₀ (p ⁻¹ᵁ T₀) le_rfl x = ⟨p u', hu'2⟩ := by
      apply Subtype.ext
      have h2 : (p.resLE T₀ (p ⁻¹ᵁ T₀) le_rfl ≫ T₀.ι) x = ((p ⁻¹ᵁ T₀).ι ≫ p) x := by
        rw [Scheme.Hom.resLE_comp_ι]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
      exact h2
    rw [e2] at e1
    rw [← e1]
    exact hu'1
  have hne' : ((⊤ : X'.Opens) : Set X').Nonempty := ⟨z', trivial⟩
  set Φ' : ((⊤ : X'.Opens) : Scheme.{u}) ⟶ Y := (⊤ : X'.Opens).ι ≫ g with hΦ'
  have hV₀' : ∃ (v : X') (hv : v ∈ (⊤ : X'.Opens)), Φ' ⟨v, hv⟩ ∈ V := ⟨z', trivial, hgzV⟩
  obtain ⟨ρ, hρ⟩ := exists_genRingMap T₀ hT₀ Φ₀ hVaff hV₀
  obtain ⟨ρ', hρ'⟩ := exists_genRingMap (⊤ : X'.Opens) hne' Φ' hVaff hV₀'
  have hmem' := bridge_mem_localSubring (⊤ : X'.Opens) hne' Φ' hVaff hρ' z' trivial hgzV
  have hspec : p η' ⤳ η := specializes_of_eq hη
  let ι : X.presheaf.stalk η ⟶ X'.presheaf.stalk η' :=
    X.presheaf.stalkSpecializes hspec ≫ p.stalkMap η'
  have hgen : genMap (⊤ : X'.Opens) hne' Φ' = Spec.map ι ≫ genMap T₀ hT₀ Φ₀ := by
    have hη'T : η' ∈ p ⁻¹ᵁ T₀ := by
      show p η' ∈ T₀
      rw [hη]; exact weil_genericPoint_mem T₀ hT₀
    have hk : (p ⁻¹ᵁ T₀).fromSpecStalkOfMem η' hη'T ≫ p.resLE T₀ (p ⁻¹ᵁ T₀) le_rfl =
        Spec.map ι ≫ T₀.fromSpecStalkOfMem η (weil_genericPoint_mem T₀ hT₀) := by
      rw [← cancel_mono T₀.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
        Scheme.Opens.fromSpecStalkOfMem_ι, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
      simp only [ι, Spec.map_comp, Category.assoc]
      rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
    have e : genMap (⊤ : X'.Opens) hne' Φ' = X'.fromSpecStalk η' ≫ g := by
      simp [genMap, Φ']
      rfl
    rw [e, genMap, ← Category.assoc, ← hk, Category.assoc, ← hg, ← Category.assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι]
  have hρι : ρ' = ρ ≫ ι := by
    refine spec_lift_unique hVaff ?_
    rw [← hρ', hgen, hρ, ← Category.assoc, ← Spec.map_comp]
  have hall : ∀ r, ρ r ∈ localSubring X (p z') := by
    intro r
    have hflat : (p.stalkMap z').hom.Flat := Flat.stalkMap p z'
    letI := (p.stalkMap z').hom.toAlgebra
    haveI : Module.Flat (X.presheaf.stalk (p z')) (X'.presheaf.stalk z') := hflat
    haveI : IsLocalHom (algebraMap (X.presheaf.stalk (p z')) (X'.presheaf.stalk z')) :=
      inferInstanceAs (IsLocalHom (p.stalkMap z').hom)
    haveI : Module.FaithfullyFlat (X.presheaf.stalk (p z')) (X'.presheaf.stalk z') :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hcomm : ι.hom.comp (X.presheaf.stalkSpecializes (genericPoint_specializes (p z'))).hom =
        (X'.presheaf.stalkSpecializes (genericPoint_specializes z')).hom.comp
          (p.stalkMap z').hom := by
      have h1 := Scheme.Hom.stalkSpecializes_stalkMap p η' z' (genericPoint_specializes z')
      have key : X.presheaf.stalkSpecializes (genericPoint_specializes (p z')) ≫ ι =
          p.stalkMap z' ≫ X'.presheaf.stalkSpecializes (genericPoint_specializes z') := by
        simp only [ι, ← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp]
        exact h1
      exact congrArg CommRingCat.Hom.hom key
    refine mem_range_of_faithfullyFlat (p.stalkMap z').hom
      ((RingHom.faithfullyFlat_algebraMap_iff).mpr inferInstance) _ _
      (stalkSpecializes_generic_injective X' z') ι.hom ?_ hcomm (ρ r) ?_
    · intro x
      letI : Algebra (X.presheaf.stalk (p z')) (X.presheaf.stalk (genericPoint X)) :=
        (X.presheaf.stalkSpecializes (genericPoint_specializes (p z'))).hom.toAlgebra
      haveI := isFractionRing_stalk_genericPoint X (p z')
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (X.presheaf.stalk (p z'))) x
      refine ⟨a, b, ?_, ?_⟩
      · exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
      · rw [mul_comm]; exact hab
    · have := hmem' r
      rw [hρι] at this
      exact this
  exact exists_extension_of_mem_localSubring T₀ hT₀ Φ₀ hVaff pX pY hΦ₀ hρ (p z') hall


theorem descent_local_extension {R : CommRingCat.{u}} {X X' Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral X'] (pX : X ⟶ Spec R) (pY : Y ⟶ Spec R) [LocallyOfFinitePresentation pY]
    [IsSeparated pY] (p : X' ⟶ X) [Flat p] [Surjective p] (T₀ : X.Opens)
    (hT₀ : (T₀ : Set X).Nonempty) (Φ₀ : (T₀ : Scheme.{u}) ⟶ Y) (hΦ₀ : Φ₀ ≫ pY = T₀.ι ≫ pX)
    (g : X' ⟶ Y) (hg : (p ⁻¹ᵁ T₀).ι ≫ g = p.resLE T₀ (p ⁻¹ᵁ T₀) le_rfl ≫ Φ₀) (z : X) :
    ∃ (N : X.Opens) (_ : z ∈ N) (Ψ : (N : Scheme.{u}) ⟶ Y), Ψ ≫ pY = N.ι ≫ pX ∧
      X.homOfLE (inf_le_left : N ⊓ T₀ ≤ N) ≫ Ψ = X.homOfLE (inf_le_right : N ⊓ T₀ ≤ T₀) ≫ Φ₀ :=
  descent_local_extension_of_mem_range pX pY p T₀ hT₀ Φ₀ hΦ₀ g hg z (Scheme.Hom.surjective p z)


open Scheme in
/-- Local extensions of a partial map to a separated target glue to a global morphism. -/
theorem exists_hom_of_local_extensions {S X Y : Scheme.{u}} [X.Over S] [Y.Over S] [IsIntegral X]
    [Y.IsSeparated] [S.IsSeparated] [IsSeparated (Y ↘ S)]
    (f : X.PartialMap Y) [f.IsOver S]
    (h : ∀ z : X, ∃ (N : X.Opens) (_ : z ∈ N) (Ψ : (N : Scheme.{u}) ⟶ Y),
      Ψ ≫ (Y ↘ S) = N.ι ≫ (X ↘ S) ∧
      X.homOfLE (inf_le_left : N ⊓ f.domain ≤ N) ≫ Ψ =
        X.homOfLE (inf_le_right : N ⊓ f.domain ≤ f.domain) ≫ f.hom) :
    ∃ φ : X ⟶ Y, φ ≫ (Y ↘ S) = X ↘ S ∧ f.domain.ι ≫ φ = f.hom := by
  have hmem : ∀ z : X, z ∈ f.toRationalMap.domain := by
    intro z
    obtain ⟨N, hzN, Ψ, hΨ, hag⟩ := h z
    let g : X.PartialMap Y := ⟨N, (N.2.dense ⟨z, hzN⟩), Ψ⟩
    haveI : g.IsOver S := ⟨by simpa [g] using hΨ⟩
    refine RationalMap.mem_domain.mpr ⟨g, hzN, ?_⟩
    rw [PartialMap.toRationalMap_eq_iff]
    rw [PartialMap.equiv_iff_of_isSeparated (S := S)]
    exact hag
  have htop : f.toRationalMap.domain = ⊤ := top_unique fun z _ => hmem z
  set P := f.toRationalMap.toPartialMap with hPdef
  haveI : IsIso f.toRationalMap.domain.ι := by
    rw [htop]; exact inferInstanceAs (IsIso (Scheme.topIso X).hom)
  have hP : P.domain = f.toRationalMap.domain := rfl
  haveI : IsIso P.domain.ι := by rw [hP]; infer_instance
  haveI : P.IsOver S := inferInstance
  have hover := (inferInstance : P.hom.IsOver S).comp_over
  have hres := f.toPartialMap_toRationalMap_restrict
  refine ⟨inv P.domain.ι ≫ P.hom, ?_, ?_⟩
  · rw [Category.assoc, hover]
    rw [IsIso.inv_comp_eq]; rfl
  · have hle : f.domain ≤ P.domain := f.le_domain_toRationalMap
    have e : f.domain.ι = X.homOfLE hle ≫ P.domain.ι := (Scheme.homOfLE_ι X hle).symm
    rw [← hres, e, Category.assoc, IsIso.hom_inv_id_assoc]
    rfl


open scoped MonObj in
/-- **Weil's extension theorem over an arbitrary field**, from the algebraically closed case. -/
theorem weil_extension_general {L : Type u} [Field L]
    (X A : Over (Spec (.of L))) [GrpObj A] [IsAbelianVariety L A] [IsSmoothVariety L X.hom]
    [GeometricallyIntegral X.hom] (f : X.left.PartialMap A.left) [f.IsOver (Spec (.of L))] :
    ∃ φ : X ⟶ A, f.domain.ι ≫ φ.left = f.hom := by
  set g0 : Spec (.of (AlgebraicClosure L)) ⟶ Spec (.of L) :=
    Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L))) with hg0
  set X' := (Over.pullback g0).obj X with hX'
  set A' := (Over.pullback g0).obj A with hA'
  haveI hint : IsIntegral X'.left :=
    GeometricallyIntegral.geometrically_isIntegral (f := X.hom) g0 _ _
      (IsPullback.of_hasPullback X.hom g0)
  haveI : GeometricallyIntegral X'.hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom g0))
  haveI : IsSeparated X'.hom := inferInstanceAs (IsSeparated (pullback.snd X.hom g0))
  haveI : LocallyOfFiniteType X'.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom g0))
  haveI : QuasiCompact X'.hom := inferInstanceAs (QuasiCompact (pullback.snd X.hom g0))
  haveI : Smooth X'.hom := inferInstanceAs (Smooth (pullback.snd X.hom g0))
  haveI : IsSmoothVariety (AlgebraicClosure L) X'.hom := .mk (toIsVariety := .mk)
  haveI : IsAlgClosed (AlgebraicClosure L) := inferInstance
  let p : X'.left ⟶ X.left := pullback.fst X.hom g0
  haveI : Flat p := inferInstanceAs (Flat (pullback.fst X.hom g0))
  haveI : Surjective p := inferInstanceAs (Surjective (pullback.fst X.hom g0))
  haveI : IsIntegral X.left := inferInstance
  set D := f.domain with hD
  have hfover : f.hom ≫ A.hom = D.ι ≫ X.hom := by
    exact (inferInstance : f.hom.IsOver (Spec (.of L))).comp_over
  have hDne : ((D : X.left.Opens) : Set X.left).Nonempty := f.dense_domain.nonempty
  have hDne' : ((p ⁻¹ᵁ D : X'.left.Opens) : Set X'.left).Nonempty := by
    obtain ⟨t, ht⟩ := hDne
    obtain ⟨w, rfl⟩ := Scheme.Hom.surjective p t
    exact ⟨w, ht⟩
  let res : ((p ⁻¹ᵁ D : X'.left.Opens) : Scheme.{u}) ⟶ (D : Scheme.{u}) :=
    p.resLE D (p ⁻¹ᵁ D) le_rfl
  have hcond : (res ≫ f.hom) ≫ A.hom = ((p ⁻¹ᵁ D).ι ≫ X'.hom) ≫ g0 := by
    rw [Category.assoc, hfover, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
    rw [Category.assoc, pullback.condition]
    rfl
  let f' : X'.left.PartialMap A'.left :=
    ⟨p ⁻¹ᵁ D, (p ⁻¹ᵁ D).2.dense hDne', pullback.lift (res ≫ f.hom) ((p ⁻¹ᵁ D).ι ≫ X'.hom) hcond⟩
  haveI : f'.IsOver (Spec (.of (AlgebraicClosure L))) := ⟨pullback.lift_snd _ _ _⟩
  obtain ⟨φ', hφ'⟩ := weil_extension_of_isAlgClosed X' A' f'
  let gmap : X'.left ⟶ A.left := φ'.left ≫ pullback.fst A.hom g0
  have hg : (p ⁻¹ᵁ D).ι ≫ gmap = res ≫ f.hom := by
    have h1 : (p ⁻¹ᵁ D).ι ≫ φ'.left = f'.hom := hφ'
    simp only [gmap, ← Category.assoc, h1]
    exact pullback.lift_fst _ _ _
  haveI : IsSeparated A.hom := inferInstance
  haveI : LocallyOfFinitePresentation A.hom := inferInstance
  have hloc := fun z => descent_local_extension (R := .of L) X.hom A.hom p D hDne f.hom hfover
    gmap hg z
  haveI : A.left.IsSeparated := by
    have e : terminal.from A.left = A.hom ≫ terminal.from (Spec (.of L)) := terminal.hom_ext _ _
    have : IsSeparated (terminal.from A.left) := by rw [e]; infer_instance
    exact ⟨this⟩
  obtain ⟨φ0, h1, h2⟩ := exists_hom_of_local_extensions (S := Spec (.of L)) f hloc
  exact ⟨Over.homMk φ0 h1, h2⟩

end KLOS.AV
end
