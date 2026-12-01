module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrictDivisor

set_option maxSynthPendingDepth 3

/-!
# Vertical prime divisors of `T` are torsion modulo `π^* Pic U` (helpers for
`pic_restrict_ker_torsion`)

`ℙᵐ` analogue of `KLOS.Neron.Setting.{vertical_mem, divisor_mem, exists_pullback_of_ker}`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace KLOS.Neron

universe u

namespace KLOS.Ji

attribute [local instance] schemePicardGroupAddCommGroup


/-- The preimage of an irreducible subset under an open map with irreducible fibres over it is
irreducible. -/
theorem isIrreducible_preimage_of_isOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsOpenMap f) (A : Set Y) (hA : IsIrreducible A)
    (hfib : ∀ y ∈ A, IsIrreducible (f ⁻¹' {y})) : IsIrreducible (f ⁻¹' A) := by
  obtain ⟨y₀, hy₀⟩ := hA.nonempty
  obtain ⟨x₀, hx₀⟩ := (hfib y₀ hy₀).nonempty
  refine ⟨⟨x₀, ?_⟩, ?_⟩
  · show f x₀ ∈ A
    rw [show f x₀ = y₀ from hx₀]; exact hy₀
  intro u v hu hv ⟨x, hxS, hxu⟩ ⟨x', hxS', hxv⟩
  obtain ⟨a, haA, ⟨b, hbu, hba⟩, ⟨c, hcv, hca⟩⟩ :=
    hA.2 (f '' u) (f '' v) (hf u hu) (hf v hv) ⟨f x, hxS, x, hxu, rfl⟩ ⟨f x', hxS', x', hxv, rfl⟩
  obtain ⟨d, hdF, hdu, hdv⟩ := (hfib a haA).2 u v hu hv ⟨b, hba.symm ▸ rfl, hbu⟩
    ⟨c, hca.symm ▸ rfl, hcv⟩
  refine ⟨d, ?_, hdu, hdv⟩
  show f d ∈ A
  rw [show f d = a from hdF]; exact haA

variable {k : Type u} [Field k] {U T : Scheme.{u}} {m : ℕ} {j : U ⟶ Pn k m} {π : T ⟶ U}

/-- A vertical prime divisor of `T` lies over a prime divisor `P` of `U`, and is the whole of
`π⁻¹ P`. -/
theorem SettingPn.exists_primeDivisor_below (h : SettingPn k m U T j π) [IsIntegral T]
    [IsIntegral U] (Z : PrimeDivisor T) (hZ : π.base Z.genericPoint ≠ genericPoint U) :
    ∃ P : PrimeDivisor U, P.genericPoint = π.base Z.genericPoint ∧
      π.base ⁻¹' (P.support : Set U) = Z.support := by
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  set p := π.base Z.genericPoint with hp
  have hirr : ∀ B : Set U, IsIrreducible B → IsIrreducible (π.base ⁻¹' B) := fun B hB =>
    isIrreducible_preimage_of_isOpenMap π.base π.isOpenMap B hB fun y _ => h.isIrreducible_fibre y
  have hsurj := h.surjective_base
  have hpre : ∀ B C : Set U, π.base ⁻¹' B = π.base ⁻¹' C → B = C := fun B C e =>
    (Set.preimage_injective.mpr hsurj) e
  -- the closure of `p` is a proper subset
  have hApr : (closure {p} : Set U) ≠ Set.univ := by
    intro hc
    exact hZ ((genericPoint_spec U).eq (show IsGenericPoint p Set.univ from hc)).symm
  have hmem : Z.genericPoint ∈ π.base ⁻¹' (closure {p} : Set U) :=
    subset_closure (Set.mem_singleton p)
  have hSz : π.base ⁻¹' (closure {p} : Set U) = Z.support :=
    Z.support_eq_of_isIrreducible (isClosed_closure.preimage π.base.hom.continuous)
      (hirr _ isIrreducible_singleton.closure) (D := π.base ⁻¹' (closure {p} : Set U))
      subset_rfl hmem (fun e => hApr (hpre _ _ (by rw [e, Set.preimage_univ])))
  -- `p` has coheight one
  have hcoh : Order.coheight p = 1 := by
    rw [coheight_eq_one_iff_codimension_closureSingleton_eq_one]
    set A : IrreducibleCloseds U := IrreducibleCloseds.closureSingleton p with hA
    let Top : IrreducibleCloseds U :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ U, isClosed_univ⟩
    have hAT : A < Top := lt_of_le_of_ne (fun _ _ => Set.mem_univ _) fun e =>
      hApr (by
        have := congrArg (fun Q : IrreducibleCloseds U => (Q : Set U)) e
        simpa [hA, IrreducibleCloseds.closureSingleton, Top] using this)
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have h2 : (2 : ℕ) ≤ codimension A := by
        have : (1 : ℕ∞) < codimension A := hlt
        exact_mod_cast Order.add_one_le_of_lt this
      obtain ⟨s, hhead, hlen⟩ := (codimension_iff_exists_chain A 2).1 h2
      have hl0 : 0 < s.length := by rw [hlen]; norm_num
      have hl1 : 1 < s.length := by rw [hlen]; norm_num
      set B : IrreducibleCloseds U := s (Fin.succ ⟨0, hl0⟩) with hB
      have hAB : A < B := by
        have := s.step ⟨0, hl0⟩
        rwa [show s (Fin.castSucc ⟨0, hl0⟩) = A from hhead] at this
      have hBC : B < s (Fin.succ ⟨1, hl1⟩) := s.step ⟨1, hl1⟩
      have hBT : B < Top := lt_of_lt_of_le hBC (fun _ _ => Set.mem_univ _)
      have hBne : (B : Set U) ≠ Set.univ := fun e =>
        hBT.ne (IrreducibleCloseds.ext (show (B : Set U) = (Top : Set U) from e))
      have hS : π.base ⁻¹' (B : Set U) = Z.support :=
        Z.support_eq_of_isIrreducible (B.isClosed.preimage π.base.hom.continuous)
          (hirr _ B.isIrreducible) (D := π.base ⁻¹' (B : Set U))
          subset_rfl (hAB.le (subset_closure (Set.mem_singleton p)))
          (fun e => hBne (hpre _ _ (by rw [e, Set.preimage_univ])))
      exact (ne_of_lt hAB) (IrreducibleCloseds.ext
        (show (A : Set U) = (B : Set U) from (hpre _ (closure {p}) (hS.trans hSz.symm)).symm))
    · exact (codimension_iff_exists_chain A 1).2 ⟨(RelSeries.singleton _ Top).cons A hAT, rfl, rfl⟩
  refine ⟨PrimeDivisor.ofCoheightOne p hcoh, PrimeDivisor.genericPoint_ofCoheightOne p hcoh, ?_⟩
  rw [PrimeDivisor.support_eq_closure_genericPoint, PrimeDivisor.genericPoint_ofCoheightOne]
  exact hSz

/-- The class of a vertical prime divisor of `T` lies in `pullbackTorsionClasses`. -/
theorem SettingPn.vertical_mem (h : SettingPn k m U T j π) [IsIntegral T] [IsNoetherian T]
    [IsIntegral U] [IsLocallyNoetherian U]
    (Z : PrimeDivisor T) (hZ : π.base Z.genericPoint ≠ genericPoint U) :
    ((Z.toWeilDivisor : WeilDivisor T) : weilDivisorClassGroup T) ∈ pullbackTorsionClasses π := by
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsDominant π := ⟨h.surjective_base.denseRange⟩
  have hθ : π.base (genericPoint T) = genericPoint U :=
    Stacks.Divisors.base_genericPoint_of_isDominant π
  obtain ⟨P, hPgp, hPZ⟩ := h.exists_primeDivisor_below Z hZ
  haveI hD : Stacks.Divisors.IsEffectiveCartierDivisor P.idealSheaf :=
    PrimeDivisor.isEffectiveCartierDivisor_idealSheaf h.uniqueFactorizationMonoid_stalk_U P
  have hZsupp : (P.support : Set U) ≠ Set.univ := by
    intro e
    have h1 : (Z.support : Set T) = Set.univ := by rw [← hPZ, e, Set.preimage_univ]
    rw [PrimeDivisor.support_eq_closure_genericPoint] at h1
    exact hZ (by rw [((genericPoint_spec T).eq (show IsGenericPoint Z.genericPoint Set.univ from h1)).symm, hθ])
  obtain ⟨m, hm, hmeq⟩ := exists_pullback_class_eq_nsmul' π P
    (by rw [hPZ, PrimeDivisor.support_eq_closure_genericPoint]; exact isIrreducible_singleton.closure)
    hZsupp hθ Z
    (by
      have : Z.genericPoint ∈ π.base ⁻¹' (P.support : Set U) := by
        rw [hPZ, PrimeDivisor.support_eq_closure_genericPoint]; exact subset_closure rfl
      exact this)
  exact ⟨m, hm, Stacks.Divisors.picardClass P.idealSheaf, hmeq⟩

/-- A Weil divisor all of whose components are vertical has class in `pullbackTorsionClasses`. -/
theorem SettingPn.divisor_mem (h : SettingPn k m U T j π) [IsIntegral T] [IsNoetherian T]
    [IsIntegral U] [IsLocallyNoetherian U] (D : WeilDivisor T)
    (hD : ∀ Z : PrimeDivisor T, π.base Z.genericPoint = genericPoint U → (D : PrimeDivisor T → ℤ) Z = 0) :
    ((D : WeilDivisor T) : weilDivisorClassGroup T) ∈ pullbackTorsionClasses π := by
  classical
  let B : AddSubgroup (WeilDivisor T) :=
    (pullbackTorsionClasses π).comap (QuotientAddGroup.mk' (principalWeilDivisors T))
  have hB : ∀ f : PrimeDivisor T →₀ ℤ,
      (∀ Z ∈ f.support, π.base Z.genericPoint ≠ genericPoint U) →
        (weilDivisorEquivFinsupp (X := T)).symm f ∈ B := by
    intro f
    induction f using Finsupp.induction with
    | zero => intro _; simp
    | single_add a b f ha hb ih =>
      intro hf
      have haf : a ∈ (Finsupp.single a b + f).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.notMem_support_iff.1 ha, add_zero]
        exact hb
      have hf' : ∀ Z ∈ f.support, π.base Z.genericPoint ≠ genericPoint U := by
        intro Z hZ
        apply hf Z
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, if_neg]
        · simpa using hZ
        · rintro rfl
          exact ha hZ
      rw [map_add]
      refine B.add_mem ?_ (ih hf')
      have : (weilDivisorEquivFinsupp (X := T)).symm (Finsupp.single a b) = b • a.toWeilDivisor := by
        apply (weilDivisorEquivFinsupp (X := T)).injective
        rw [AddEquiv.apply_symm_apply, map_zsmul, weilDivisorEquivFinsupp_toWeilDivisor,
          Finsupp.smul_single_one]
      rw [this]
      exact B.zsmul_mem (h.vertical_mem a (hf a haf)) b
  have := hB (weilDivisorEquivFinsupp D) (by
    intro Z hZ hZη
    exact (Finsupp.mem_support_iff.1 hZ) (hD Z hZη))
  rw [AddEquiv.symm_apply_apply] at this
  exact this

theorem SettingPn.exists_pullback_of_ker_aux (h : SettingPn k m U T j π) [IsIntegral T]
    [IsNoetherian T] [IsIntegral U] [IsLocallyNoetherian U] (L : T.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible T.presheaf T.ringCatIsSheaf L)
    (hx : Stacks.SheafOfModules.pullbackPicardHom
      (pullback.fst π (U.fromSpecStalk (genericPoint U))) (T.picardClass L hL) = 0) :
    ∃ M : ℕ, 0 < M ∧ ∃ y : U.picardGroup,
      Stacks.SheafOfModules.pullbackPicardHom π y = M • T.picardClass L hL := by
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsDominant π := ⟨h.surjective_base.denseRange⟩
  haveI hLinv : AlgebraicGeometry.SheafOfModules.IsInvertible T.sheaf.obj
      T.ringCatSheaf.property L := hL
  have h0 : Stacks.SheafOfModules.pullbackPicardClass
      (pullback.fst π (Stacks.EtaleCohomology.genericPointInclusion U)) L hL = 0 :=
    (Stacks.SheafOfModules.pullbackPicardHom_picardClass _ L hL).symm.trans hx
  obtain ⟨σ, hσ, hσh⟩ := exists_horizontal_stalk π L hL h0
  haveI : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  have hs := isRegularMeromorphicSection_meromorphicSectionOfGenericStalk T L hσ.injective
  obtain ⟨D, hDdef⟩ : ∃ D : WeilDivisor T,
      D = weilDivisorOfMeromorphicSection T L (meromorphicSectionOfGenericStalk T L σ) hs :=
    ⟨_, rfl⟩
  have hc1 : weilDivisorClassOfPicardClass T (T.picardClass L hL) =
      ((D : WeilDivisor T) : weilDivisorClassGroup T) :=
    (weilDivisorClassOfPicardClass_picardClass T L).trans
      (hDdef ▸ weilDivisorClassOfInvertibleSheaf_eq T L _ hs)
  have hDvert : ∀ Z : PrimeDivisor T, π.base Z.genericPoint = genericPoint U →
      (D : PrimeDivisor T → ℤ) Z = 0 := by
    intro Z hZ
    obtain ⟨m, hm, hmσ⟩ := hσh Z.genericPoint hZ
    rw [hDdef]
    show orderOfVanishingMeromorphic T L (meromorphicSectionOfGenericStalk T L σ) hs Z = 0
    rw [orderOfVanishingMeromorphic_eq_ord_of_isCoordinateAt L _ hs Z σ rfl 1
      ⟨m, hm, by rw [one_smul, hmσ]⟩]
    rw [Scheme.ord_eq_iff Z.coheight_genericPoint one_ne_zero, map_one]
    simp
  obtain ⟨M, hM, y, hy⟩ := h.divisor_mem D hDvert
  refine ⟨M, hM, y, ?_⟩
  haveI : IsNormal T := h.isNormal_T
  apply picardToWeilDivisorClassGroup_injective T
  show pullbackChern π y = _
  rw [hy]
  exact ((map_nsmul (picardToWeilDivisorClassGroup T) M (T.picardClass L hL)).trans
    (congrArg (M • ·) hc1)).symm

/-- **N1, up to torsion in `Pic U`.** A class of `Pic T` trivial on the generic fibre has a positive
multiple which is the pullback of a class of `Pic U`. -/
theorem SettingPn.exists_pullback_of_ker (h : SettingPn k m U T j π) [IsIntegral T] [IsNoetherian T]
    [IsIntegral U] [IsLocallyNoetherian U] (x : T.picardGroup)
    (hx : Stacks.SheafOfModules.pullbackPicardHom
      (pullback.fst π (U.fromSpecStalk (genericPoint U))) x = 0) :
    ∃ M : ℕ, 0 < M ∧ ∃ y : U.picardGroup,
      Stacks.SheafOfModules.pullbackPicardHom π y = M • x := by
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq T.presheaf T.ringCatIsSheaf x
  exact h.exists_pullback_of_ker_aux L hL hx

end KLOS.Ji

end
