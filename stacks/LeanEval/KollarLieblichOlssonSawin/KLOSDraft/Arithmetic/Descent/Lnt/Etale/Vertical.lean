module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Num
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LatticeLemma
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.OpenRestriction
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassBijective
public import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization

set_option maxSynthPendingDepth 3

/-!
# F4: `Pic(S)/ℓ` is finite when `Pic(T)/ℓ` is
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.Neron KLOS.Descent

universe u

namespace KLOS.Descent.Lnt.Vertical

/-- The map `A/ℓ → B/ℓ` induced by an additive map. -/
def quotMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (ℓ : ℕ) :
    (A ⧸ mulRange A ℓ) →+ (B ⧸ mulRange B ℓ) :=
  (Submodule.mapQ _ _ φ.toIntLinearMap (by
    rintro _ ⟨y, rfl⟩
    exact ⟨φ y, by simp⟩)).toAddMonoidHom

theorem quotMap_mk {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (ℓ : ℕ) (a : A) :
    quotMap φ ℓ (Submodule.Quotient.mk a) = Submodule.Quotient.mk (φ a) := rfl

theorem quotMap_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    (hφ : Function.Surjective φ) (ℓ : ℕ) : Function.Surjective (quotMap φ ℓ) := by
  intro q
  induction q using Submodule.Quotient.induction_on with | _ z
  obtain ⟨w, rfl⟩ := hφ z
  exact ⟨Submodule.Quotient.mk w, rfl⟩

/-- Group theory: a surjection with finitely generated kernel pulls back finiteness of `/ℓ`. -/
theorem finite_quot_of_surj_ker_fg {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (hφ : Function.Surjective φ) (hker : φ.ker.FG) (ℓ : ℕ) (hℓ : ℓ ≠ 0)
    (hB : Finite (B ⧸ mulRange B ℓ)) : Finite (A ⧸ mulRange A ℓ) := by
  classical
  set ψ := quotMap φ ℓ with hψ
  have hψs : Function.Surjective ψ := quotMap_surjective φ hφ ℓ
  -- the image `M` of the kernel in `A/ℓ`
  let mk : A →+ (A ⧸ mulRange A ℓ) := (Submodule.mkQ _).toAddMonoidHom
  let M : AddSubgroup (A ⧸ mulRange A ℓ) := φ.ker.map mk
  have hMfin : Finite M := by
    obtain ⟨S, hS⟩ := AddSubgroup.isAddFG_iff.1 hker
    have hfg : M.FG := AddSubgroup.isAddFG_iff.2 ⟨S.image mk, by
      rw [Finset.coe_image, ← AddMonoidHom.map_closure, hS]⟩
    haveI : AddGroup.FG M := (AddGroup.fg_iff_addSubgroup_fg M).mpr hfg
    refine AddCommGroup.finite_of_fg_torsion M ?_
    intro x
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨ℓ, Nat.pos_of_ne_zero hℓ, ?_⟩
    obtain ⟨q, hq⟩ := x
    induction q using Submodule.Quotient.induction_on with | _ a
    refine Subtype.ext ?_
    show ℓ • (Submodule.Quotient.mk a : A ⧸ mulRange A ℓ) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨a, by simp⟩
  have hker_le : ψ.ker ≤ M := by
    intro q hq
    induction q using Submodule.Quotient.induction_on with | _ a
    rw [AddMonoidHom.mem_ker, hψ, quotMap_mk, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨b, hb⟩ := hq
    obtain ⟨a', rfl⟩ := hφ b
    refine ⟨a - (ℓ : ℤ) • a', ?_, ?_⟩
    · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_zsmul]
      simpa [sub_eq_zero] using hb.symm
    · show Submodule.Quotient.mk (a - (ℓ : ℤ) • a') = Submodule.Quotient.mk a
      rw [Submodule.Quotient.eq]
      exact ⟨-a', by simp⟩
  haveI : Finite ψ.ker := Finite.of_injective
    (fun x : ψ.ker => (⟨x.1, hker_le x.2⟩ : M)) (fun x y h => Subtype.ext (by simpa using h))
  haveI : Finite ((A ⧸ mulRange A ℓ) ⧸ ψ.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψs).symm.toEquiv
  exact Finite.of_addSubgroup_quotient ψ.ker

/-- `Pic ≃ Cl` transports finiteness of `/ℓ`. -/
theorem finite_quot_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (ℓ : ℕ) (h : Finite (A ⧸ mulRange A ℓ)) : Finite (B ⧸ mulRange B ℓ) :=
  haveI := h
  Finite.of_surjective _ (quotMap_surjective (e : A →+ B) e.surjective ℓ)

section
open AlgebraicGeometry.OpenWeilRestriction

variable {S T : Scheme.{u}} (ι : T ⟶ S) [IsOpenImmersion ι] [IsIntegral S] [Nonempty T]

theorem isDominant_of_isOpenImmersion' : IsDominant ι :=
  ⟨ι.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩

include ι in
theorem isNoetherian_of_isOpenImmersion [IsNoetherian S] : IsNoetherian T := by
  haveI := isLocallyNoetherian_of_isOpenImmersion ι
  haveI : CompactSpace T := ⟨by
    have := QuasiCompact.isCompact_preimage (f := ι) Set.univ isOpen_univ isCompact_univ
    simpa using this⟩
  exact AlgebraicGeometry.IsNoetherian.mk

include ι in
theorem isRegular_of_isOpenImmersion (hS : IsRegular S) : IsRegular T := by
  obtain ⟨hN, hreg⟩ := ((isRegular_tfae S).out 1 2).mp hS
  have hN' : IsLocallyNoetherian T := isLocallyNoetherian_of_isOpenImmersion ι
  have hreg' : ∀ x : T, IsRegularLocalRing (T.presheaf.stalk x) := fun x => by
    have e : S.presheaf.stalk (ι x) ≃+* T.presheaf.stalk x :=
      (@asIso _ _ _ _ (ι.stalkMap x)
        (IsOpenImmersion.instIsIsoCommRingCatStalkMap ι x)).commRingCatIsoToRingEquiv
    exact @IsRegularLocalRing.of_ringEquiv _ _ (hreg (ι x)) _ _ e
  exact ((isRegular_tfae T).out 1 2).mpr (And.intro hN' hreg')

/-- `Pic(X) ≃ Cl(X)` for regular integral `X`. -/
theorem nonempty_pic_addEquiv_cl (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] (hX : IsRegular X) :
    Nonempty (Pic X ≃+ weilDivisorClassGroup X) := by
  obtain ⟨-, hreg⟩ := ((isRegular_tfae X).out 1 2).mp hX
  have hUFD : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := fun x =>
    haveI := hreg x
    IsRegularLocalRing.uniqueFactorizationMonoid _
  haveI : IsNormal X := isNormal_of_isRegular X hX
  exact ⟨picardEquivWeilDivisorClassGroup X (picardToWeilDivisorClassGroup_surjective hUFD)⟩

open Order TopologicalSpace in
/-- A proper closed subset of a Noetherian integral scheme contains only finitely many points of
codimension one. -/
theorem finite_coheight_one_of_isClosed [IsIntegral S] [IsNoetherian S] {C : Set S}
    (hC : IsClosed C) (hne : C ≠ Set.univ) : {x : S | coheight x = 1 ∧ x ∈ C}.Finite := by
  classical
  haveI : NoetherianSpace S := inferInstance
  haveI : NoetherianSpace C := NoetherianSpace.set C
  have hirr : ∀ Y : irreducibleComponents C, IsIrreducible (Subtype.val '' (Y.1 : Set C)) :=
    fun Y => Y.2.1.image _ continuous_subtype_val.continuousOn
  have hcl : ∀ Y : irreducibleComponents C, IsClosed (Subtype.val '' (Y.1 : Set C)) :=
    fun Y => hC.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ Y.2)
  let gen : irreducibleComponents C → S := fun Y => (hirr Y).genericPoint
  haveI : Finite (irreducibleComponents C) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  have hfin : (Set.range gen).Finite := Set.finite_range gen
  refine hfin.subset ?_
  rintro x ⟨hx1, hxC⟩
  let x' : C := ⟨x, hxC⟩
  let Y : irreducibleComponents C := ⟨irreducibleComponent x', irreducibleComponent_mem_irreducibleComponents x'⟩
  refine ⟨Y, ?_⟩
  have hxY : x ∈ Subtype.val '' (Y.1 : Set C) := ⟨x', mem_irreducibleComponent, rfl⟩
  have hspec := (hirr Y).isGenericPoint_genericPoint_closure
  rw [(hcl Y).closure_eq] at hspec
  have hηx : gen Y ⤳ x := hspec.specializes hxY
  by_contra hne'
  have hηS : genericPoint S ⤳ gen Y := (genericPoint_spec S).specializes (Set.mem_univ _)
  have hηne : gen Y ≠ genericPoint S := by
    intro h
    apply hne
    refine Set.eq_univ_of_univ_subset ?_
    have : Subtype.val '' (Y.1 : Set C) = Set.univ := by
      have h' : (hirr Y).genericPoint = genericPoint S := h
      rw [← hspec.def, h', (genericPoint_spec S).def]
    rw [← this]
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have h1 : x < gen Y := lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hηx, fun h' =>
    hne' (hηx.antisymm (Scheme.le_iff_specializes.mp h')).eq⟩
  have h2 : gen Y < genericPoint S := lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hηS, fun h' =>
    hηne (hηS.antisymm (Scheme.le_iff_specializes.mp h')).eq.symm⟩
  have c1 := coheight_add_one_le h1
  have c2 := coheight_add_one_le h2
  rw [hx1] at c1
  have h3 := (add_le_add_left c2 1).trans c1
  have h4 : (2 : ℕ∞) ≤ 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ coheight (genericPoint S) + (1 + 1) := le_add_self
      _ ≤ 1 := by rw [← add_assoc]; exact h3
  exact absurd h4 (by norm_num)

/-- Prime divisors of `S` not meeting `T` are finitely many. -/
theorem finite_primeDivisors_outside [IsIntegral S] [IsNoetherian S] : Set.Finite
    {Z : PrimeDivisor S | Z ∉ Set.range (primeDivisorMap ι)} := by
  have hC : IsClosed (Set.range ι)ᶜ := ι.isOpenEmbedding.isOpen_range.isClosed_compl
  have hne : (Set.range ι)ᶜ ≠ Set.univ := by
    intro h
    obtain ⟨t⟩ := ‹Nonempty T›
    have : ι t ∈ (Set.range ι)ᶜ := h ▸ Set.mem_univ _
    exact this ⟨t, rfl⟩
  refine ((finite_coheight_one_of_isClosed hC hne).preimage
    (PrimeDivisor.genericPoint_injective.injOn)).subset ?_
  intro Z hZ
  refine ⟨Z.coheight_genericPoint, ?_⟩
  rwa [Set.mem_compl_iff, ← mem_range_primeDivisorMap_iff]

/-- A regular scheme projective over a field is Noetherian. -/
theorem isNoetherian_of_regular_projective {k : Type u} [Field k] {f : S ⟶ Spec (.of k)}
    (hproj : KLOS.LeanEvalDefs.IsProjectiveHom f)
    (hS : IsRegular S) : IsNoetherian S := by
  haveI : IsLocallyNoetherian S := (((isRegular_tfae S).out 1 2).mp hS : _ ∧ _).1
  haveI : IsProper f := isProper_of_isProjectiveHom hproj
  haveI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace f
  exact AlgebraicGeometry.IsNoetherian.mk

include ι in
/-- **F4 (abstract).** -/
theorem finite_pic_quot_of_isOpenImmersion [IsNoetherian S] (hS : IsRegular S) (ℓ : ℕ) (hℓ : ℓ ≠ 0)
    (hfin : Finite (Pic T ⧸ mulRange (Pic T) ℓ)) : Finite (Pic S ⧸ mulRange (Pic S) ℓ) := by
  classical
  haveI : IsDominant ι := isDominant_of_isOpenImmersion' ι
  haveI : IsIntegral T := isIntegral_of_isOpenImmersion ι
  haveI : IsLocallyNoetherian S := (((isRegular_tfae S).out 1 2).mp hS : _ ∧ _).1
  have hT := isRegular_of_isOpenImmersion ι hS
  haveI : IsLocallyNoetherian T := (((isRegular_tfae T).out 1 2).mp hT : _ ∧ _).1
  haveI : IsNoetherian T := isNoetherian_of_isOpenImmersion ι
  obtain ⟨eS⟩ := nonempty_pic_addEquiv_cl S hS
  obtain ⟨eT⟩ := nonempty_pic_addEquiv_cl T hT
  have h1 : Finite (weilDivisorClassGroup T ⧸ mulRange (weilDivisorClassGroup T) ℓ) :=
    finite_quot_of_addEquiv eT ℓ hfin
  have hfinZ := finite_primeDivisors_outside ι
  have h2 : Finite (weilDivisorClassGroup S ⧸ mulRange (weilDivisorClassGroup S) ℓ) := by
    refine finite_quot_of_surj_ker_fg (restrictClass ι) (surjective_restrictClass ι) ?_ ℓ hℓ h1
    haveI : Fintype hfinZ.toFinset := inferInstance
    have hker := ker_restrictClass ι (ι := hfinZ.toFinset) (fun i => i.1)
      Subtype.val_injective (fun Z' => by simp)
    rw [hker]
    exact AddSubgroup.isAddFG_iff.2 ⟨Finset.univ.image fun i : hfinZ.toFinset =>
      ((primeWeil i.1 : WeilDivisor S) : weilDivisorClassGroup S), by
      simp [AddSubgroup.closure, Finset.coe_image]⟩
  exact finite_quot_of_addEquiv eS.symm ℓ h2

end

end KLOS.Descent.Lnt.Vertical

end
