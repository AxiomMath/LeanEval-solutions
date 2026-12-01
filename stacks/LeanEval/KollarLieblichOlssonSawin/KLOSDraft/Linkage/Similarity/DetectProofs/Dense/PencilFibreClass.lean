module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilFibreAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilNeron
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankGeo
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankA

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The fibre relation with its class in `Cl(V)` (`PencilData.fibre_class`)

The same decomposition `Z(s_{u₁}) = I_b^μ`, `Z(s₀) = ∏ I_{cᵢ}^{eᵢ}` on the regular locus `V` that
gives the multiplicity identities of `fibre_aux` also gives the relation `μ [b] = Σ eᵢ [cᵢ]` in
`Cl(V)`, because both sections are sections of the same invertible sheaf.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.SheafOfModules

universe u

namespace KLOS.Lsim.Dense

attribute [local instance] schemePicardGroupAddCommGroup

section

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  {gS : S ⟶ Spec (.of K)} {W : Type u}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {c : Option W → CodimOne S}

/-- `divClassV V B` is the class of the prime divisor of `V` corresponding to `B`. -/
theorem divClassV_eq_toWeilDivisor [IsNormal S] [IsNoetherian S] (V : S.Opens)
    (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)})
    [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme] (B : CodimOne S) :
    divClassV V B = (((codimOneEquivV V hV B).toWeilDivisor : WeilDivisor V.toScheme) :
      weilDivisorClassGroup V.toScheme) := by
  unfold divClassV
  congr 1
  apply Subtype.ext
  funext W'
  rw [OpenWeilRestriction.restrictWeil_apply, OpenWeilRestriction.primeWeil_apply]
  have hmap : OpenWeilRestriction.primeDivisorMap V.ι (codimOneEquivV V hV B) =
      codimOneEquivPrimeDivisor S B :=
    PrimeDivisor.genericPoint_injective (by
      rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
      simp)
  by_cases h : W' = codimOneEquivV V hV B
  · subst h
    rw [hmap, if_pos rfl, PrimeDivisor.toWeilDivisor_val_self]
  · rw [PrimeDivisor.toWeilDivisor_val_of_ne h, if_neg]
    intro h'
    apply h
    apply OpenWeilRestriction.primeDivisorMap_injective V.ι
    rw [h', hmap]

/-- **Fibre relation in `Cl(V)`** (the proof of `PencilData.fibre_class`). -/
theorem PencilData.fibre_class_aux [Fintype W] [IsNoetherian S] (hS : NPVar S K gS)
    (P : PencilData gS L s₀ s₁ c)
    [IsIntegral P.V.toScheme] [IsLocallyNoetherian P.V.toScheme] :
    ∃ (μ : ℕ) (e : Option W → ℕ), 0 < μ ∧
      μ • divClassV P.V P.b = ∑ i, e i • divClassV P.V (c i) ∧
      ∀ u (hu : u ∈ P.G), u ≠ P.u₁ → ∀ y : KLOS.pencilMember L s₀ s₁ u gS,
        memι gS L s₀ s₁ u y ∈ Set.range P.p →
          μ * (intersMult (memι gS L s₀ s₁ u) y P.b.1).toNat =
            ∑ i, e i * (intersMult (memι gS L s₀ s₁ u) y (c i).1).toNat := by
  classical
  haveI : IsNormal S := KLOS.isNormal_of_isNormalScheme hS.normal
  haveI : IsProper gS := hS.isProper
  haveI : CompactSpace S := (quasiCompact_iff_compactSpace gS).mp inferInstance
  set V := P.V with hVdef
  haveI : IsNoetherian V.toScheme := isNoetherian_opens V
  have hY := KLOS.Lsim.ufd_stalk V P.hV
  set M := (Scheme.Modules.pullback V.ι).obj L with hM
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible V.toScheme.sheaf.obj
    V.toScheme.ringCatSheaf.property M := inferInstance
  set e := KLOS.Lsim.codimOneEquivV V P.hV with he_def
  have hgen : ∀ b : CodimOne S, V.ι (e b).genericPoint = b.1 :=
    KLOS.Lsim.ι_genericPoint_codimOneEquivV V P.hV
  have hcl : ∀ b : CodimOne S, closure {(e b).genericPoint} = V.ι ⁻¹' closure {b.1} := by
    intro b
    rw [V.ι.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton,
      hgen]
  let t : K → Γ(M, ⊤) := fun w =>
    ConcreteCategory.hom (pullbackGlobalSections V.ι L) (KLOS.pencilSec L s₀ s₁ w gS)
  have hzs : ∀ w, zeroSetOf M (t w) = V.ι ⁻¹' zeroSetOf L (KLOS.pencilSec L s₀ s₁ w gS) :=
    fun w => Rk.zeroSetOf_pbs V.ι L _
  have hZ : ∀ w, Stacks.Divisors.zeroScheme V.toScheme M (t w) =
      (Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ w gS)).comap V.ι :=
    fun w => Stacks.Divisors.zeroScheme_pullback V.ι L _
  -- the divisor `b` lies in `V`
  have hbV : P.b.1 ∈ (V : Set S) := by
    have hdvr : IsDiscreteValuationRing (S.presheaf.stalk P.b.1) :=
      Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk P.b.2
    rw [P.hV]
    exact (inferInstance : IsRegularLocalRing (S.presheaf.stalk P.b.1))
  have hηV : genericPoint S ∈ V :=
    ((genericPoint_spec S).mem_open_set_iff V.isOpen).2 ⟨_, trivial, hbV⟩
  -- `t 0 ≠ 0`
  have ht0 : t 0 ≠ 0 := by
    intro h0
    have h1 : zeroSetOf M (t 0) = Set.univ := by
      rw [h0]; simp [zeroSetOf]
    have h2 : (⟨genericPoint S, hηV⟩ : V.toScheme) ∈ zeroSetOf M (t 0) := by rw [h1]; trivial
    rw [hzs 0] at h2
    have h3 : genericPoint S ∈ zeroSetOf L (KLOS.pencilSec L s₀ s₁ 0 gS) := h2
    rw [pencilSec_zero, P.zero_eq] at h3
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h3
    exact Rk.genericPoint_notMem_closure_codimOne (c i) hi
  have ht1 : t P.u₁ ≠ 0 := by
    intro h0
    have h1 : zeroSetOf M (t P.u₁) = Set.univ := by
      rw [h0]; simp [zeroSetOf]
    have h2 : (⟨genericPoint S, hηV⟩ : V.toScheme) ∈ zeroSetOf M (t P.u₁) := by rw [h1]; trivial
    rw [hzs] at h2
    have h3 : genericPoint S ∈ zeroSetOf L (KLOS.pencilSec L s₀ s₁ P.u₁ gS) := h2
    rw [← P.b_eq] at h3
    exact Rk.genericPoint_notMem_closure_codimOne P.b h3
  -- decomposition on `V`
  obtain ⟨a, ha⟩ := Rk.zeroScheme_eq_prod hY (fun i => e (c i)) M (t 0) ht0 (by
    intro x hx
    rw [hzs 0, Set.mem_preimage, pencilSec_zero, P.zero_eq] at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨i, by rw [hcl]; exact hi⟩)
  obtain ⟨μ, hμ⟩ := Rk.zeroScheme_eq_pow hY (e P.b) M (t P.u₁) ht1 (by
    intro x hx
    rw [hzs, Set.mem_preimage, ← P.b_eq] at hx
    rw [hcl]; exact hx)
  have hμpos : 0 < μ := by
    rcases Nat.eq_zero_or_pos μ with h0 | h0
    · exfalso
      subst h0
      have hq1 : P.b.1 ∈ zeroSetOf L (KLOS.pencilSec L s₀ s₁ P.u₁ gS) := by
        rw [← P.b_eq]; exact subset_closure rfl
      have hz : (⟨P.b.1, hbV⟩ : V.toScheme) ∈ zeroSetOf M (t P.u₁) := by
        rw [hzs]; exact hq1
      have h := KLOS.Lsim.zeroSetOf_eq_supportSet' M (t P.u₁)
      rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme, hμ, pow_zero] at h
      rw [h] at hz
      simp at hz
      have hz' : (⟨P.b.1, hbV⟩ : V.toScheme) ∈ (⊤ : V.toScheme.IdealSheafData).supportSet := hz
      rw [Rk.supportSet_top_eq] at hz'
      exact hz'
    · exact h0
  -- the class relation
  have hcl1 := weilDivisorClass_of_zeroScheme_eq_prod hY (fun _ : Unit => e P.b)
    (fun _ _ _ => rfl) Finset.univ (fun _ => μ) M (t P.u₁) ht1 (by simpa using hμ)
  have hcl0 := weilDivisorClass_of_zeroScheme_eq_prod hY (fun i => e (c i))
    (e.injective.comp P.c_inj) a.support (fun i => a i) M (t 0) ht0 (by
      rw [ha]; rfl)
  have hcls : μ • divClassV V P.b = ∑ i, a i • divClassV V (c i) := by
    have hEq := hcl1.symm.trans hcl0
    simp only [divClassV_eq_toWeilDivisor V P.hV]
    have h3 := hEq
    change QuotientAddGroup.mk' (principalWeilDivisors V.toScheme) _ =
      QuotientAddGroup.mk' (principalWeilDivisors V.toScheme) _ at h3
    have h5 : ∑ i, (a i) • (QuotientAddGroup.mk' (principalWeilDivisors V.toScheme))
          (e (c i)).toWeilDivisor =
        ∑ i ∈ a.support, (a i) • (QuotientAddGroup.mk' (principalWeilDivisors V.toScheme))
          (e (c i)).toWeilDivisor := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      rw [Finsupp.notMem_support_iff.1 hi]; simp
    simp only [map_sum, map_zsmul, Finset.univ_unique, Finset.sum_singleton,
      Finset.sum_const, Finset.card_univ, Fintype.card_unique] at h3
    change μ • QuotientAddGroup.mk' (principalWeilDivisors V.toScheme) _ =
      ∑ x, a x • QuotientAddGroup.mk' (principalWeilDivisors V.toScheme) _
    rw [h5]
    simpa [natCast_zsmul] using h3
  refine ⟨μ, fun i => a i, hμpos, hcls, fun u hu hne y hy => ?_⟩
  haveI := (P.hG u hu).1
  haveI := (P.hG u hu).2.1
  haveI := (P.hG u hu).2.2.1
  have hu0 : u ≠ 0 := fun h => P.zero_notMem (h ▸ hu)
  have hCV := (P.hG u hu).2.2.2
  set ι := memι gS L s₀ s₁ u with hι
  haveI hYint : IsIntegral V.toScheme := KLOS.Lsim.isIntegral_V V P.hV
  set g := liftV V ι hCV with hg
  have hfac : g ≫ V.ι = ι := IsOpenImmersion.lift_fac _ _ _
  haveI : IsClosedImmersion (g ≫ V.ι) := by rw [hfac]; infer_instance
  haveI : IsClosedImmersion g := IsClosedImmersion.of_comp g V.ι
  haveI : CompactSpace (KLOS.pencilMember L s₀ s₁ u gS) :=
    (memι gS L s₀ s₁ u).isClosedEmbedding.compactSpace
  have hJ0 : (a.prod fun i n => (e (c i)).idealSheaf ^ n).comap g =
      (Stacks.Chow.zeroSchemeOfSection S L s₀).comap ι := by
    rw [← ha, hZ 0, pencilSec_zero, ← Scheme.IdealSheafData.comap_comp, hfac]
  have hJ1 : ((e P.b).idealSheaf ^ μ).comap g =
      (Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ P.u₁ gS)).comap ι := by
    rw [← hμ, hZ, ← Scheme.IdealSheafData.comap_comp, hfac]
  have hEq : ((e P.b).idealSheaf ^ μ).comap g =
      (a.prod fun i n => (e (c i)).idealSheaf ^ n).comap g := by
    rw [hJ1, hJ0]
    exact Rk.comap_zeroScheme_pencil_eq gS L s₀ s₁ u P.u₁ hu0 (Ne.symm hne)
  have hnot_c : ∀ i, ¬ Set.range ι ⊆ closure {(c i).1} := fun i =>
    Rk.not_range_subset P u hu 0 hu0 _ (by
      rw [pencilSec_zero, P.zero_eq]
      exact Set.subset_iUnion (fun i => closure {(c i).1}) i)
  have hnot_b : ¬ Set.range ι ⊆ closure {P.b.1} :=
    Rk.not_range_subset P u hu P.u₁ hne _ P.b_eq.le
  have hD : ∀ i, g (genericPoint (KLOS.pencilMember L s₀ s₁ u gS)) ∉
      closure {((fun i => e (c i)) i).genericPoint} := fun i =>
    KLOS.Lsim.genericPoint_not_mem_closure_of_comp V.ι g ι hfac _ (by rw [hgen]; exact hnot_c i)
  have hDb : ∀ _ : Unit, g (genericPoint (KLOS.pencilMember L s₀ s₁ u gS)) ∉
      closure {((fun _ : Unit => e P.b) ()).genericPoint} := fun _ =>
    KLOS.Lsim.genericPoint_not_mem_closure_of_comp V.ι g ι hfac _ (by rw [hgen]; exact hnot_b)
  obtain ⟨q, hq⟩ := hy
  have hclosed : IsClosed ({y} : Set (KLOS.pencilMember L s₀ s₁ u gS)) :=
    (memι gS L s₀ s₁ u).isClosedEmbedding.isClosed_iff_image_isClosed.2 (by
      rw [Set.image_singleton, ← hq]; exact P.p_closed q)
  have hyc := Rk.coheight_eq_one_of_isClosed (memι gS L s₀ s₁ u ≫ gS) y hclosed
  have hlen1 := Rk.length_comap_prod hY g (fun i => e (c i)) a hD y hyc
  have hlen2 := Rk.length_comap_prod hY g (fun _ : Unit => e P.b) (Finsupp.single () μ) hDb y hyc
  rw [Finsupp.prod_single_index (by simp), hEq] at hlen2
  rw [hlen1] at hlen2
  have hI : ∀ b : CodimOne S, intersMult g y (e b).genericPoint = intersMult ι y b.1 := by
    intro b
    have := KLOS.Lsim.intersMult_comp_openImmersion V.ι g y (e b).genericPoint
    rw [hfac, hgen] at this
    exact this.symm
  simp only [hI] at hlen2
  rw [Finsupp.support_single_ne_zero () hμpos.ne', Finset.sum_singleton, Finsupp.single_eq_same]
    at hlen2
  rw [← hlen2]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.1 hi, zero_mul]

end

end KLOS.Lsim.Dense

end
