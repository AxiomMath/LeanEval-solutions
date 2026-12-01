module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIPowIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIMonomial
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Vanish
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.PullbackUniverse
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Sigma
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Base

set_option maxSynthPendingDepth 3

/-!
# Restriction data for the complete-intersection assembly (`ci_restriction_data`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Ji.CIA

theorem range_zeroScheme_subschemeι' {S : Scheme.{u}} (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s : Γ(L, ⊤)) :
    Set.range (Stacks.Chow.zeroSchemeOfSection S L s).subschemeι = zeroSetOf L s := by
  rw [KLOS.Lsim.zeroSetOf_eq_supportSet']
  ext x
  rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
  exact Iff.of_eq (congrArg (x ∈ ·) (Stacks.Chow.zeroSchemeOfSection S L s).range_subschemeι)


theorem resSec_add' {W X : Scheme.{u}} (ι : W ⟶ X) (M : X.Modules) (s t : Γ(M, ⊤)) :
    resSec ι M (s + t) = resSec ι M s + resSec ι M t := by
  have h := fun a => Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection ι M a
  have e : ∀ a, resSec ι M a = AlgebraicGeometry.pullbackGlobalSections ι M a := fun a => (h a).symm
  rw [e, e, e]
  exact map_add (ConcreteCategory.hom (AlgebraicGeometry.pullbackGlobalSections ι M)) s t

theorem resSec_algebraMap_smul' {X Zs : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (ι : Zs ⟶ X) (M : X.Modules) (u : k) (s : Γ(M, ⊤)) :
    resSec ι M (algebraMapΓ f u • s) = algebraMapΓ (ι ≫ f) u • resSec ι M s := by
  rw [KLOS.Lsim.resSec_smul]
  congr 1

theorem zeroSetOf_resSec' {W X : Scheme.{u}} (ι : W ⟶ X) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (s : Γ(M, ⊤)) :
    zeroSetOf ((Scheme.Modules.pullback ι).obj M) (resSec ι M s) = ι ⁻¹' zeroSetOf M s := by
  unfold zeroSetOf
  rw [← KLOS.Serre.preimage_nv_resSec]
  rfl



variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- The comparison `ι^*(A^{ad}) ≅ ((ι^* A^a))^{⊗ d}`. -/
def restrictPowIso (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (a d : ℕ) {Z : Scheme.{u}}
    (ι : Z ⟶ X) :
    (Scheme.Modules.pullback ι).obj (tpow X A (a * d)) ≅
      tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ) :=
  (Scheme.Modules.pullback ι).mapIso (tpow_iso_tensorPow A a d).some ≪≫
    Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι (tpow X A a) d

variable (f) in
/-- The restriction map is `k`-linear. -/
def restrictLin (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (a d : ℕ) {Z : Scheme.{u}}
    (ι : Z ⟶ X)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      (Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ))] :
    letI := kModule f (tpow X A (a * d))
    Γ(tpow X A (a * d), ⊤) →ₗ[k]
        Stacks.Bertini.globalSections k (ι ≫ f)
          (Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ)) :=
  letI := kModule f (tpow X A (a * d))
  { toFun := fun t => (restrictPowIso A a d ι).hom.val.app (Opposite.op ⊤) (resSec ι _ t)
    map_add' := fun s t => by
      rw [resSec_add']
      exact map_add (ConcreteCategory.hom ((restrictPowIso A a d ι).hom.val.app (Opposite.op ⊤))) _ _
    map_smul' := fun c t => by
      have h := resSec_algebraMap_smul' f ι (tpow X A (a * d)) c t
      have h2 := ((restrictPowIso A a d ι).hom.val.app (Opposite.op ⊤)).hom.map_smul
        (algebraMapΓ (ι ≫ f) c) (resSec ι (tpow X A (a * d)) t)
      refine Eq.trans (congrArg (ConcreteCategory.hom ((restrictPowIso A a d ι).hom.val.app
        (Opposite.op ⊤))) h) ?_
      exact h2 }

theorem zeroSetOf_congr_iso' {Z : Scheme.{u}} {M N : Z.Modules} (e : M ≅ N) (s : Γ(M, ⊤)) :
    zeroSetOf N (e.hom.app ⊤ s) = zeroSetOf M s := by
  unfold zeroSetOf
  rw [Stacks.Ample.nonvanishingLocus_congr e s]

theorem zeroSetOf_iso_resSec {Z : Scheme.{u}} (ι : Z ⟶ X) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] {N : Z.Modules}
    (e : (Scheme.Modules.pullback ι).obj M ≅ N) (t : Γ(M, ⊤)) :
    zeroSetOf N (e.hom.app ⊤ (resSec ι M t)) = ι ⁻¹' zeroSetOf M t :=
  by
  have h1 := zeroSetOf_congr_iso' e (resSec ι M t)
  have h2 := zeroSetOf_resSec' ι M t
  rw [h1]
  exact h2

theorem range_zeroScheme_iso_resSec {Z : Scheme.{u}} (ι : Z ⟶ X) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] {N : Z.Modules}
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 N]
    (e : (Scheme.Modules.pullback ι).obj M ≅ N) (t : Γ(M, ⊤)) :
    Set.range ((Stacks.Divisors.zeroScheme Z N (e.hom.app ⊤ (resSec ι M t))).subschemeι ≫ ι) =
      Set.range ι ∩ zeroSetOf M t := by
  have hc : ∀ {W : Scheme.{u}} (g : W ⟶ Z), Set.range ⇑(g ≫ ι) = ι '' Set.range g := by
    intro W g
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨g w, ⟨w, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, rfl⟩
  have h1 : Set.range (Stacks.Divisors.zeroScheme Z N (e.hom.app ⊤ (resSec ι M t))).subschemeι =
      zeroSetOf N (e.hom.app ⊤ (resSec ι M t)) := by
    have e' := Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme Z N (e.hom.app ⊤ (resSec ι M t))
    have r := range_zeroScheme_subschemeι' N (e.hom.app ⊤ (resSec ι M t))
    rw [e'] at r
    exact r
  rw [hc, h1, zeroSetOf_iso_resSec, Set.image_preimage_eq_inter_range, Set.inter_comm]

theorem resSec_eq_pullbackGlobalSections {Z : Scheme.{u}} (ι : Z ⟶ X) (M : X.Modules)
    (s : Γ(M, ⊤)) : resSec ι M s = AlgebraicGeometry.pullbackGlobalSections ι M s :=
  (Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection ι M s).symm

/-- A very ample module stays very ample on a closed subscheme, with the restricted sections. -/
theorem restrict_veryAmple_data {M : X.Modules}
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (hM : IsVeryAmpleModule f M) {Z : Scheme.{u}} (ι : Z ⟶ X) [IsClosedImmersion ι] :
    ∃ (N : ℕ) (s : Fin (N + 1) → Γ(M, ⊤))
      (hs' : Stacks.ProjectiveFromSections.GeneratesStalks (fun i => resSec ι M (s i))),
      IsClosedImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver
        (fun i => resSec ι M (s i)) hs' (ι ≫ f)) := by
  obtain ⟨N, s, hs, hci⟩ := hM
  have hs' : Stacks.ProjectiveFromSections.GeneratesStalks (fun i => resSec ι M (s i)) := by
    have := AlgebraicGeometry.generatesStalks_pullbackGlobalSections' ι M s hs
    simpa only [resSec_eq_pullbackGlobalSections] using this
  refine ⟨N, s, hs', ?_⟩
  have hc := Stacks.ProjectiveFromSections.comp_toProjectiveSpaceOver (u := 𝟙 _) s hs f
    (g := ι) (f' := ι ≫ f) (by simp) (by simpa only [resSec_eq_pullbackGlobalSections] using hs')
  simp only [resSec_eq_pullbackGlobalSections] at hs' ⊢
  rw [AlgebraicGeometry.projectiveSpaceOverMap_id, Category.comp_id] at hc
  rw [hc]
  infer_instance

/-- (naturality of `resSec`) -/
theorem resSec_naturality {Z : Scheme.{u}} (ι : Z ⟶ X) {M N : X.Modules} (φ : M ⟶ N)
    (x : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback ι).map φ).app ⊤ (resSec ι M x) = resSec ι N (φ.app ⊤ x) := by
  have h := (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.naturality φ
  exact (congr($(congrArg (fun k => Scheme.Modules.Hom.app k ⊤) h) x)).symm

/-- (compatibility of the pullback comparison with monomials) Every monomial in the restricted
sections `ι^* sᵢ` is the image, under the comparison `ι^*(M^{⊗ d}) ≅ (ι^*M)^{⊗ d}`, of the
restriction of a monomial in `s`. -/
theorem pullbackTensorPow_exists_monomial {Z : Scheme.{u}} (ι : Z ⟶ X) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] {N : ℕ}
    (s : Fin (N + 1) → Γ(M, ⊤)) (d : ℕ)
    (u : Γ(tensorPowModule Z ((Scheme.Modules.pullback ι).obj M) (d : ℤ), ⊤))
    (hu : IsMonomial (fun i => resSec ι M (s i)) d u) :
    ∃ u₀ : Γ(tensorPowModule X M (d : ℤ), ⊤), IsMonomial s d u₀ ∧
      u = ConcreteCategory.hom ((Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι M d).hom.val.app
        (Opposite.op ⊤)) (resSec ι (tensorPowModule X M (d : ℤ)) u₀) :=
  pullbackTensorPow_exists_monomial' M ι s d u hu

theorem veronese_le_range_restrictLin (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (a d : ℕ) {Z : Scheme.{u}}
    (ι : Z ⟶ X)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      (Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ))]
    {N : ℕ} (s : Fin (N + 1) → Γ(tpow X A a, ⊤)) :
    letI := kModule f (tpow X A (a * d))
    Veronese (ι ≫ f) (fun i => resSec ι (tpow X A a) (s i)) d ≤
      LinearMap.range (restrictLin f A a d ι) := by
  letI := kModule f (tpow X A (a * d))
  refine Submodule.span_le.2 ?_
  rintro t ⟨u, hu, ht⟩
  obtain ⟨u₀, hu₀, hu₀'⟩ := pullbackTensorPow_exists_monomial ι (tpow X A a) s d u hu
  subst ht
  let e := (tpow_iso_tensorPow A a d).some
  refine ⟨e.inv.app ⊤ u₀, ?_⟩
  have h := resSec_naturality ι e.hom (e.inv.app ⊤ u₀)
  have h2 : e.hom.app ⊤ (e.inv.app ⊤ u₀) = u₀ :=
    congrArg (fun φ : tensorPowModule X (tpow X A a) (d : ℤ) ⟶ tensorPowModule X (tpow X A a) (d : ℤ) =>
      φ.app ⊤ u₀) e.inv_hom_id
  rw [h2] at h
  rw [hu₀']
  change ConcreteCategory.hom ((Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι
      (tpow X A a) d).hom.val.app (Opposite.op ⊤))
    (((Scheme.Modules.pullback ι).map e.hom).app ⊤ (resSec ι _ (e.inv.app ⊤ u₀))) = _
  rw [h]

/-- **Restriction data** (proved copy of `ci_restriction_data` of `CIAssembly`, same statement). -/
theorem ci_restriction_data' (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (a : ℕ) (ha : 0 < a)
    (hAa : IsVeryAmpleModule f (tpow X A a)) (d : ℕ) (hd : 1 ≤ d) {Z : Scheme.{u}}
    (ι : Z ⟶ X) [IsClosedImmersion ι]
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      (Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ))] :
    letI := kModule f (tpow X A (a * d))
    ∃ r : Γ(tpow X A (a * d), ⊤) →ₗ[k]
        Stacks.Bertini.globalSections k (ι ≫ f)
          (Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ)),
      Ji.ContainsVeronese (ι ≫ f) ((Scheme.Modules.pullback ι).obj (tpow X A a)) d (LinearMap.range r) ∧
      ∀ t : Γ(tpow X A (a * d), ⊤),
        Set.range ((Stacks.Divisors.zeroScheme Z
          (Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ))
          ((r t : Stacks.Bertini.globalSections k (ι ≫ f)
            (Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ))) :
            Γ(Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ), ⊤))).subschemeι ≫ ι)
          = Set.range ι ∩ zeroSetOf (tpow X A (a * d)) t := by
  obtain ⟨N, s, hs', hci⟩ := restrict_veryAmple_data hAa ι
  refine ⟨restrictLin f A a d ι, ⟨N, fun i => resSec ι _ (s i), hs', hci,
    veronese_le_range_restrictLin (f := f) A a d ι s⟩, fun t => ?_⟩
  exact range_zeroScheme_iso_resSec ι (tpow X A (a * d)) (restrictPowIso A a d ι) t

end KLOS.Ji.CIA

end
