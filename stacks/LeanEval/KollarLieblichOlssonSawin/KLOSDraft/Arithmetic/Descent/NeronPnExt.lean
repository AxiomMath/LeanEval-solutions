module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtPicU
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtPicV

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Néron over `ℙᵐ` for an arbitrary extension `K ⊇ k` (`neron_specialization_Pn_ext'`)

The induction on lines of `Ji/NeronLines.lean`, run with `SpecKerTorsionK` for a fixed extension
`K ⊇ k`; base case `neron_torsion_descent`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules
  KLOS.Ji KLOS.Descent.PnExt KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {U T : Scheme.{u}} {m : ℕ}

section Restrict

variable (K : Type u) [Field K] [Algebra k K]

/-- `K`-version of `pic_restrict_ker_torsion` (in the form of `pic_restrict_of_range`). -/
theorem pic_restrict_K (hm : 1 ≤ m) {j : U ⟶ Pn k m} {π : T ⟶ U} (h : SettingPn k m U T j π)
    (hPicK : ∀ x : (bcK K (j ≫ Pn.toSpec k m)).picardGroup, IsOfFinAddOrder x)
    (W : U.Opens) [Nonempty W] {sX : ((π ⁻¹ᵁ W : T.Opens) : Scheme.{u}) ⟶ Spec (.of k)}
    (hsX : (π ⁻¹ᵁ W).ι ≫ π ≫ j ≫ Pn.toSpec k m = sX) :
    ∀ x : (bcK K (π ≫ j ≫ Pn.toSpec k m)).picardGroup,
      pullbackPicardHom (bcMap K (π ⁻¹ᵁ W).ι hsX) x = 0 → IsOfFinAddOrder x := by
  obtain ⟨jK, hK⟩ := settingPn_bc_exists K h
  haveI := h.isOpenImmersion
  intro x hx
  have hsurj : Function.Surjective (pullback.fst (j ≫ Pn.toSpec k m) (specExt k K)).base := by
    have : Surjective (specExt k K) := by
      unfold specExt; infer_instance
    have h2 : Surjective (pullback.fst (j ≫ Pn.toSpec k m) (specExt k K)) :=
      MorphismProperty.of_isPullback (P := @Surjective)
        (IsPullback.of_hasPullback (j ≫ Pn.toSpec k m) (specExt k K)).flip this
    exact h2.surj
  haveI : Nonempty ((pullback.fst (j ≫ Pn.toSpec k m) (specExt k K) ⁻¹ᵁ W : (bcK K (j ≫ Pn.toSpec k m)).Opens)) := by
    obtain ⟨w⟩ := ‹Nonempty W›
    obtain ⟨y, hy⟩ := hsurj w.1
    exact ⟨⟨y, by simpa [hy] using w.2⟩⟩
  have hrange : Set.range (bcMap K (π ⁻¹ᵁ W).ι hsX).base =
      (pullback.fst (π ≫ j ≫ Pn.toSpec k m) (specExt k K)).base ⁻¹' Set.range (π ⁻¹ᵁ W).ι.base := by
    have sq := isPullback_bcMap K (π ⁻¹ᵁ W).ι hsX
    have e : bcMap K (π ⁻¹ᵁ W).ι hsX = sq.isoPullback.hom ≫
        pullback.snd (π ⁻¹ᵁ W).ι (pullback.fst (π ≫ j ≫ Pn.toSpec k m) (specExt k K)) :=
      sq.isoPullback_hom_snd.symm
    rw [e, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      (Scheme.Hom.surjective sq.isoPullback.hom).range_eq, Set.image_univ,
      Scheme.Pullback.range_snd]
  refine Ji.pic_restrict_of_range hm hK hPicK (bcMap K (π ⁻¹ᵁ W).ι hsX)
    (pullback.fst (j ≫ Pn.toSpec k m) (specExt k K) ⁻¹ᵁ W) ?_ x hx
  rw [hrange, Scheme.Opens.range_ι]
  ext z
  simp only [Set.mem_preimage, SetLike.mem_coe]
  have := congrArg (fun φ => φ.base z) (bcMap_fst K π (rfl : π ≫ j ≫ Pn.toSpec k m = π ≫ j ≫ Pn.toSpec k m))
  simp only [Scheme.Hom.comp_apply] at this
  show π.base _ ∈ W ↔ (pullback.fst (j ≫ Pn.toSpec k m) (specExt k K)).base _ ∈ W
  rw [← this]

end Restrict

/-- The inductive step of the `K`-version of `neron_core`. -/
theorem neron_core_step_K [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K] {n : ℕ} (hn : 1 ≤ n)
    (IH : ∀ {V Ta : Scheme.{u}} {ja : V ⟶ Pn k n} {πa : Ta ⟶ V}, SettingPn k n V Ta ja πa →
      (∀ x : V.picardGroup, IsOfFinAddOrder x) →
      (∀ x : (bcK K (ja ≫ Pn.toSpec k n)).picardGroup, IsOfFinAddOrder x) →
      ∃ v : RatPt (ja ≫ Pn.toSpec k n), SpecKerTorsionK (ja ≫ Pn.toSpec k n) πa v K)
    {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x)
    (hPicK : ∀ x : (bcK K (j ≫ Pn.toSpec k (n + 1))).picardGroup, IsOfFinAddOrder x) :
    ∃ u : RatPt (j ≫ Pn.toSpec k (n + 1)),
      SpecKerTorsionK (j ≫ Pn.toSpec k (n + 1)) π u K := by
  set G := genericLine hk hn h with hG
  letI : Algebra G.K (FractionRing (MvPolynomial (Fin n) K)) := fracAlgebra k K n
  obtain ⟨a, ha⟩ : ∃ a : RatPt (G.j1 ≫ P1.toSpec G.K),
      SpecKerTorsionK (G.j1 ≫ P1.toSpec G.K) G.π1 a (FractionRing (MvPolynomial (Fin n) K)) :=
    (neron_torsion_descent G.essFiniteType (FractionRing (MvPolynomial (Fin n) K))
      G.setting).nonempty
  obtain ⟨V, Ta, ja, πa, sa, σ, ιa, hS, hPicV, hpb, hcomm, hfib, hsa, hιa, ι, hι, hja⟩ :=
    exists_section' hk hn h a
  have hPicKV : ∀ x : (bcK K (ja ≫ Pn.toSpec k n)).picardGroup, IsOfFinAddOrder x := by
    subst hja; haveI := hι; exact picK_of_open_spec K ι
  obtain ⟨v, hv⟩ := IH hS hPicV hPicKV
  obtain ⟨u, e, he⟩ := hfib v
  have hσ : σ ≫ π ≫ j ≫ Pn.toSpec k (n + 1) = πa ≫ ja ≫ Pn.toSpec k n := by
    rw [← hsa, ← Category.assoc, hpb.w, Category.assoc]
  let σK := bcMap K σ hσ
  have hker : ∀ z : (bcK K (π ≫ j ≫ Pn.toSpec k (n + 1))).picardGroup,
      pullbackPicardHom σK z = 0 → IsOfFinAddOrder z := by
    intro z hz
    have hε : ιa ≫ πa ≫ ja ≫ Pn.toSpec k n = fibreStructure G.π1 a.1 ≫
        specExt k (FractionRing (MvPolynomial (Fin n) k)) := hιa
    let ε := bcGen (k := k) (k₁ := FractionRing (MvPolynomial (Fin n) k)) (K := K)
      (K₁ := FractionRing (MvPolynomial (Fin n) K)) ιa hε
    have hcomp : fibreKι (G.j1 ≫ P1.toSpec G.K) G.π1 a.1 a.2
        (FractionRing (MvPolynomial (Fin n) K)) ≫ muK K hk hn h = ε ≫ σK := by
      rw [fibreKι_eq_bcMap]
      exact bcMap_bcGen_eq (k₁ := FractionRing (MvPolynomial (Fin n) k))
        (K₁ := FractionRing (MvPolynomial (Fin n) K)) (K := K) (fibreι G.π1 a.1)
        (fibreι_comp (G.j1 ≫ P1.toSpec G.K) G.π1 a.1 a.2) G.ρ (genericLine_struct hk hn h) ιa hε
        σ hσ hcomm.symm
    have hw : IsOfFinAddOrder (pullbackPicardHom (muK K hk hn h) z) := by
      refine ha _ ?_
      exact pic_chain _ _ _ _ hcomp z hz
    exact genericLine_ker_torsion_K K hk hn h hPicK z hw
  refine ⟨u, fun x hx => ?_⟩
  have heS : e.hom ≫ fibreStructure π u.1 = fibreStructure πa v.1 := by
    rw [← fibreι_comp (j ≫ Pn.toSpec k (n + 1)) π u.1 u.2, ← Category.assoc, he, Category.assoc,
      hσ, fibreι_comp (ja ≫ Pn.toSpec k n) πa v.1 v.2]
  let eK := bcMap K e.hom heS
  have h1 : fibreKι (ja ≫ Pn.toSpec k n) πa v.1 v.2 K ≫ σK =
      eK ≫ fibreKι (j ≫ Pn.toSpec k (n + 1)) π u.1 u.2 K := by
    rw [fibreKι_eq_bcMap, fibreKι_eq_bcMap, bcMap_comp, bcMap_comp]
    exact bcMap_congr K he.symm _ _
  have hy : pullbackPicardHom (fibreKι (ja ≫ Pn.toSpec k n) πa v.1 v.2 K)
      (pullbackPicardHom σK x) = 0 := by
    exact pic_chain _ _ _ _ h1 x hx
  obtain ⟨N, hN, hNz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hv _ hy)
  refine isOfFinAddOrder_of_nsmul hN (hker _ ?_)
  rw [map_nsmul]; exact hNz

/-- **Core of Néron over `ℙᵐ` for `K ⊇ k`**: a good rational point exists. -/
theorem neron_core_K [CharZero k] (hk : Algebra.EssFiniteType ℚ k) (K : Type u) [Field K]
    [Algebra k K] (hm : 1 ≤ m) :
    ∀ {U T : Scheme.{u}} {j : U ⟶ Pn k m} {π : T ⟶ U}, SettingPn k m U T j π →
      (∀ x : U.picardGroup, IsOfFinAddOrder x) →
      (∀ x : (bcK K (j ≫ Pn.toSpec k m)).picardGroup, IsOfFinAddOrder x) →
      ∃ u : RatPt (j ≫ Pn.toSpec k m), SpecKerTorsionK (j ≫ Pn.toSpec k m) π u K := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro U T j π h _ _
    have h' : Setting k U T j π :=
      ⟨h.isOpenImmersion, h.nonempty, h.notSurjective, h.smooth, h.projective, h.connected⟩
    exact (neron_torsion_descent hk K h').nonempty
  | succ n hn ih =>
    intro U T j π h hPic hPicK
    exact neron_core_step_K hk K hn (fun h' hP' hPK' => ih h' hP' hPK') h hPic hPicK

/-- **Néron over `ℙᵐ` for an arbitrary extension `K ⊇ k`**: every nonempty open `W ⊆ U` contains
a rational point `u` such that `Ker(Pic T_K → Pic T_{u,K})` is torsion. -/
theorem neron_specialization_Pn_ext' [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K] (hm : 1 ≤ m) {j : U ⟶ Pn k m} {π : T ⟶ U}
    (h : SettingPn k m U T j π) (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x)
    (W : U.Opens) [Nonempty W] :
    ∃ u : RatPt (j ≫ Pn.toSpec k m), Set.range u.1.base ⊆ (W : Set U) ∧
      SpecKerTorsionK (j ≫ Pn.toSpec k m) π u K := by
  haveI := h.isOpenImmersion
  have hPicK : ∀ x : (bcK K (j ≫ Pn.toSpec k m)).picardGroup, IsOfFinAddOrder x :=
    picU_torsion_baseChange K hm hPic
  obtain ⟨hS, hPicW⟩ := h.restrict hPic W
  have hPicKW : ∀ x : (bcK K ((W.ι ≫ j) ≫ Pn.toSpec k m)).picardGroup, IsOfFinAddOrder x :=
    picU_torsion_baseChange K hm hPicW
  obtain ⟨u', hu'⟩ := neron_core_K hk K hm hS hPicW hPicKW
  have hu2 : (u'.1 ≫ W.ι) ≫ j ≫ Pn.toSpec k m = 𝟙 _ := by
    have := u'.2
    simpa [Category.assoc] using this
  refine ⟨⟨u'.1 ≫ W.ι, hu2⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (u'.1.base x).2
  · obtain ⟨e, he⟩ := exists_fibre_restrict_iso π W u'.1
    intro x hx
    have hsX : (π ⁻¹ᵁ W).ι ≫ π ≫ j ≫ Pn.toSpec k m = (π ∣_ W) ≫ (W.ι ≫ j) ≫ Pn.toSpec k m := by
      rw [← Category.assoc, ← morphismRestrict_ι]; simp only [Category.assoc]
    let ιK := bcMap K (π ⁻¹ᵁ W).ι hsX
    have hfW := fibreι_comp ((W.ι ≫ j) ≫ Pn.toSpec k m) (π ∣_ W) u'.1 u'.2
    have hfU := fibreι_comp (j ≫ Pn.toSpec k m) π (u'.1 ≫ W.ι) hu2
    have heS : e.hom ≫ fibreStructure π (u'.1 ≫ W.ι) = fibreStructure (π ∣_ W) u'.1 := by
      calc e.hom ≫ fibreStructure π (u'.1 ≫ W.ι)
          = e.hom ≫ fibreι π (u'.1 ≫ W.ι) ≫ π ≫ j ≫ Pn.toSpec k m := by rw [hfU]
        _ = (e.hom ≫ fibreι π (u'.1 ≫ W.ι)) ≫ π ≫ j ≫ Pn.toSpec k m := (Category.assoc _ _ _).symm
        _ = (fibreι (π ∣_ W) u'.1 ≫ (π ⁻¹ᵁ W).ι) ≫ π ≫ j ≫ Pn.toSpec k m := by rw [he]
        _ = fibreι (π ∣_ W) u'.1 ≫ (π ⁻¹ᵁ W).ι ≫ π ≫ j ≫ Pn.toSpec k m := Category.assoc _ _ _
        _ = fibreι (π ∣_ W) u'.1 ≫ (π ∣_ W) ≫ (W.ι ≫ j) ≫ Pn.toSpec k m := by rw [hsX]
        _ = fibreStructure (π ∣_ W) u'.1 := hfW
    let eK := bcMap K e.hom heS
    have h1 : fibreKι ((W.ι ≫ j) ≫ Pn.toSpec k m) (π ∣_ W) u'.1 u'.2 K ≫ ιK =
        eK ≫ fibreKι (j ≫ Pn.toSpec k m) π (u'.1 ≫ W.ι) hu2 K := by
      rw [fibreKι_eq_bcMap, fibreKι_eq_bcMap, bcMap_comp, bcMap_comp]
      exact bcMap_congr K he.symm _ _
    have hy : pullbackPicardHom (fibreKι ((W.ι ≫ j) ≫ Pn.toSpec k m) (π ∣_ W) u'.1 u'.2 K)
        (pullbackPicardHom ιK x) = 0 := pic_chain _ _ _ _ h1 x hx
    obtain ⟨N, hN, hNz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hu' _ hy)
    refine isOfFinAddOrder_of_nsmul hN (pic_restrict_K K hm h hPicK W hsX _ ?_)
    rw [map_nsmul]; exact hNz

end KLOS.Descent

end
