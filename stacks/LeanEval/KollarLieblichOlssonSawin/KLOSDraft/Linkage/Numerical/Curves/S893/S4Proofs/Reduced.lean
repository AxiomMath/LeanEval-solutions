module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.ZeroLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Yb
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.YbStalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.StalkLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Algebra
public import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

set_option maxSynthPendingDepth 3

/-!
# S4 (4c): reducedness of `D_c ∩ Z(s)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

/-- The inverse image of `Z(s)` in `D_c ∩ U` is cut out by the pulled-back function `q(f)`. -/
theorem ZeroIdealChar.comap_Yι {P : Pencil L m₁} {q : k[X]} {s} (hs : ZeroIdealChar fC P q s)
    (c : C) :
    (Stacks.Chow.zeroSchemeOfSection C (pw L (m₁ * q.natDegree)) s).comap (P.Yι c) =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {P.Yb fC c q}) := by
  -- good affine charts
  have hcov : ∀ y : P.Y c, ∃ (W : C.affineOpens) (hW : W.1 ≤ P.U) (V : (P.Y c).affineOpens)
      (hV : V.1 ≤ P.Yι c ⁻¹ᵁ W.1), y ∈ V.1 := by
    intro y
    have hy : P.Yι c y ∈ P.U := by
      have : y ∈ P.Yι c ⁻¹ᵁ P.U := by rw [P.Yι_preimage c]; trivial
      exact this
    obtain ⟨-, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
      C.isBasis_affineOpens.exists_subset_of_mem_open hy P.U.isOpen
    have hy' : y ∈ P.Yι c ⁻¹ᵁ W := hxW
    obtain ⟨-, ⟨V, hV, rfl⟩, hyV, hVW⟩ :=
      (P.Y c).isBasis_affineOpens.exists_subset_of_mem_open hy' (P.Yι c ⁻¹ᵁ W).isOpen
    exact ⟨⟨W, hW⟩, hWU, ⟨V, hV⟩, hVW, hyV⟩
  choose W hWU V hVW hyV using hcov
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top V ?_ fun y => ?_
  · refine eq_top_iff.2 fun y _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨y, hyV y⟩
  · rw [Stacks.IdealSheaf.ideal_comap_appLE _ (P.Yι c) (W y) (V y) (hVW y), hs.2 (W y) (hWU y),
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton]
    congr 2
    unfold Pencil.Yb
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
      Scheme.Hom.appLE_map]

/-- Complete splitting makes the pulled-back function generate a radical ideal. -/
theorem isRadical_Yb {P : Pencil L m₁} {q : k[X]} (hq : Irreducible q) (c : C)
    (hsplit : IsCompletelySplitAt (P.Yg fC c) (AffLine.pt q hq))
    (V : (P.Y c).affineOpens) :
    ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {P.Yb fC c q})).ideal V).IsRadical := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
  set a : Γ(P.Y c, V.1) := ((P.Y c).presheaf.map (homOfLE le_top).op).hom (P.Yb fC c q) with ha
  refine isRadical_span_singleton_of_local a fun 𝔪 h𝔪 ha𝔪 m hm𝔪 => ?_
  set y : P.Y c := V.2.fromSpec ⟨𝔪, h𝔪.isPrime⟩ with hy
  have hxV : y ∈ V.1 := by
    have h := V.2.range_fromSpec
    have : V.2.fromSpec ⟨𝔪, h𝔪.isPrime⟩ ∈ Set.range V.2.fromSpec := ⟨_, rfl⟩
    rw [h] at this; exact this
  have hprime : V.2.primeIdealOf ⟨y, hxV⟩ = ⟨𝔪, h𝔪.isPrime⟩ := by
    haveI : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
    refine (Scheme.Hom.isOpenEmbedding V.2.fromSpec).injective ?_
    exact V.2.fromSpec_primeIdealOf ⟨y, hxV⟩
  have e : (V.2.primeIdealOf ⟨y, hxV⟩).asIdeal = 𝔪 := congrArg PrimeSpectrum.asIdeal hprime
  letI := (P.Y c).presheaf.algebra_section_stalk (⟨y, hxV⟩ : V.1)
  haveI := V.2.isLocalization_stalk (⟨y, hxV⟩ : V.1)
  have hge : (P.Y c).presheaf.germ V.1 y hxV a ∈ IsLocalRing.maximalIdeal ((P.Y c).presheaf.stalk y) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff ((P.Y c).presheaf.stalk y)
      (V.2.primeIdealOf ⟨y, hxV⟩).asIdeal a).2 (e ▸ ha𝔪)
  have hgerm : (P.Y c).presheaf.germ V.1 y hxV a = (P.Y c).presheaf.germ ⊤ y trivial (P.Yb fC c q) := by
    rw [ha]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hYg : P.Yg fC c y = AffLine.pt q hq := by
    rw [Yg_eq_pt_iff hq c y, ← hgerm]; exact hge
  have hspan := maxIdeal_stalk_eq_span hq c hsplit y hYg
  rw [← hgerm] at hspan
  obtain ⟨s, hs, hsm⟩ := exists_mul_mem_span_of_germ V.2 ⟨y, hxV⟩ a hspan m (e ▸ hm𝔪)
  exact ⟨s, e ▸ hs, hsm⟩

/-- (4c) Reducedness of the scheme-theoretic intersection `D_c ∩ Z(s)`. -/
theorem ZeroIdealChar.isReduced_pullback {P : Pencil L m₁} {q : k[X]} {s} (hq : Irreducible q)
    (hs : ZeroIdealChar fC P q s) (c : C)
    (hsplit : IsCompletelySplitAt (P.Yg fC c) (AffLine.pt q hq)) :
    IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt c).subschemeι
      (Stacks.Chow.zeroSchemeOfSection C (pw L (m₁ * q.natDegree)) s).subschemeι) := by
  set D := Stacks.Chow.integralComponentAt c with hD
  set Zs := Stacks.Chow.zeroSchemeOfSection C (pw L (m₁ * q.natDegree)) s with hZs
  set ιY : (P.Y c) ⟶ D.subscheme := (D.subschemeι ⁻¹ᵁ P.U).ι with hιY
  have hYι : ιY ≫ D.subschemeι = P.Yι c := rfl
  -- the reduced scheme `(K.comap ιY).subscheme`
  have h1 : (Zs.comap D.subschemeι).comap ιY =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {P.Yb fC c q}) := by
    rw [← Scheme.IdealSheafData.comap_comp, hYι]
    exact hs.comap_Yι c
  have h2 : IsReduced ((Zs.comap D.subschemeι).comap ιY).subscheme := by
    rw [h1]
    exact Scheme.IdealSheafData.isReduced_subscheme _ (isRadical_Yb hq c hsplit)
  have h3 : IsReduced (Limits.pullback ιY (Zs.comap D.subschemeι).subschemeι) :=
    isReduced_of_isOpenImmersion ((Zs.comap D.subschemeι).comapIso ιY).inv
  have h4 : IsIso (Limits.pullback.snd ιY (Zs.comap D.subschemeι).subschemeι) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    haveI : IsOpenImmersion ιY := inferInstanceAs (IsOpenImmersion (D.subschemeι ⁻¹ᵁ P.U).ι)
    refine ⟨inferInstance, ?_⟩
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_snd]
    refine Set.eq_univ_of_forall fun x => ?_
    have hx : (Zs.comap D.subschemeι).subschemeι x ∈ (Zs.comap D.subschemeι).support :=
      ((Zs.comap D.subschemeι).range_subschemeι).le ⟨x, rfl⟩
    rw [Scheme.IdealSheafData.support_comap] at hx
    have hx' : D.subschemeι ((Zs.comap D.subschemeι).subschemeι x) ∈ P.U := hs.1 hx
    have hr : (Zs.comap D.subschemeι).subschemeι x ∈
        Set.range (D.subschemeι ⁻¹ᵁ P.U).ι := by
      rw [Scheme.Opens.range_ι]; exact hx'
    exact hr
  have h5 : IsReduced (Zs.comap D.subschemeι).subscheme :=
    isReduced_of_isOpenImmersion
      (inv (Limits.pullback.snd ιY (Zs.comap D.subschemeι).subschemeι))
  exact isReduced_of_isOpenImmersion (Zs.comapIso D.subschemeι).inv


end KLOS.S893

end
