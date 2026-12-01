module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormNonbase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormPoint
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilFormZero

set_option maxSynthPendingDepth 3

/-!
# `OpenBadAux`: algebra for `GraphModel.exists_bad_form`

* the zero set of the form `X₁` is `Z(s₁)`;
* over `s₁ ≠ 0`, a point of the graph closure `Γ` lies over the closed point `(P)` of `𝔸¹_K` iff its
  image in `S` lies in `pencilFormZero` of a homogenisation of `P`;
* a closed point of `𝔸¹_K` is of the form `polyPt P`;
* a codimension-one point of an integral open `V` whose image lies in a set `T` not containing
  the image of the generic point is a minimal point of `T`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors Polynomial

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)}

theorem pencilFormZero_X_one :
    pencilFormZero L s₀ s₁ gS (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = zeroSetOf L s₁ := by
  have hgh : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K 1
  ext x
  obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
  rw [mem_pencilFormZero_iff s₀ s₁ x e he a b ha hb _ 1 hgh, mem_zeroSetOf_iff_of_basis s₁ x e he b hb]
  simp

/-- Over `s₁ ≠ 0`, a point `w` of `Γ` lies over the closed point `(P)` iff its image lies in
`M_g` for a homogenisation `g` of `P`. -/
theorem mem_pencilFormZero_iff_graphToLine {P : K[X]} (hP : Irreducible P)
    {g : MvPolynomial (Fin 2) K} (hg : IsHomogenization g P) (w : graphZ L s₀ s₁)
    (hw : (graphToS L s₀ s₁).base w ∉ zeroSetOf L s₁) :
    (graphToS L s₀ s₁).base w ∈ pencilFormZero L s₀ s₁ gS g ↔
      (graphToLine L s₀ s₁ gS).base w = polyPt P hP := by
  set x := (graphToS L s₀ s₁).base w with hx
  obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
  have hbu : IsUnit (-b) := by
    rw [mem_zeroSetOf_iff_of_basis s₁ x e he b hb] at hw
    exact IsLocalRing.notMem_maximalIdeal.mp (by simpa using hw)
  obtain ⟨u, hu⟩ := hbu
  have ht : (a * ↑u⁻¹) * (-b) = a := by
    rw [← hu]; simp
  rw [mem_pencilFormZero_iff_eval_mem hg hw e he a b ha hb _ ht,
    eq_polyPt_iff P hP]
  exact ((vanishes_iff_eval_mem P hw e he a b ha hb _ ht).2 w hx.symm).symm

/-- A point of `𝔸¹_K` which is not in every nonempty open is a closed point `(P)`. -/
theorem exists_polyPt_of_not_mem_open (y : Line K)
    (hy : ¬ ∀ U : (Line K).Opens, (U : Set (Line K)).Nonempty → y ∈ U) :
    ∃ (P : K[X]) (hP : Irreducible P), y = polyPt P hP := by
  set x0 : PrimeSpectrum K[X] := (lineIso K).hom.base y with hx0
  have e2 : (lineIso K).inv.base x0 = y := by
    rw [hx0, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
  by_cases hbot : x0.asIdeal = ⊥
  · exfalso
    apply hy
    intro U ⟨y', hy'⟩
    have h1 : x0 ⤳ (show PrimeSpectrum K[X] from (lineIso K).hom.base y') := by
      rw [← PrimeSpectrum.le_iff_specializes]
      show x0.asIdeal ≤ _
      rw [hbot]
      exact bot_le
    have h2 := h1.map (lineIso K).inv.continuous
    have h3 : (lineIso K).inv.base ((lineIso K).hom.base y') = y' := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
    rw [e2] at h2
    have h4 : y ⤳ y' := by
      have := h2
      simpa [h3] using this
    exact h4.mem_open U.isOpen hy'
  · have hspan : Ideal.span {Submodule.IsPrincipal.generator x0.asIdeal} = x0.asIdeal :=
      Submodule.IsPrincipal.span_singleton_generator x0.asIdeal
    set P : K[X] := Submodule.IsPrincipal.generator x0.asIdeal with hPdef
    have hP0 : P ≠ 0 := by
      intro h0
      apply hbot
      rw [← hspan, h0]
      simp
    have hirr : Irreducible P :=
      ((Ideal.span_singleton_prime hP0).1 (hspan ▸ x0.isPrime)).irreducible
    refine ⟨P, hirr, ?_⟩
    unfold polyPt
    rw [← e2]
    congr 2
    exact PrimeSpectrum.ext hspan.symm

theorem lineIso_hom_inv_pt (x : Stacks.Chow.specPolynomial K) :
    (lineIso K).hom.base ((lineIso K).inv.base x) = x := by
  rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl

theorem lineIso_inv_hom_pt (y : Line K) :
    (lineIso K).inv.base ((lineIso K).hom.base y) = y := by
  rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl

/-- The prime `(P)` as a point of `Spec K[X]`. -/
def idealPt {P : K[X]} (hP : Irreducible P) : Stacks.Chow.specPolynomial K :=
  show PrimeSpectrum K[X] from ⟨Ideal.span {P}, (Ideal.span_singleton_prime hP.ne_zero).2 hP.prime⟩

/-- The zero ideal as a point of `Spec K[X]`. -/
def botPt (K : Type u) [Field K] : Stacks.Chow.specPolynomial K :=
  show PrimeSpectrum K[X] from ⟨⊥, inferInstance⟩

theorem polyPt_eq {P : K[X]} (hP : Irreducible P) :
    polyPt P hP = (lineIso K).inv.base (idealPt hP) := rfl

/-- Every specialisation of the closed point `(P)` is `(P)` itself. -/
theorem polyPt_specializes_eq {P : K[X]} (hP : Irreducible P) {z : Line K}
    (hz : polyPt P hP ⤳ z) : z = polyPt P hP := by
  have h2 := hz.map (lineIso K).hom.continuous
  rw [polyPt_eq, lineIso_hom_inv_pt] at h2
  have h3 : Ideal.span {P} ≤ ((lineIso K).hom.base z : PrimeSpectrum K[X]).asIdeal :=
    (PrimeSpectrum.le_iff_specializes _ _).2 h2
  haveI := PrincipalIdealRing.isMaximal_of_irreducible hP
  have h4 : Ideal.span {P} = ((lineIso K).hom.base z : PrimeSpectrum K[X]).asIdeal :=
    (this.eq_of_le (((lineIso K).hom.base z : PrimeSpectrum K[X]).isPrime.ne_top) h3)
  have h5 : (lineIso K).hom.base z = idealPt hP := PrimeSpectrum.ext h4.symm
  rw [polyPt_eq, ← h5, lineIso_inv_hom_pt]

/-- A proper generalisation of the closed point `(P)`. -/
theorem exists_proper_generalization_polyPt {P : K[X]} (hP : Irreducible P) :
    ∃ y : Line K, y ⤳ polyPt P hP ∧ y ≠ polyPt P hP := by
  refine ⟨(lineIso K).inv.base (botPt K), ?_, ?_⟩
  · rw [polyPt_eq]
    refine Specializes.map ?_ (lineIso K).inv.continuous
    exact (PrimeSpectrum.le_iff_specializes (botPt K) (idealPt hP)).1 bot_le
  · intro h
    rw [polyPt_eq] at h
    have h1 := congrArg (lineIso K).hom.base h
    rw [lineIso_hom_inv_pt, lineIso_hom_inv_pt] at h1
    have h5 := congrArg PrimeSpectrum.asIdeal h1
    have h6 : (⊥ : Ideal K[X]) = Ideal.span {P} := h5
    exact hP.ne_zero (by simpa using h6.symm)

/-- The image of the generic point of a flat morphism's source is never a closed point which has a
proper generalisation. -/
theorem flat_generic_ne {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (ξ : X) (hξ : ∀ w, ξ ⤳ w)
    (c : Y) (hc : ∀ z, c ⤳ z → z = c) (y : Y) (hyc : y ⤳ c) (hne : y ≠ c) : f ξ ≠ c := by
  intro h
  obtain ⟨x', hx', hfx'⟩ := Flat.generalizingMap f (a := ξ) (b := y) (by rw [h]; exact hyc)
  have h1 : f ξ ⤳ f x' := (hξ x').map f.continuous
  rw [h, hfx'] at h1
  exact hne (hc y h1)

/-- A codimension-one point `b` of an integral open `V` whose image lies in `T` is a minimal point
of `T` provided the image of the generic point does not. -/
theorem isMinPt_of_generic {S : Scheme.{u}} (V : S.Opens) [IsIntegral V.toScheme] (T : Set S)
    (b : CodimOne V.toScheme) (hb : V.ι b.1 ∈ T) (hξ : V.ι (genericPoint V.toScheme) ∉ T) :
    IsMinPt T (V.ι b.1) := by
  refine ⟨hb, fun z hz hzb => ?_⟩
  have hzV : z ∈ V := hzb.mem_open V.isOpen b.1.2
  set z' : V.toScheme := ⟨z, hzV⟩ with hz'
  have hz'b : z' ⤳ b.1 := by
    rw [← V.ι.isOpenEmbedding.isInducing.specializes_iff]
    exact hzb
  by_cases heq : z' = b.1
  · rw [← heq]; rfl
  · exfalso
    have hlt : b.1 < z' := lt_of_le_not_ge hz'b (fun h => heq (Specializes.antisymm hz'b h).eq)
    have h1 := Order.coheight_add_one_le hlt
    rw [b.2] at h1
    have h0 : Order.coheight z' = 0 := by
      have : Order.coheight z' + 1 ≤ 0 + 1 := by simpa using h1
      exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).1 this) bot_le
    have hmax : IsMax z' := Order.coheight_eq_zero.1 h0
    have hgen : z' = genericPoint V.toScheme := by
      have h2 : genericPoint V.toScheme ⤳ z' := (genericPoint_spec _).specializes trivial
      have h3 : z' ≤ genericPoint V.toScheme := h2
      have h4 : genericPoint V.toScheme ≤ z' := hmax h3
      exact (Specializes.antisymm h4 h2).eq
    apply hξ
    rw [← hgen]
    exact hz

end

end KLOS.Lsim

end
