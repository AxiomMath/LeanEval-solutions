module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyPairFlat

set_option maxSynthPendingDepth 3

/-!
# The pair family over `𝔸²ⁿ`, for abstract data
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

variable {X : Scheme.{u}} {κ : Type u} [Field κ] {g : X ⟶ Spec (.of κ)} {M : X.Modules}
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]

theorem flat_of_isPullback_pair {A A' B T' T : Scheme.{u}} {a : A ⟶ B} {b : A ⟶ T'}
    {a' : A' ⟶ B} {b' : A' ⟶ T'} {π : B ⟶ T} {ψ : T' ⟶ T}
    (h : IsPullback a b π ψ) (h' : IsPullback a' b' π ψ) (hb : Flat b) : Flat b' := by
  have e : b' = h'.isoPullback.hom ≫ h.isoPullback.inv ≫ b := by
    have e1 : b' = h'.isoPullback.hom ≫ pullback.snd π ψ := h'.isoPullback_hom_snd.symm
    have e2 : pullback.snd π ψ = h.isoPullback.inv ≫ b := by
      rw [Iso.eq_inv_comp]; exact h.isoPullback_hom_snd
    exact e1.trans (by rw [e2])
  rw [e]
  haveI := hb
  haveI : Flat h'.isoPullback.hom := inferInstance
  haveI : Flat h.isoPullback.inv := inferInstance
  infer_instance

theorem props_of_closedImmersion [IsProper g] [LocallyOfFiniteType g] {T Z : Scheme.{u}}
    [IsLocallyNoetherian T] (h : T ⟶ Spec (.of κ)) (i : Z ⟶ pullback g h) [IsClosedImmersion i] :
    IsProper (i ≫ pullback.snd g h) ∧ FinitePresentation (i ≫ pullback.snd g h) := by
  haveI : IsProper (i ≫ pullback.snd g h) := inferInstance
  haveI : IsLocallyNoetherian (pullback g h) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g h)
  exact ⟨inferInstance, ⟨inferInstance, inferInstance, inferInstance⟩⟩

theorem coeff_nonzero {n : ℕ}
    (W : (Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ))).Opens)
    (P : (Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ))).Opens)
    (hP : ∀ t : Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ)), t ∈ P →
      ∃ i : Fin n, (MvPolynomial.X (Fin.castAdd n i) : MvPolynomial (Fin (n + n)) κ) ∉
        (show PrimeSpectrum (MvPolynomial (Fin (n + n)) κ) from t).asIdeal)
    (hW : W ≤ P) (t : (W : Scheme.{u})) :
    ∃ i : Fin n, ((W : Scheme.{u}).fromSpecResidueField t).appTop
      (W.ι.appTop (coordSpec (Fin.castAdd n i))) ≠ 0 := by
  obtain ⟨i, hi⟩ := hP t.1 (hW t.2)
  exact ⟨i, fromSpecResidueField_appTop_coord_ne_zero W t (Fin.castAdd n i) hi⟩

/-- **The pair family** over `𝔸²ⁿ`, for abstract data. -/
theorem exists_pairFamily_generic [IsIntegral X] [IsProper g] [LocallyOfFiniteType g]
    (hr : GeometricallyReduced g) (hi : GeometricallyIrreducible g) {n : ℕ} {b : Fin n → Γ(M, ⊤)}
    (hb : IndepSections g M b)
    (P : (Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ))).Opens)
    (hP : ∀ t : Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ)), t ∈ P →
      ∃ i : Fin n, (MvPolynomial.X (Fin.castAdd n i) : MvPolynomial (Fin (n + n)) κ) ∉
        (show PrimeSpectrum (MvPolynomial (Fin (n + n)) κ) from t).asIdeal) :
    ∃ (D : Scheme.{u}) (πD : D ⟶ Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ)))
      (B : Scheme.{u}) (πB : B ⟶ Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ))),
      IsProper πD ∧ FinitePresentation πD ∧ IsProper πB ∧ FinitePresentation πB ∧
      Flat (πD ∣_ P) ∧
      (∀ c : Fin (n + n) → κ, ∀ sf sg : Γ(M, ⊤),
        sf = ∑ i, algOf g (c (Fin.castAdd n i)) • b i →
        sg = ∑ i, algOf g (c (Fin.natAdd n i)) • b i →
        (GeometricallyReduced (πD.fiberToSpecResidueField (pointOfCoords c)) ↔
          GeometricallyReduced ((zeroScheme X M sf).subschemeι ≫ g)) ∧
        (GeometricallyReduced (πB.fiberToSpecResidueField (pointOfCoords c)) ↔
          GeometricallyReduced (pullback.fst (zeroScheme X M sf).subschemeι
            (zeroScheme X M sg).subschemeι ≫ (zeroScheme X M sf).subschemeι ≫ g)) ∧
        πB.fiberDimension (pointOfCoords c) =
          topologicalKrullDim ((pullback (zeroScheme X M sf).subschemeι
            (zeroScheme X M sg).subschemeι : Scheme.{u}) : Type u)) ∧
      ∀ U : (Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ))).Opens, U ≤ P →
        (∀ y ∈ U, GeometricallyReduced (πD.fiberToSpecResidueField y) ∧
          πB.fiberDimension y + 2 ≤ topologicalKrullDim X) → Flat (πB ∣_ U) := by
  set h := affH κ (n + n) with hh
  set af : Fin n → Γ(Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ)), ⊤) := fun i => coordSpec (Fin.castAdd n i) with haf
  set ag : Fin n → Γ(Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ)), ⊤) := fun i => coordSpec (Fin.natAdd n i) with hag
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ))) := inferInstance
  refine ⟨famD g M b h af, famπD g M b h af, famB g M b h af ag, famπB g M b h af ag,
    (props_of_closedImmersion h _).1, (props_of_closedImmersion h _).2, ?_, ?_, ?_, ?_, ?_⟩
  · have := (props_of_closedImmersion (g := g) h
      (pullback.fst (fam g M b h af).subschemeι (fam g M b h ag).subschemeι ≫
        (fam g M b h af).subschemeι)).1
    simpa [famπB, famπD, Category.assoc] using this
  · have := (props_of_closedImmersion (g := g) h
      (pullback.fst (fam g M b h af).subschemeι (fam g M b h ag).subschemeι ≫
        (fam g M b h af).subschemeι)).2
    simpa [famπB, famπD, Category.assoc] using this
  · -- flatness of `D` over `P`
    obtain ⟨uD, uB, hD, hB⟩ := exists_isPullback_baseChange (g := g) (M := M) (b := b) (h := h)
      P.ι af ag
    have hfl : Flat (famπD g M b (P.ι ≫ h) (fun i => P.ι.appTop (af i))) :=
      flat_zeroScheme_univ hr hi hb (P.ι ≫ h) (fun i => P.ι.appTop (af i))
        (coeff_nonzero P P hP le_rfl)
    exact flat_of_isPullback_pair hD (isPullback_morphismRestrict (famπD g M b h af) P).flip hfl
  · intro c sf sg hsf hsg
    subst hsf hsg
    obtain ⟨j, e, hj, he, hjc⟩ := exists_rationalPointSpec (κ := κ) c
    have hjf : ∀ i, j.appTop (af i) =
        (Scheme.ΓSpecIso (.of κ)).inv (c (Fin.castAdd n i)) := fun i => hjc _
    have hjg : ∀ i, j.appTop (ag i) =
        (Scheme.ΓSpecIso (.of κ)).inv (c (Fin.natAdd n i)) := fun i => hjc _
    obtain ⟨φ, hφ⟩ := exists_iso_fiberB (g := g) (M := M) (b := b) af ag j hj
      (fun i => c (Fin.castAdd n i)) (fun i => c (Fin.natAdd n i)) hjf hjg _ e he
    exact ⟨geometricallyReduced_fiber_iff (g := g) b h af j hj (fun i => c (Fin.castAdd n i))
        hjf _ e he,
      geometricallyReduced_iff_of_iso φ e _ _ hφ,
      φ.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm⟩
  · intro U hU hy
    obtain ⟨uD, uB, hD, hB⟩ := exists_isPullback_baseChange (g := g) (M := M) (b := b) (h := h)
      U.ι af ag
    haveI : IsLocallyNoetherian (U : Scheme.{u}) := inferInstance
    haveI : QuasiCompact g := inferInstance
    have hfl : Flat (famπB g M b (U.ι ≫ h) (fun i => U.ι.appTop (af i))
        (fun i => U.ι.appTop (ag i))) := by
      refine flat_famπB hr hi hb _ _ (coeff_nonzero U P hP hU) ?_ ?_
      · intro t
        exact (geometricallyReduced_fiber_transfer uD _ _ U.ι hD t).2 (hy t.1 t.2).1
      · intro t
        rw [fiberDimension_transfer uB _ _ U.ι hB t]
        exact (hy t.1 t.2).2
    exact flat_of_isPullback_pair hB (isPullback_morphismRestrict (famπB g M b h af ag) U).flip hfl

end KLOS.Family

end
