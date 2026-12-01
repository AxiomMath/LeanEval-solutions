module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Family.Main
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.UpperSemicontinuity

set_option maxSynthPendingDepth 3

/-!
# Universal family of tuple intersections inside a fixed closed subscheme

The variant of `KLOS.Bertini.Tuple.Family.UnivScheme` with an extra ideal sheaf `D` of `X`: the
fibre over the `k`-point of a tuple `s` is `⋂ Z(sᵢ) ∩ V(D)`.  Used to spread out the dimension
bound for general tuples of sections (`isGeneral_tuple_dim_lt_of_dense`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace KLOS.Ji.BDa.Fam

open KLOS.Lsim.Avoid KLOS.Bertini Stacks.Ample Stacks.Chow KLOS.Bertini.Tuple KLOS.Bertini.Tuple.Family

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L] (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V] (c : ℕ)
  (D : X.IdealSheafData)

/-- The universal tuple ideal sheaf, together with the pullback of `D`. -/
def UnivIdealD : (TotalSpace f (Lc L c) (Vc f L V c)).IdealSheafData :=
  UnivIdeal f L V c ⊔ D.comap (𝔸(Idx f (Lc L c) (Vc f L V c); X) ↘ X)

/-- The closed subscheme of the total space cut out by the ideal sheaf `UnivIdealD`. -/
abbrev UnivSchemeD : Scheme.{u} := (UnivIdealD f L V c D).subscheme

/-- The map from `UnivSchemeD` to the parameter space: the closed immersion into the total space followed by the projection `totalToParam`. -/
def univMapD : UnivSchemeD f L V c D ⟶ ParamSpace f (Lc L c) (Vc f L V c) :=
  (UnivIdealD f L V c D).subschemeι ≫ totalToParam f (Lc L c) (Vc f L V c)

instance isProper_univMapD [IsProper f] : IsProper (univMapD f L V c D) := by
  unfold univMapD
  haveI : IsProper (totalToParam f (Lc L c) (Vc f L V c)) := inferInstance
  infer_instance

theorem finitePresentation_univMapD [IsProper f] : FinitePresentation (univMapD f L V c D) := by
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsLocallyNoetherian (TotalSpace f (Lc L c) (Vc f L V c)) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(Idx f (Lc L c) (Vc f L V c); X) ↘ X)
  have hU : FinitePresentation (UnivIdeal f L V c).subschemeι := by
    refine finitePresentation_subschemeι_finset_sup _ _ fun i _ => ?_
    refine finitePresentation_subschemeι_comap _ _ ?_
    rw [finitePresentation_subschemeι_iff_locally]
    haveI : IsLocallyNoetherian (familyOf f V).parameterSpace :=
      LocallyOfFiniteType.isLocallyNoetherian (familyOf f V).parameterProjection
    exact (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := (familyOf f V).universalDivisor.subschemeι)).2
      inferInstance
  have hD : FinitePresentation (D.comap (𝔸(Idx f (Lc L c) (Vc f L V c); X) ↘ X)).subschemeι := by
    refine finitePresentation_subschemeι_comap _ _ ?_
    rw [finitePresentation_subschemeι_iff_locally]
    exact (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := D.subschemeι)).2 inferInstance
  have h1 : FinitePresentation (UnivIdealD f L V c D).subschemeι :=
    Stacks.Flatness.finitePresentation_subschemeι_sup hU hD
  have h2 : LocallyOfFinitePresentation (totalToParam f (Lc L c) (Vc f L V c)) := inferInstance
  unfold univMapD
  haveI := h1.1
  refine ⟨inferInstance, ?_, ?_⟩
  · have : QuasiCompact (totalToParam f (Lc L c) (Vc f L V c)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
        (AffineSpace.isPullback_map (n := Idx f (Lc L c) (Vc f L V c)) f).flip inferInstance
    infer_instance
  · have : QuasiSeparated (totalToParam f (Lc L c) (Vc f L V c)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiSeparated)
        (AffineSpace.isPullback_map (n := Idx f (Lc L c) (Vc f L V c)) f).flip inferInstance
    infer_instance

theorem comap_tupleSection_univIdealD (s : Fin c → V) :
    (UnivIdealD f L V c D).comap (tupleSection f (Lc L c) (Vc f L V c) s) =
      tupleIdeal L (fun i => sec (s i)) ⊔ D := by
  unfold UnivIdealD
  rw [Scheme.IdealSheafData.comap_sup, comap_tupleSection_univIdeal,
    ← Scheme.IdealSheafData.comap_comp, tupleSection_over, Scheme.IdealSheafData.comap_id]


theorem isPullback_univMapD (s : Fin c → V) :
    ∃ i : (tupleIdeal L (fun j => sec (s j)) ⊔ D).subscheme ⟶ UnivSchemeD f L V c D,
      IsPullback i ((tupleIdeal L (fun j => sec (s j)) ⊔ D).subschemeι ≫ f) (univMapD f L V c D)
        (tuplePoint f (Lc L c) (Vc f L V c) s) := by
  have key : ∀ J : X.IdealSheafData,
      (UnivIdealD f L V c D).comap (tupleSection f (Lc L c) (Vc f L V c) s) = J →
      ∃ i : J.subscheme ⟶ UnivSchemeD f L V c D,
        IsPullback i (J.subschemeι ≫ f) (univMapD f L V c D)
          (tuplePoint f (Lc L c) (Vc f L V c) s) := by
    intro J hJ
    subst hJ
    exact ⟨_, (isPullback_comap _ _).paste_vert (isPullback_tupleSection f (Lc L c) (Vc f L V c) s)⟩
  exact key _ (comap_tupleSection_univIdealD f L V c D s)

theorem fiberDimension_univMapD [IsProper f] (s : Fin c → V) (p : Spec (.of k)) :
    (univMapD f L V c D).fiberDimension (tuplePoint f (Lc L c) (Vc f L V c) s p) =
      topologicalKrullDim ((((tupleIdeal L (fun i => sec (s i)) ⊔ D).support : Set X))) := by
  obtain ⟨i, hi⟩ := isPullback_univMapD f L V c D s
  haveI := (finitePresentation_univMapD f L V c D).1
  haveI : LocallyOfFiniteType (univMapD f L V c D) := inferInstance
  have h1 := Scheme.Hom.fiberDimension_eq_of_isPullback hi
  have h2 := congrFun h1 p
  simp only [Function.comp_apply] at h2
  rw [← h2, fiberDimension_toSpec]
  set J := tupleIdeal L (fun i => sec (s i)) ⊔ D
  rw [(J.subschemeι.isEmbedding.toHomeomorph).isHomeomorph.topologicalKrullDim_eq]
  rw [Scheme.IdealSheafData.range_subschemeι]

theorem le_iff_lt_add_one' {a : WithBot ℕ∞} {d : ℕ} :
    a ≤ (d : WithBot ℕ∞) ↔ a < ((d + 1 : ℕ) : WithBot ℕ∞) :=
  KLOS.Bertini.Tuple.Spread.le_iff_lt_add_one


theorem exists_poly_of_dense_lt {ι : Type u} [Finite ι] {Z : Scheme.{u}}
    (φ : Z ⟶ 𝔸(ι; Spec (.of k))) [IsProper φ] (hfp : FinitePresentation φ) (d : ℕ)
    (hdense : ∀ P : MvPolynomial ι k, P ≠ 0 → ∃ a : ι → k, MvPolynomial.eval a P ≠ 0 ∧
      ∀ p : Spec (.of k), φ.fiberDimension (ratPoint a p) < (d : WithBot ℕ∞)) :
    ∃ F : MvPolynomial ι k, F ≠ 0 ∧ ∀ a : ι → k, MvPolynomial.eval a F ≠ 0 →
      ∀ p : Spec (.of k), φ.fiberDimension (ratPoint a p) < (d : WithBot ℕ∞) := by
  classical
  haveI := hfp.1
  haveI : LocallyOfFiniteType φ := inferInstance
  haveI : UniversallyClosed φ := inferInstance
  have hopen : IsOpen {y : 𝔸(ι; Spec (.of k)) | φ.fiberDimension y < (d : WithBot ℕ∞)} :=
    upperSemicontinuous_iff_isOpen_preimage.1 (upperSemicontinuous_fiberDimension φ) _
  have hdens : Dense {y : 𝔸(ι; Spec (.of k)) | φ.fiberDimension y < (d : WithBot ℕ∞)} := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨P, hP0, hP⟩ := exists_poly_of_isOpen ⟨U, hU⟩ hne
    obtain ⟨a, ha, hga⟩ := hdense P hP0
    obtain ⟨p⟩ : Nonempty (Spec (.of k)) := ⟨⟨⊥, inferInstance⟩⟩
    exact ⟨ratPoint a p, hP a ha p, hga p⟩
  obtain ⟨F, hF0, hF⟩ := exists_poly_of_isOpen ⟨_, hopen⟩ hdens.nonempty
  exact ⟨F, hF0, fun a ha p => hF a ha p⟩


theorem support_tupleIdeal_sup (s : Fin c → V) :
    (((tupleIdeal L (fun i => sec (s i)) ⊔ D).support : Set X)) =
      (⋂ i, zeroLocus L (sec (s i)) : Set X) ∩ (D.support : Set X) := by
  rw [Scheme.IdealSheafData.support_sup, TopologicalSpace.Closeds.coe_inf,
    support_tupleIdeal]

/-- **Spreading out the dimension bound for tuples.** -/
theorem isGeneral_tuple_dim_lt_of_dense [Infinite k] [IsProper f] (d : ℕ)
    (hdense : ∀ φ : (Fin c → V) → k, IsPolyFn φ → (∃ s, φ s ≠ 0) →
      ∃ s : Fin c → V, φ s ≠ 0 ∧
        topologicalKrullDim (((⋂ i, zeroLocus L (sec (s i))) ∩ (D.support : Set X) : Set X)) <
          (d : WithBot ℕ∞)) :
    IsGeneral (k := k) (V := Fin c → V) (fun s =>
      topologicalKrullDim (((⋂ i, zeroLocus L (sec (s i))) ∩ (D.support : Set X) : Set X)) <
        (d : WithBot ℕ∞)) := by
  classical
  have hfp := finitePresentation_univMapD f L V c D
  have dict : ∀ (s : Fin c → V) (p : Spec (.of k)),
      (univMapD f L V c D).fiberDimension
          (ratPoint (tupleCoords f (Lc L c) (Vc f L V c) s) p) < (d : WithBot ℕ∞) ↔
      topologicalKrullDim (((⋂ i, zeroLocus L (sec (s i))) ∩ (D.support : Set X) : Set X)) <
        (d : WithBot ℕ∞) := by
    intro s p
    have e : ratPoint (tupleCoords f (Lc L c) (Vc f L V c) s) p =
        tuplePoint f (Lc L c) (Vc f L V c) s p := rfl
    rw [e, fiberDimension_univMapD, support_tupleIdeal_sup]
  have hex : ∀ P : MvPolynomial (Idx f (Lc L c) (Vc f L V c)) k, P ≠ 0 →
      ∃ a, MvPolynomial.eval a P ≠ 0 := by
    intro P hP
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun a => by simpa using h a)
  obtain ⟨F, hF0, hF⟩ := exists_poly_of_dense_lt (univMapD f L V c D) hfp d (by
    intro P hP
    obtain ⟨a0, ha0⟩ := hex P hP
    obtain ⟨s0, hs0⟩ := tupleCoords_surjective f L V c a0
    have hpoly : IsPolyFn (k := k) (fun s : Fin c → V =>
        MvPolynomial.eval (tupleCoords f (Lc L c) (Vc f L V c) s) P) := by
      obtain ⟨G, -, hG⟩ := exists_poly_of_basis (Module.finBasis k (Fin c → V))
        (tupleBasis f L V c) P hP
      refine ⟨G, fun s => ?_⟩
      have := hG s
      rw [tupleBasis_repr_fun] at this
      exact this.symm
    obtain ⟨s, hs, hgood⟩ := hdense _ hpoly ⟨s0, by simpa [hs0] using ha0⟩
    exact ⟨tupleCoords f (Lc L c) (Vc f L V c) s, hs, fun p => (dict s p).2 hgood⟩)
  obtain ⟨G, hG0, hG⟩ := exists_poly_of_basis (Module.finBasis k (Fin c → V))
    (tupleBasis f L V c) F hF0
  refine ⟨G, hG0, fun s hs => ?_⟩
  obtain ⟨p⟩ : Nonempty (Spec (.of k)) := ⟨⟨⊥, inferInstance⟩⟩
  refine (dict s p).1 (hF _ ?_ p)
  have := hG s
  rw [tupleBasis_repr_fun] at this
  rw [← this]
  exact hs


end KLOS.Ji.BDa.Fam

end
