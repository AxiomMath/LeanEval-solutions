module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.GenericLine
public import StacksFrontier.AlgebraicGeometry.PicardGroup.OpenUFD

set_option maxSynthPendingDepth 3

/-!
# The hypersurface `Σ_a` attached to a rational point of the generic line (leaf C)

A `K`-point `a` of `U₁ ⊆ 𝔸¹_K` (`K = k(𝔸ⁿ)`) is a rational function `a(x₁,…,xₙ)`; its graph is a
hypersurface in `U` birational to `𝔸ⁿ`.  Leaf C packages the restriction of the family to the open
`V_a ⊆ 𝔸ⁿ ⊊ ℙⁿ` where the section is defined and lands in `U`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Polynomial
  Stacks.SheafOfModules

universe u

namespace KLOS.Ji

variable {k : Type u} [Field k] {U T : Scheme.{u}}

theorem spec_algebraMap_poly (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    Spec.map (CommRingCat.ofHom (algebraMap k R[X])) =
      specPr R ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
  rw [specPr, ← Spec.map_comp]
  rfl

/-- Every line bundle on an open subscheme of `Spec R`, `R` a UFD, is trivial. -/
theorem isOfFinAddOrder_open_spec {R : Type u} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {V : Scheme.{u}} (ι : V ⟶ Spec (CommRingCat.of R))
    [IsOpenImmersion ι] (x : V.picardGroup) : IsOfFinAddOrder x := by
  haveI := Stacks.PicardUFD.subsingleton_picardGroup_open_spectrum R ι.opensRange
  have e := picardGroupAddEquivOfIso ι.isoOpensRange
  have : x = 0 := e.injective (Subsingleton.elim _ _)
  rw [this]; exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨1, one_pos, by simp⟩

/-- **Leaf C.** For every `K`-rational point `a` of `U₁` there is a family `π_a : T_a ⟶ V_a` over
an open `V_a ⊊ ℙⁿ` (`T_a = T ×_U V_a` via a section `s_a : V_a ⟶ U`), with a map `ι_a` from the
fibre of `π₁` at `a` to `T_a` compatible with `ρ`, such that every `k`-point of `V_a` gives a
`k`-point of `U` with isomorphic fibre. -/
theorem exists_section [CharZero k] (hk : Algebra.EssFiniteType ℚ k) {n : ℕ} (hn : 1 ≤ n)
    {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π)
    (a : RatPt ((genericLine hk hn h).j1 ≫ P1.toSpec (genericLine hk hn h).K)) :
    ∃ (V Ta : Scheme.{u}) (ja : V ⟶ Pn k n) (πa : Ta ⟶ V) (sa : V ⟶ U) (σ : Ta ⟶ T)
      (ιa : fibre (genericLine hk hn h).π1 a.1 ⟶ Ta),
      SettingPn k n V Ta ja πa ∧ (∀ x : V.picardGroup, IsOfFinAddOrder x) ∧
      IsPullback σ πa π sa ∧
      ιa ≫ σ = fibreι (genericLine hk hn h).π1 a.1 ≫ (genericLine hk hn h).ρ ∧
      ∀ v : RatPt (ja ≫ Pn.toSpec k n), ∃ u : RatPt (j ≫ Pn.toSpec k (n + 1)),
        ∃ e : fibre πa v.1 ≅ fibre π u.1, e.hom ≫ fibreι π u.1 = fibreι πa v.1 ≫ σ := by
  classical
  haveI := h.isOpenImmersion
  haveI := h.nonempty
  obtain ⟨a1, ha2⟩ := a
  have ha : a1 ≫ pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
      specPrK (MvPolynomial (Fin n) k) = 𝟙 _ := by
    have h1 : a1 ≫ ((pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
        chartOf (MvPolynomial.uniqueAlgEquiv (FractionRing (MvPolynomial (Fin n) k)) (Fin 1))) ≫
          Pn.toSpec (FractionRing (MvPolynomial (Fin n) k)) 1) = 𝟙 _ := ha2
    have h2 : a1 ≫ (pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
        (chartOf (MvPolynomial.uniqueAlgEquiv (FractionRing (MvPolynomial (Fin n) k)) (Fin 1)) ≫
          Pn.toSpec (FractionRing (MvPolynomial (Fin n) k)) 1)) = 𝟙 _ :=
      (congrArg (a1 ≫ ·) (Category.assoc _ _ _).symm).trans h1
    rw [chartOf_comp] at h2
    exact h2
  obtain ⟨V, ι, hι, s, η, hs1, hs2⟩ := exists_spread (MvPolynomial (Fin n) k) (gj0 k n j) a1 ha
  set ι0 := pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫ (gU0 k n j).ι with hι0
  have pb : IsPullback (pullback.fst π (s ≫ (gU0 k n j).ι)) (pullback.snd π (s ≫ (gU0 k n j).ι))
      π (s ≫ (gU0 k n j).ι) := IsPullback.of_hasPullback _ _
  let a2 : Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin n) k))) ⟶
      pullback (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) := a1
  have hcond : (fibreι (genericLine hk hn h).π1 a1 ≫ (genericLine hk hn h).ρ) ≫ π =
      (pullback.snd (genericLine hk hn h).π1 a1 ≫ η) ≫ (s ≫ (gU0 k n j).ι) := by
    have c1 : pullback.fst π ι0 ≫ π = pullback.snd π ι0 ≫ ι0 := pullback.condition
    have c2 : pullback.fst (pullback.snd π ι0) a2 ≫ pullback.snd π ι0 =
        pullback.snd (pullback.snd π ι0) a2 ≫ a2 := pullback.condition
    have c3 : a2 ≫ ι0 = η ≫ s ≫ (gU0 k n j).ι := by
      calc a2 ≫ ι0 = (a2 ≫ pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k))) ≫
            (gU0 k n j).ι := (Category.assoc _ _ _).symm
        _ = (η ≫ s) ≫ (gU0 k n j).ι := by rw [← hs2]
        _ = η ≫ s ≫ (gU0 k n j).ι := Category.assoc _ _ _
    exact (calc (pullback.fst (pullback.snd π ι0) a2 ≫ pullback.fst π ι0) ≫ π
        = pullback.fst (pullback.snd π ι0) a2 ≫ (pullback.fst π ι0 ≫ π) := Category.assoc _ _ _
      _ = pullback.fst (pullback.snd π ι0) a2 ≫ (pullback.snd π ι0 ≫ ι0) := by rw [c1]
      _ = (pullback.fst (pullback.snd π ι0) a2 ≫ pullback.snd π ι0) ≫ ι0 :=
          (Category.assoc _ _ _).symm
      _ = (pullback.snd (pullback.snd π ι0) a2 ≫ a2) ≫ ι0 := by rw [c2]
      _ = pullback.snd (pullback.snd π ι0) a2 ≫ (a2 ≫ ι0) := Category.assoc _ _ _
      _ = pullback.snd (pullback.snd π ι0) a2 ≫ (η ≫ s ≫ (gU0 k n j).ι) := by rw [c3]
      _ = (pullback.snd (pullback.snd π ι0) a2 ≫ η) ≫ (s ≫ (gU0 k n j).ι) :=
          (Category.assoc _ _ _).symm)
  refine ⟨V, pullback π (s ≫ (gU0 k n j).ι), ι ≫ chart k n, pullback.snd _ _,
    s ≫ (gU0 k n j).ι, pullback.fst _ _,
    pullback.lift (fibreι (genericLine hk hn h).π1 a1 ≫ (genericLine hk hn h).ρ)
      (pullback.snd (genericLine hk hn h).π1 a1 ≫ η) hcond, ?_, ?_, pb, ?_, ?_⟩
  · haveI : IsOpenImmersion ι := hι
    have hfam := h.fam.of_isPullback pb
    refine ⟨inferInstance, ?_, ?_, hfam.smooth, hfam.projective, hfam.connected⟩
    · exact ⟨η.base (Classical.arbitrary _)⟩
    · intro hs
      exact chart_not_surjective hn (Function.Surjective.of_comp
        (show Function.Surjective ((chart k n).base ∘ ι.base) from hs))
  · exact fun x => isOfFinAddOrder_open_spec ι x
  · exact pullback.lift_fst _ _ _
  · intro v
    have key : (gU0 k n j).ι ≫ j ≫ Pn.toSpec k (n + 1) = gj0 k n j ≫ specPr (MvPolynomial (Fin n) k) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) := by
      rw [← Category.assoc, ← gj0_comp, Category.assoc, chartR_comp, spec_algebraMap_poly]
    have hv : v.1 ≫ ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) =
        𝟙 _ := by
      have := v.2
      simp only [Category.assoc, chart_comp] at this
      exact this
    have hu : (v.1 ≫ s ≫ (gU0 k n j).ι) ≫ j ≫ Pn.toSpec k (n + 1) = 𝟙 _ := by
      calc (v.1 ≫ s ≫ (gU0 k n j).ι) ≫ j ≫ Pn.toSpec k (n + 1)
          = v.1 ≫ s ≫ ((gU0 k n j).ι ≫ j ≫ Pn.toSpec k (n + 1)) := by simp only [Category.assoc]
        _ = v.1 ≫ (s ≫ gj0 k n j ≫ specPr (MvPolynomial (Fin n) k)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) := by
              rw [key]; simp only [Category.assoc]
        _ = 𝟙 _ := by rw [hs1]; exact hv
    obtain ⟨e, he⟩ := exists_fibre_iso pb v.1
    exact ⟨⟨_, hu⟩, e, he⟩

end KLOS.Ji

end
