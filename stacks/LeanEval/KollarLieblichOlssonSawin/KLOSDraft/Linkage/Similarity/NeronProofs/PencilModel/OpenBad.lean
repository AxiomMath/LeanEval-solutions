module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.OpenW0
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.OpenFibre2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.OpenBadAux

set_option maxSynthPendingDepth 3

/-!
# `OpenBad`: a codimension-one point of `V` outside `V₀` is a generic point of a component of some `M_g`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup GraphModel.instField GraphModel.instAlg

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}

/-- (K1) A point of `W₀` does not lie over `{s₁ = 0}`. -/
theorem GraphModel.notMem_zeroSetOf_of_mem_W0 (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η)
    (hpc : ∀ i, IsClosed ({p i} : Set S))
    (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
    (w : graphOver L s₀ s₁ gS P.Uo) (hw : w ∈ P.W0 η) :
    graphOverToS L s₀ s₁ gS P.Uo w ∉ zeroSetOf L s₁ := by
  intro h1
  have h0 : graphOverToS L s₀ s₁ gS P.Uo w ∈ zeroSetOf L s₀ :=
    graphToS_mem_zeroSetOf_zero ((graphToLine L s₀ s₁ gS ⁻¹ᵁ P.Uo).ι w) h1
  have hr : graphOverToS L s₀ s₁ gS P.Uo w ∈ Set.range p := hbase ▸ ⟨h0, h1⟩
  obtain ⟨i, hi⟩ := P.exists_eta_specializes η hη hpc hbase w hr
  exact (P.mem_W0_iff η w).1 hw i hi

/-- The generic point of `W` lies in `W₀`. -/
theorem GraphModel.genericPoint_mem_W0' (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) :
    genericPoint (graphOver L s₀ s₁ gS P.Uo) ∈ P.W0 η := by
  rw [GraphModel.mem_W0_iff]
  intro i hi
  have hmax : IsMax (η i).1 := by
    intro y hy
    have h1 : (η i).1 ⤳ genericPoint (graphOver L s₀ s₁ gS P.Uo) := hi
    have h2 : genericPoint (graphOver L s₀ s₁ gS P.Uo) ⤳ (η i).1 :=
      (genericPoint_spec _).specializes trivial
    have h3 : (η i).1 = genericPoint (graphOver L s₀ s₁ gS P.Uo) := (h1.antisymm h2).eq
    rw [h3]
    exact (genericPoint_spec _).specializes trivial
  have := (η i).2
  rw [Order.coheight_eq_zero.2 hmax] at this
  exact absurd this (by simp)

/-- A point of `W₀` maps into `V₀`. -/
theorem GraphModel.πW_mem_V0' (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo))
    (V0 : V.toScheme.Opens) (e : (P.W0 η).toScheme ≅ V0.toScheme)
    (he : (P.W0 η).ι ≫ P.πW = e.hom ≫ V0.ι)
    (w : graphOver L s₀ s₁ gS P.Uo) (hw : w ∈ P.W0 η) : P.πW w ∈ V0 := by
  have := congrArg (fun φ => φ (⟨w, hw⟩ : (P.W0 η).toScheme)) he
  change P.πW w = V0.ι (e.hom ⟨w, hw⟩) at this
  rw [this]
  exact (e.hom ⟨w, hw⟩).2

/-- The graph projection `π_W` maps the generic point to the generic point. -/
theorem GraphModel.πW_generic' (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsIntegral V.toScheme]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo))
    (V0 : V.toScheme.Opens) (e : (P.W0 η).toScheme ≅ V0.toScheme)
    (he : (P.W0 η).ι ≫ P.πW = e.hom ≫ V0.ι) :
    P.πW (genericPoint (graphOver L s₀ s₁ gS P.Uo)) = genericPoint V.toScheme := by
  let w0 : (P.W0 η).toScheme := ⟨genericPoint (graphOver L s₀ s₁ gS P.Uo),
    P.genericPoint_mem_W0' η⟩
  have h0 : P.πW (genericPoint (graphOver L s₀ s₁ gS P.Uo)) = V0.ι (e.hom w0) :=
    congrArg (fun φ => φ w0) he
  rw [h0]
  haveI : Nonempty (P.W0 η).toScheme := ⟨w0⟩
  haveI : Nonempty V0.toScheme := ⟨e.hom w0⟩
  have h1 : (P.W0 η).ι (genericPoint (P.W0 η).toScheme) =
      genericPoint (graphOver L s₀ s₁ gS P.Uo) :=
    genericPoint_eq_of_isOpenImmersion _
  have h2 : w0 = genericPoint (P.W0 η).toScheme := by
    apply (P.W0 η).ι.isOpenEmbedding.injective
    rw [h1]; rfl
  rw [h2, genericPoint_eq_of_isOpenImmersion e.hom, genericPoint_eq_of_isOpenImmersion V0.ι]

/-- **Bad primes of `V` are generic points of components of some `M_g`.**  Here `V₀ = π(W₀)` is
`{x ∈ V : s₁(x) ≠ 0, -s₀/s₁(x) ∈ U₀}`.  If `s₁(b) = 0` take `g = Y` (the form of `∞`, `M_Y = Z(s₁)`);
otherwise `ρ = -s₀/s₁ : {s₁ ≠ 0} → 𝔸¹_K` sends `b` to a point outside `U₀` (a closed point, as
`U₀ ≠ ∅`), take `g` the homogenisation of its irreducible polynomial.  Then `M_g ∩ {s₁ ≠ 0} = ρ⁻¹(that point)`
is disjoint from `V₀`, and any `z ∈ M_g` generalising `b` is not the generic point (which lies in `V₀`)
and `b` has coheight one, so `z = b`. -/
theorem GraphModel.exists_bad_form (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsIntegral V.toScheme]
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η)
    (hpc : ∀ i, IsClosed ({p i} : Set S))
    (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
    (V0 : V.toScheme.Opens) (e : (P.W0 η).toScheme ≅ V0.toScheme)
    (he : (P.W0 η).ι ≫ P.πW = e.hom ≫ V0.ι) :
    ∀ b : CodimOne V.toScheme, b.1 ∉ V0 → ∃ g : MvPolynomial (Fin 2) K,
      g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
        IsMinPt (pencilFormZero L s₀ s₁ gS g) (V.ι b.1) := by
  intro b hb
  set ξW := genericPoint (graphOver L s₀ s₁ gS P.Uo) with hξW
  set wξ : graphZ L s₀ s₁ := (graphToLine L s₀ s₁ gS ⁻¹ᵁ P.Uo).ι ξW with hwξ
  have hξW0 : ξW ∈ P.W0 η := P.genericPoint_mem_W0' η
  have hξs1 : graphOverToS L s₀ s₁ gS P.Uo ξW ∉ zeroSetOf L s₁ :=
    P.notMem_zeroSetOf_of_mem_W0 η hη hpc hbase ξW hξW0
  have hπξ : V.ι (genericPoint V.toScheme) = graphOverToS L s₀ s₁ gS P.Uo ξW := by
    rw [← P.πW_ι, ← P.πW_generic' η V0 e he]; rfl
  by_cases hs : V.ι b.1 ∈ zeroSetOf L s₁
  · -- `b` lies over `s₁ = 0`: take `g = X₁`
    refine ⟨MvPolynomial.X 1, ?_, ?_, ?_⟩
    · rw [MvPolynomial.totalDegree_X]; exact MvPolynomial.isHomogeneous_X K 1
    · have := MvPolynomial.irreducible_mul_X_add (1 : MvPolynomial (Fin 2) K) 0 (1 : Fin 2)
        one_ne_zero (by simp) (by simp) isRelPrime_one_left
      simpa using this
    · rw [pencilFormZero_X_one]
      exact isMinPt_of_generic V _ b hs (by rw [hπξ]; exact hξs1)
  · -- `b` lies over `s₁ ≠ 0`
    obtain ⟨g', hg', hcomm⟩ := exists_isIso_graphZ_restrict (L := L) (s₀ := s₀) (s₁ := s₁)
      (Stacks.NonvanishingOpen.nonvanishingOpen S L s₁) (fun y hy hy' => hy' hy)
    have hsx : V.ι b.1 ∈ Stacks.NonvanishingOpen.nonvanishingOpen S L s₁ :=
      Classical.not_not.1 hs
    obtain ⟨wb', hwb'⟩ : ∃ wb', g'.base wb' =
        (⟨V.ι b.1, hsx⟩ : (Stacks.NonvanishingOpen.nonvanishingOpen S L s₁).toScheme) :=
      (inferInstance : Surjective g').surj _
    set wb : graphZ L s₀ s₁ := (graphToS L s₀ s₁ ⁻¹ᵁ
      (Stacks.NonvanishingOpen.nonvanishingOpen S L s₁)).ι wb' with hwb
    have hwbx : (graphToS L s₀ s₁).base wb = V.ι b.1 := by
      have := congrArg (fun φ => φ.base wb') hcomm
      simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at this
      rw [hwb]
      refine this.trans ?_
      rw [hwb']
      rfl
    -- the image of `wb` in `𝔸¹_K` is not in `U₀`
    have hUo : (graphToLine L s₀ s₁ gS).base wb ∉ P.Uo := by
      intro hmem
      let w' : graphOver L s₀ s₁ gS P.Uo := ⟨wb, hmem⟩
      have hw'x : graphOverToS L s₀ s₁ gS P.Uo w' = V.ι b.1 := hwbx
      have hw'0 : w' ∈ P.W0 η := by
        rw [GraphModel.mem_W0_iff]
        intro i hi
        have h1 := hi.map (graphOverToS L s₀ s₁ gS P.Uo).continuous
        rw [hη.over_p i, hw'x] at h1
        have h2 : V.ι b.1 ∈ closure {p i} := specializes_iff_mem_closure.1 h1
        rw [(hpc i).closure_eq] at h2
        apply hs
        have h3 : V.ι b.1 ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := by
          rw [hbase]; exact ⟨i, (Set.mem_singleton_iff.1 h2).symm⟩
        exact h3.2
      have h4 : P.πW w' ∈ V0 := P.πW_mem_V0' η V0 e he w' hw'0
      have h5 : P.πW w' = b.1 := by
        apply V.ι.isOpenEmbedding.injective
        rw [← hw'x, ← P.πW_ι]
        rfl
      exact hb (h5 ▸ h4)
    have hnonempty : ((P.Uo : Set (Line K))).Nonempty := ⟨(graphToLine L s₀ s₁ gS).base wξ, ξW.2⟩
    obtain ⟨Q, hQ, hρ⟩ := exists_polyPt_of_not_mem_open ((graphToLine L s₀ s₁ gS).base wb)
      (fun h => hUo (h P.Uo hnonempty))
    obtain ⟨g, hg, hirr, htd⟩ := exists_homogenization Q hQ
    refine ⟨g, htd ▸ hg.homog, hirr, ?_⟩
    haveI : SmoothOfRelativeDimension 1 (graphOverToLine L s₀ s₁ gS P.Uo) := P.smooth_W
    haveI : Smooth (graphOverToLine L s₀ s₁ gS P.Uo) :=
      SmoothOfRelativeDimension.smooth (n := 1) (f := graphOverToLine L s₀ s₁ gS P.Uo)
    refine isMinPt_of_generic V _ b ?_ ?_
    · rw [← hwbx]
      exact (mem_pencilFormZero_iff_graphToLine hQ hg wb (hwbx ▸ hs)).2 hρ
    · rw [hπξ]
      intro hmem
      have hmem' : (graphToS L s₀ s₁).base wξ ∈ pencilFormZero L s₀ s₁ gS g := hmem
      have h1 := (mem_pencilFormZero_iff_graphToLine hQ hg wξ hξs1).1 hmem'
      obtain ⟨y, hyc, hne⟩ := exists_proper_generalization_polyPt hQ
      exact flat_generic_ne (graphOverToLine L s₀ s₁ gS P.Uo) ξW
        (fun w => (genericPoint_spec _).specializes trivial) (polyPt Q hQ)
        (fun z hz => polyPt_specializes_eq hQ hz) y hyc hne h1


end

end KLOS.Lsim

end
