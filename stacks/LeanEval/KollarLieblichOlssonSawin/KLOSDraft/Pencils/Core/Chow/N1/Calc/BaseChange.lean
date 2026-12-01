module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Def
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.VanishingBaseChange

set_option maxSynthPendingDepth 3

/-!
# Base change of the ideal of a geometric component (N1.3/N1.4, the calculus part)

If `Ω ⊆ Ω'` are algebraically closed and `Γ ⊆ X_Ω` is irreducible closed, the vanishing ideal of
the preimage of `Γ` in `X_{Ω'}` is the extension of the vanishing ideal of `Γ`
(`Γ` is geometrically irreducible and reduced, vanishing ideals of varieties commute with
field extension).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

open KLOS.Chow.N1.Calc.BaseChange

theorem fst_xmap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) (w : XA f B) :
    pullback.fst f (specOver k A) (xmap f φ w) = pullback.fst f (specOver k B) w := by
  have : xmap f φ ≫ pullback.fst f (specOver k A) = pullback.fst f (specOver k B) := by
    simp [xmap]
  rw [← this]; rfl

/-- `D1`: the component `Γ'` over `Ω'` is the full preimage of `Γ`. -/
theorem comp_eq_preimage (ι : X ⟶ PS m k) (hι : IsClosedImmersion ι)
    (hf : f = ι ≫ projModelToSpec k m)
    (Ω Ω' : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra k Ω']
    [IsAlgClosed Ω'] (τ : Ω →ₐ[k] Ω') (y : X)
    {Γ : Set (XA f Ω)} (hΓ : IsComp (divA f Ω y) Γ)
    {Γ' : Set (XA f Ω')} (hΓ' : IsComp (divA f Ω' y) Γ') (hsub : xmap f τ '' Γ' ⊆ Γ) :
    Γ' = xmap f τ ⁻¹' Γ := by
  have hdivcl : ∀ (A : Type u) [CommRing A] [Algebra k A], IsClosed (divA f A y) := fun A _ _ =>
    isClosed_closure.preimage (pullback.fst f (specOver k A)).continuous
  have hΓcl : IsClosed Γ := hΓ.isClosed (hdivcl Ω)
  have hirr : IsIrreducible (xmap f τ ⁻¹' Γ) :=
    preimage_irreducible Ω Ω' τ hΓ.1
  symm
  refine hΓ'.2.2 _ hirr ?_ (fun w hw => hsub ⟨w, hw, rfl⟩)
  intro w hw
  have := hΓ.2.1 hw
  simp only [divA, Set.mem_preimage] at this ⊢
  rwa [fst_xmap] at this

/-- **(B)** `IdealBaseChange` for the calculus of `(ι, t)`. -/
theorem calculus_idealBaseChange [CharZero k] (ι : X ⟶ PS m k) (hι : IsClosedImmersion ι)
    (hf : f = ι ≫ projModelToSpec k m)
    (hred : ∀ (K : Type u) [Field K] [Algebra k K], IsReduced (XA f K)) (t : ℕ)
    (J : Set (CodimOne X)) :
    (calculus ι hι hf hred t).IdealBaseChange J := by
  intro Ω Ω' _ _ _ _ _ _ τ y _ Γ hΓ Γ' hΓ' hsub
  have hpre := comp_eq_preimage ι hι hf Ω Ω' τ y.1 hΓ hΓ' hsub
  have hΓcl : IsClosed Γ := hΓ.isClosed
    (isClosed_closure.preimage (pullback.fst f (specOver k Ω)).continuous)
  have hvan := van_baseChange ι hf t Ω Ω' τ hΓ.1 hΓcl
  rw [← hpre] at hvan
  -- membership in the ideal is vanishing of the form
  have hmem : ∀ (A : Type u) [Field A] [Algebra k A] (S : Set (XA f A))
      (c : Fin (calculus ι hι hf hred t).M → A),
      c ∈ (calculus ι hι hf hred t).ideal A S ↔ formOf ι t A c ∈ Van ι hf t A S := by
    intro A _ _ S c
    rw [mem_Van]
    exact ⟨fun h => ⟨formOf_isHomogeneous ι t A c, h⟩, fun h => h.2⟩
  apply le_antisymm
  · intro c' hc'
    rw [hmem] at hc'
    rw [hvan] at hc'
    have key : ∀ F' ∈ Submodule.span Ω' ((fun F : Poly m Ω => MvPolynomial.map τ.toRingHom F) ''
        (Van ι hf t Ω Γ : Set (Poly m Ω))), ∃ c'' ∈ Submodule.span Ω'
          ((fun c : Fin (calculus ι hι hf hred t).M → Ω => fun i => τ (c i)) ''
            ((calculus ι hι hf hred t).ideal Ω Γ : Set _)),
        ∃ G' ∈ jSpan ι t Ω', F' = G' + formOf ι t Ω' c'' := by
      intro F' hF'
      induction hF' using Submodule.span_induction with
      | mem F' hF' =>
        obtain ⟨F0, hF0, rfl⟩ := hF'
        obtain ⟨G, hG, d, hd⟩ := exists_decomp ι t Ω (mem_Van.1 hF0).1
        have hGvan : G ∈ Van ι hf t Ω Γ :=
          mem_Van.2 ⟨jSpan_isHomogeneous ι t Ω hG, fun w _ => jSpan_mem_ptA ι t Ω hf w hG⟩
        have hdvan : formOf ι t Ω d ∈ Van ι hf t Ω Γ := by
          have : formOf ι t Ω d = F0 - G := by rw [hd]; abel
          rw [this]; exact Submodule.sub_mem _ hF0 hGvan
        have hdid : d ∈ (calculus ι hι hf hred t).ideal Ω Γ := (hmem Ω Γ d).2 hdvan
        refine ⟨fun i => τ (d i), Submodule.subset_span ⟨d, hdid, rfl⟩,
          MvPolynomial.map τ.toRingHom G, jSpan_map ι t Ω τ hG, ?_⟩
        have h1 : formOf ι t Ω' (fun i : Fin (calculus ι hι hf hred t).M => τ (d i)) =
            MvPolynomial.map τ.toRingHom (formOf ι t Ω d) := formOf_map ι t τ d
        show MvPolynomial.map τ.toRingHom F0 = _
        rw [hd, map_add, h1]
      | zero => exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by rw [zero_add]; exact (formOf_zero ι t Ω').symm⟩
      | add F F' _ _ h h' =>
        obtain ⟨c, hc, G, hG, rfl⟩ := h
        obtain ⟨c', hc', G', hG', rfl⟩ := h'
        exact ⟨c + c', Submodule.add_mem _ hc hc', G + G', Submodule.add_mem _ hG hG',
          by
            have h1 : formOf ι t Ω' (c + c') = formOf ι t Ω' c + formOf ι t Ω' c' :=
              formOf_add ι t Ω' c c'
            rw [h1]; abel⟩
      | smul a F _ h =>
        obtain ⟨c, hc, G, hG, rfl⟩ := h
        refine ⟨a • c, Submodule.smul_mem _ _ hc, a • G, Submodule.smul_mem _ _ hG, ?_⟩
        have h1 : formOf ι t Ω' (a • c) = MvPolynomial.C a * formOf ι t Ω' c :=
          formOf_smul ι t Ω' a c
        rw [h1, smul_add]
        simp only [MvPolynomial.smul_eq_C_mul]
    obtain ⟨c'', hc'', G', hG', h⟩ := key _ hc'
    have : formOf ι t Ω' (c' - c'') = G' := by
      have h2 : formOf ι t Ω' c' = formOf ι t Ω' (c' - c'') + formOf ι t Ω' c'' := by
        have h1 : formOf ι t Ω' (c' - c'' + c'') = formOf ι t Ω' (c' - c'') + formOf ι t Ω' c'' :=
          formOf_add ι t Ω' _ _
        rw [← h1]; simp
      rw [h] at h2
      exact (add_right_cancel h2).symm
    have h0 := eq_zero_of_formOf_mem_jSpan ι t Ω' (c := c' - c'') (this ▸ hG')
    have : c' = c'' := sub_eq_zero.1 h0
    exact this ▸ hc''
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, rfl⟩ 
    intro w' hw'
    exact ((calculus ι hι hf hred t).bs_map τ c w').2 (hsub ⟨w', hw', rfl⟩ |> hc)

end KLOS.Chow.N1.Calc

end
