module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrForms
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrGaloisAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrGaloisAut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrGaloisTrans

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C(C): Galois descent for the members `M_g` over closed points of `ℙ¹_k`

Let `g ∈ k[X₀, X₁]` be an irreducible binary form, not associated to `X₀`, `K'` an algebraic
closure of `k` (char `0`).  Over `K'`, `g = c ∏ ℓ_j` splits into linear forms; the zeros `p_j ∈ ℙ¹(K')`
are the geometric points over the closed point `g = 0` of `ℙ¹_k`.  The preimage of `M_g` in
`Z_{K'}` is the union of the geometric members `M_{p_j}` (`bcMember`), and `Gal(K'/k)` permutes
the `p_j` transitively, with `γ(M_{p}) = M_{γ p}`; hence the images `π(M_{p_j})` in `Z` all agree and
`M_g = π(M_{p_1})`.  So `M_g` is irreducible as soon as one (equivalently every) geometric member
`M_{p_j}` is.

Leaves (proved):
* `preimage_pencilFormZero` (C1) : `π⁻¹ M_g = ⋃_{p root of g} M_p`;
* `image_bcMember_eq` (C2) : Galois conjugate roots have the same image in `Z`.
(The algebra of binary forms, `exists_isRootPt`/`not_isRootPt_zero`, is proved in `PencilSurfaceIrrForms`.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace KLOS.Lsim.Dense

section Galois

variable {Z : Scheme.{u}} {k : Type u} [Field k] (gS : Z ⟶ Spec (.of k)) (K' : Type u) [Field K']
  [Algebra k K'] (L : Z.Modules)

/-- **Leaf C1.**  The preimage in `Z_{K'}` of `M_g = Z(g(σ, -τ))` is the union of the geometric
members `M_p` over the zeros `p ∈ ℙ¹(K')` of `g` (`g = c ∏ (X₀ - u_j X₁)` over `K' = k̄`; a product
lies in the maximal ideal of a stalk iff a factor does; the stalk maps of `π` are local). -/
theorem preimage_pencilFormZero [IsAlgClosed K']
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L] (σ τ : Γ(L, ⊤))
    (g : MvPolynomial (Fin 2) k) (hh : g.IsHomogeneous g.totalDegree) (hg0 : g ≠ 0) :
    bcP gS K' ⁻¹' KLOS.pencilFormZero L σ τ gS g =
      ⋃ p ∈ {p : Option K' | IsRootPt (K' := K') g p}, bcMember gS K' L σ τ p := by
  ext x'
  have := mem_preimage_pencilFormZero_iff gS K' L σ τ g hh hg0 x'
  simpa only [Set.mem_iUnion, exists_prop] using this

/-- **Leaf C2 (Galois).**  If `g` is irreducible over `k` and `K'` is an algebraic closure, the zeros of
`g` in `ℙ¹(K')` are `Gal(K'/k)`-conjugate; an automorphism `γ` of `K'` induces an automorphism
`γ_W` of `Z_{K'}` over `Z` with `γ_W(M_p) = M_{γ p}`, so the images in `Z` coincide. -/
theorem image_bcMember_eq [IsAlgClosure k K']
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L] (σ τ : Γ(L, ⊤))
    (g : MvPolynomial (Fin 2) k) (hh : g.IsHomogeneous g.totalDegree) (hirr : Irreducible g)
    (p p' : Option K') (hp : IsRootPt (K' := K') g p) (hp' : IsRootPt (K' := K') g p') :
    bcP gS K' '' bcMember gS K' L σ τ p = bcP gS K' '' bcMember gS K' L σ τ p' := by
  have hsub : ∀ (γ : K' ≃ₐ[k] K') (t : K'),
      bcP gS K' '' bcMember gS K' L σ τ (some (γ t)) ⊆ bcP gS K' '' bcMember gS K' L σ τ (some t) := by
    rintro γ t _ ⟨x', hx', rfl⟩
    refine ⟨bcAut gS K' γ x', ?_, ?_⟩
    · rw [← bcAut_preimage_bcMember_some gS K' L γ σ τ t] at hx'
      exact hx'
    · have := congrArg (fun φ => φ.base x') (bcAut_bcP gS K' γ)
      exact this
  haveI : IsAlgClosed K' := IsAlgClosure.isAlgClosed k
  cases p with
  | none =>
    cases p' with
    | none => rfl
    | some u' => exact absurd hp (not_isRootPt_none_of_some g hh hirr u' hp')
  | some u =>
    cases p' with
    | none => exact absurd hp' (not_isRootPt_none_of_some g hh hirr u hp)
    | some u' =>
      obtain ⟨γ, hγ⟩ := exists_algEquiv_of_some g hh hirr u u' hp hp'
      apply Set.Subset.antisymm
      · have := hsub γ.symm u'
        rwa [show γ.symm u' = u by rw [AlgEquiv.symm_apply_eq]; exact hγ.symm] at this
      · have := hsub γ u
        rwa [hγ] at this

/-- **Leaf C (assembled).**  If `g` is an irreducible binary form, not associated to `X₀`, and every
geometric member `M_p` (`p` a zero of `g`; automatically `p ≠ [0:1]`) is irreducible, then the member
`M_g` over the closed point `g = 0` of `ℙ¹_k` is irreducible. -/
theorem isIrreducible_pencilFormZero_of_geom [IsAlgClosure k K']
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L] (σ τ : Γ(L, ⊤))
    (g : MvPolynomial (Fin 2) k) (hh : g.IsHomogeneous g.totalDegree) (hirr : Irreducible g)
    (hX0 : ¬ Associated g (MvPolynomial.X 0))
    (hgeo : ∀ p : Option K', IsRootPt (K' := K') g p → p ≠ some 0 →
      IsIrreducible (bcMember gS K' L σ τ p)) :
    IsIrreducible (KLOS.pencilFormZero L σ τ gS g) := by
  haveI : IsAlgClosed K' := IsAlgClosure.isAlgClosed k
  obtain ⟨p₀, hp₀⟩ := exists_isRootPt K' g hh hirr
  have hp₀' : p₀ ≠ some 0 := fun h => not_isRootPt_zero K' g hh hirr hX0 (h ▸ hp₀)
  have hpre := preimage_pencilFormZero gS K' L σ τ g hh hirr.ne_zero
  have key : KLOS.pencilFormZero L σ τ gS g = bcP gS K' '' bcMember gS K' L σ τ p₀ := by
    rw [← bcP_image_preimage gS K' (KLOS.pencilFormZero L σ τ gS g), hpre, Set.image_iUnion₂]
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨p, hp, hx⟩
      exact (image_bcMember_eq gS K' L σ τ g hh hirr p p₀ hp hp₀) ▸ hx
    · intro hx
      exact ⟨p₀, hp₀, hx⟩
  rw [key]
  exact (hgeo p₀ hp₀ hp₀').image _ (bcP gS K').base.hom.continuous.continuousOn

end Galois

end KLOS.Lsim.Dense

end
