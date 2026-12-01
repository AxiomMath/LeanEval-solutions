module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSpreadAux

set_option maxSynthPendingDepth 3

/-!
# Spreading out a projective morphism to `𝔸¹_K`; projectivity of the graph closure

* `exists_spread` (**proved**, standard limit argument, EGA IV 8 / Stacks 01ZM, 0C4Q):
  a projective morphism `f : X ⟶ 𝔸¹_K` over a field `K` of characteristic zero descends to a
  projective morphism `f₀ : X₀ ⟶ 𝔸¹_k` over a subfield `k ⊆ K` finitely generated over `ℚ`, which may
  be chosen to contain any given finite subset `F ⊆ K`.  Proof: `X ↪ ℙⁿ_{𝔸¹_K}` is cut out by a
  finitely generated ideal of `K[t][X₀,…,Xₙ]`; take `k` generated over `ℚ` by `F` and the
  coefficients of finitely many generators.
* `isProjectiveMorphism_graphToLine`: the graph closure `Γ ⟶ 𝔸¹_K` is projective.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

/-- A spreading out of a morphism `f : X ⟶ 𝔸¹_K` to a subfield `k ⊆ K` (finitely generated over
`ℚ`, containing `F`): `X ≅ X₀ ×_{𝔸¹_k} 𝔸¹_K` over `𝔸¹_K`. -/
structure Spread {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} (f : X ⟶ Line K)
    (F : Set K) where
  k : Type u
  [instField : Field k]
  [instAlg : Algebra k K]
  [instChar : CharZero k]
  fg : Algebra.EssFiniteType ℚ k
  subset : F ⊆ Set.range (algebraMap k K)
  X₀ : Scheme.{u}
  f₀ : X₀ ⟶ Line k
  proj : IsProjectiveMorphism f₀
  Ψ : X ≅ pullback f₀ (lineBC k K)
  Ψ_snd : Ψ.hom ≫ pullback.snd f₀ (lineBC k K) = f

/-- **Spreading out** a projective morphism to `𝔸¹_K` (EXTERNAL; see the module docstring). -/
theorem exists_spread {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} (f : X ⟶ Line K)
    (hf : IsProjectiveMorphism f) (F : Set K) (hF : F.Finite) : Nonempty (Spread f F) := by
  classical
  obtain ⟨s, T, fT, g, hproj, hpb⟩ := exists_projective_stage K f hf
  let k0 : IntermediateField ℚ K := IntermediateField.adjoin ℚ (↑(s ∪ hF.toFinset) : Set K)
  have hess : Algebra.EssFiniteType ℚ k0 :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_finset _)
  have hmem : ∀ a ∈ Algebra.adjoin ℤ (s : Set K), a ∈ k0 := by
    intro a ha
    have hle : Algebra.adjoin ℤ (s : Set K) ≤ k0.toSubalgebra.restrictScalars ℤ :=
      Algebra.adjoin_le (fun x hx => IntermediateField.subset_adjoin ℚ _
        (by simp [hx]))
    exact hle ha
  let φ : Algebra.adjoin ℤ (s : Set K) →+* k0 :=
    { toFun := fun a => ⟨a.1, hmem a.1 a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun a b => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun a b => Subtype.ext rfl }
  haveI : CharZero k0 := (RingHom.charZero_iff (algebraMap k0 K).injective).mpr inferInstance
  let q := AffineSpace.map PUnit.{u+1} (Spec.map (CommRingCat.ofHom φ))
  have hπ : AffineSpace.map PUnit.{u+1} (Spec.map (CommRingCat.ofHom
      (Algebra.adjoin ℤ (s : Set K)).val.toRingHom)) = lineBC k0 K ≫ q := by
    unfold lineBC KLOS.Descent.specExt
    rw [← AffineSpace.map_comp, ← Spec.map_comp]
    rfl
  rw [hπ] at hpb
  have ht := IsPullback.of_hasPullback fT q
  have hw : g ≫ fT = (f ≫ lineBC k0 K) ≫ q := by
    rw [Category.assoc]; exact hpb.w
  let g' : X ⟶ pullback fT q := pullback.lift g (f ≫ lineBC k0 K) hw
  have hpb2 : IsPullback (g' ≫ pullback.fst fT q) f fT (lineBC k0 K ≫ q) := by
    rw [show g' ≫ pullback.fst fT q = g from pullback.lift_fst _ _ _]
    exact hpb
  have hpb3 : IsPullback g' f (pullback.snd fT q) (lineBC k0 K) :=
    hpb2.of_right (pullback.lift_snd _ _ _) ht
  exact ⟨{ k := k0
           fg := hess
           subset := fun x hx => ⟨⟨x, IntermediateField.subset_adjoin ℚ _
             (by simp [hx, hF.mem_toFinset])⟩, rfl⟩
           X₀ := pullback fT q
           f₀ := pullback.snd fT q
           proj := IsProjectiveMorphism.baseChange hproj q
           Ψ := hpb3.isoPullback
           Ψ_snd := hpb3.isoPullback_hom_snd }⟩

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}

/-- The graph closure `Γ ⟶ 𝔸¹_K` is projective when `S` is projective over `K`: `Γ ↪ 𝔸¹_S` is a
closed immersion and `𝔸¹_S ⟶ 𝔸¹_K` is the base change of `gS`. -/
theorem isProjectiveMorphism_graphToLine (hgS : IsProjectiveMorphism gS) (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s₀ s₁ : Γ(L, ⊤)) :
    IsProjectiveMorphism (graphToLine L s₀ s₁ gS) := by
  have h1 : IsProjectiveMorphism (AffineSpace.map PUnit.{u+1} gS) :=
    isProjectiveMorphism_of_isPullback (AffineSpace.isPullback_map gS).flip hgS
  obtain ⟨n, j, hj, hjq⟩ := h1
  have := hj
  refine ⟨n, (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)).subschemeι ≫ j,
    inferInstance, ?_⟩
  rw [Category.assoc, hjq]
  rfl

end

end KLOS.Lsim

end
