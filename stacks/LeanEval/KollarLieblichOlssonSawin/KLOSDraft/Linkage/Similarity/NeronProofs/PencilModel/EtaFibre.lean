module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicWitness
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaFibreIrr

set_option maxSynthPendingDepth 3

/-!
# `EtaFibre`: the fibre of `W ⟶ S` over a base point `p_i` and its generic point `η_i`

`Γ ⊂ 𝔸¹_S` is the zero scheme of `s₀ + t s₁`; over a base point `p_i` both `s₀, s₁` vanish, so the
fibre of `Γ` over `p_i` is the whole line `𝔸¹_{κ(p_i)}`, and the fibre of `W = Γ|_{U₀}` is the open
part of it over `U₀ ⊂ 𝔸¹_K`.  It is irreducible, closed, and its generic point has coheight one in `W`.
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

/-- The fibre of `W ⟶ S` over the base point `p i` (as a set). -/
def GraphModel.fibreSet (P : GraphModel L s₀ s₁ gS r p V G J B hG) (i : Fin r) :
    Set (graphOver L s₀ s₁ gS P.Uo) :=
  graphOverToS L s₀ s₁ gS P.Uo ⁻¹' {p i}

theorem GraphModel.isClosed_fibreSet (P : GraphModel L s₀ s₁ gS r p V G J B hG) (i : Fin r)
    (hpc : IsClosed ({p i} : Set S)) : IsClosed (P.fibreSet i) :=
  hpc.preimage (graphOverToS L s₀ s₁ gS P.Uo).continuous

variable [IsIntegral S] [IsLocallyNoetherian S] [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]

/-- The fibre of `W` over a base point is nonempty and irreducible: it is an open subset (the
preimage of `U₀`, nonempty as `W` is, and `𝔸¹_{κ(p_i)} ⟶ 𝔸¹_K` is surjective) of the line
`𝔸¹_{κ(p_i)} = Γ_{p_i}` (`s₀(p_i) = s₁(p_i) = 0` so `s₀ + t s₁` vanishes identically on it). -/
theorem GraphModel.isIrreducible_fibreSet (P : GraphModel L s₀ s₁ gS r p V G J B hG) (i : Fin r)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)]
    (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p) :
    IsIrreducible (P.fibreSet i) := by
  classical
  let Zs := Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)
  let Wι := (graphToLine L s₀ s₁ gS ⁻¹ᵁ P.Uo).ι
  let φ : graphOver L s₀ s₁ gS P.Uo ⟶ 𝔸(PUnit.{u+1}; S) := Wι ≫ Zs.subschemeι
  have hemb : Topology.IsEmbedding φ :=
    (Zs.subschemeι.isClosedEmbedding).isEmbedding.comp (Wι.isOpenEmbedding).isEmbedding
  let Zi : Set 𝔸(PUnit.{u+1}; S) :=
    (lineToBase S) ⁻¹' {p i} ∩ (AffineSpace.map PUnit.{u+1} gS) ⁻¹' (P.Uo : Set _)
  have hrange : Zi ⊆ Set.range φ := by
    rintro x ⟨hx1, hx2⟩
    have hxz : x ∈ Set.range Zs.subschemeι := by
      rw [EtaIrr.range_zeroScheme_subschemeι]
      have hp : lineToBase S x ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := by
        rw [hbase, show lineToBase S x = p i from hx1]; exact ⟨i, rfl⟩
      exact EtaIrr.mem_zeroSetOf_graphSec L s₀ s₁ x hp.1 hp.2
    obtain ⟨y, rfl⟩ := hxz
    exact ⟨⟨y, hx2⟩, rfl⟩
  have hF : P.fibreSet i = φ ⁻¹' Zi := by
    ext w
    exact ⟨fun h => ⟨h, w.2⟩, fun h => h.1⟩
  have hne : Zi.Nonempty := by
    obtain ⟨w0⟩ : Nonempty (graphOver L s₀ s₁ gS P.Uo) := inferInstance
    obtain ⟨a, ha1, ha2⟩ := EtaIrr.exists_line_pt gS (p i)
      (AffineSpace.map PUnit.{u+1} gS (φ w0))
    refine ⟨a, ha1, ?_⟩
    show AffineSpace.map PUnit.{u+1} gS a ∈ (P.Uo : Set _)
    rw [ha2]; exact w0.2
  have hZi : IsIrreducible Zi :=
    EtaIrr.isIrreducible_inter_of_isOpen (EtaIrr.isIrreducible_fibre_line S (p i))
      (P.Uo.2.preimage (Scheme.Hom.continuous _)) hne
  rw [hF]
  refine EtaIrr.isIrreducible_of_isInducing hemb.isInducing ?_
  rw [Set.image_preimage_eq_of_subset hrange]
  exact hZi

end

end KLOS.Lsim

end
