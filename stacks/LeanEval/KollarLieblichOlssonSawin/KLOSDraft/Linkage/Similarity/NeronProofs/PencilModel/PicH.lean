module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH4
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH5

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false



/-!
# `PicH`: the data `PicAlg.Data` of the `Cl(W)`-computation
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


variable {hS : NPVar S K gS} [IsIntegral S] [IsLocallyNoetherian S]
  (hdim : topologicalKrullDim S = 2)
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  (hp : Function.Injective p) (hpc : ∀ i, IsClosed ({p i} : Set S))
  (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
  (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)})
  (hGcof : Gᶜ.Finite)
  (hBsub : ∀ j, ∃ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
      closure {(B j).1} ⊆ pencilFormZero L s₀ s₁ gS g)
  (hBcomp : ∀ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree → Irreducible g →
      ¬ IsIrreducible (pencilFormZero L s₀ s₁ gS g) →
      ∀ y : CodimOne S, IsMinPt (pencilFormZero L s₀ s₁ gS g) y.1 → ∃ j, B j = y)
  (hBirr : ∃ (j : J) (u : K), closure {(B j).1} = zeroSetOf L (pencilSec L s₀ s₁ u gS))


open Classical in
include hS hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr in
/-- **The geometric input of the `Cl(W)`-computation**: `PicAlg.Data`. -/
theorem exists_locData [IsNoetherian S] (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η) (M : Fin r → J → ℕ)
    (hM : ∀ (u : RatPt (P.j ≫ P1.toSpec P.k))
      (pu : Fin r → CodimOne (pencilMember L s₀ s₁ (P.par u) gS)),
      (∀ i, (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 = p i) → ∀ i j,
      M i j = (intersMult (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 (B j).1).toNat) :
    ∃ (bad : Finset (CodimOne V.toScheme)) (mrow : CodimOne V.toScheme → Fin r → ℤ),
      PicAlg.Data (picardToWeilDivisorClassGroup V.toScheme)
        ((picardToWeilDivisorClassGroup (graphOver L s₀ s₁ gS P.Uo)).comp
          (pullbackPicardHom P.πW))
        (fun i => ptClass (η i)) bad (fun b => ptClass b) mrow (fun j => divClassV V (B j))
        (fun j i => (M i j : ℤ)) := by
  classical
  haveI hWN : IsNoetherian (graphOver L s₀ s₁ gS P.Uo) := P.isNoetherian_W
  haveI hVN : IsNoetherian V.toScheme := isNoetherian_opens V
  obtain ⟨od⟩ := exists_openData P η hη hpc hbase
  have hY := stalk_ufd_V hV
  have hgen : ∀ b : PrimeDivisor V.toScheme,
      P.πW (genericPoint (graphOver L s₀ s₁ gS P.Uo)) ∉ closure {b.genericPoint} := by
    intro b; rw [od.πW_generic]; exact genericPoint_notMem_closure_primeDivisor b
  have hηinj : Function.Injective η := by
    intro i i' h
    apply hp
    rw [← hη.over_p i, ← hη.over_p i', h]
  haveI hNW0 : Nonempty (P.W0 η).toScheme := ⟨w0pt P η⟩
  haveI hNV0 : Nonempty od.V0.toScheme := ⟨od.e.hom (w0pt P η)⟩
  haveI : TopologicalSpace.NoetherianSpace V.toScheme := inferInstance
  obtain ⟨F, hF⟩ := exists_finset_codimOne_notMem od.V0 (by
    obtain ⟨x⟩ := hNV0
    exact ⟨od.V0.ι x, x.2⟩)
  have hbij := picV_bijective hV
  refine ⟨F, mrowOf hY P.πW hgen η, ?_, ?_, ?_, ?_, ?_⟩
  · -- H1
    intro y c h
    haveI : IsDominant (P.W0 η).ι := isDominant_opensι (U := P.W0 η)
    haveI : IsDominant od.V0.ι := isDominant_opensι (U := od.V0)
    haveI : IsNoetherian (P.W0 η).toScheme := isNoetherian_opens _
    haveI : IsNoetherian od.V0.toScheme := isNoetherian_opens _
    exact H1_abstract P.πW (P.W0 η).ι od.V0.ι od.e od.he η (fun i => by
      intro hmem
      have := (P.mem_W0_iff η (η i).1).1 (by simpa using hmem) i
      exact this (specializes_refl _)) F (fun b => by
        rw [hF b]; simp) y c h
  · -- H2
    intro β hβ y hy
    obtain ⟨y0, h1, h2⟩ := c1_pullback_eq_sum hY P.πW hgen η hηinj β (fun w hw => by
      apply od.eq_eta_of_bad β ((hF β).1 hβ) w
      simpa [genericPoint_codimOneEquivPrimeDivisor] using hw)
    have : y = y0 := hbij.1 (hy.trans h1.symm)
    subst this
    exact h2
  · exact locH3 hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη od hY hgen F hF (hS := hS)
  · intro j
    obtain ⟨β, hβF, -, h1, h2⟩ := locH4 hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη od hY hgen F hF M hM (hS := hS) j
    exact ⟨β, hβF, h1, h2⟩
  · exact locH5 hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη od hY hgen F hF M hM (hS := hS)

end

end KLOS.Lsim

end
