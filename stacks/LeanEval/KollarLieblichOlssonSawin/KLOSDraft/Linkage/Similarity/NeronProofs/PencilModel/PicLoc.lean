module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# `PicLoc`: `rel_Cl`, `relComplete_Cl` from the `Cl(W)` data (book 8.4.7 step (d))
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


include hS hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr in
/-- The multiplicity matrix `M i j = i_{p_i}(B_j, C_u)` (independent of `u`: both equal the
coefficient of `E_i` in the pullback `π_W^* B_j`, `locH4_exists`). -/
theorem exists_M [IsNoetherian S] (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η) :
    ∃ M : Fin r → J → ℕ, ∀ (u : RatPt (P.j ≫ P1.toSpec P.k))
      (pu : Fin r → CodimOne (pencilMember L s₀ s₁ (P.par u) gS)),
      (∀ i, (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 = p i) → ∀ i j,
      M i j = (intersMult (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 (B j).1).toNat := by
  classical
  haveI hWN : IsNoetherian (graphOver L s₀ s₁ gS P.Uo) := P.isNoetherian_W
  haveI hVN : IsNoetherian V.toScheme := isNoetherian_opens V
  obtain ⟨od⟩ := exists_openData P η hη hpc hbase
  have hY := stalk_ufd_V hV
  have hgen : ∀ b : PrimeDivisor V.toScheme,
      P.πW (genericPoint (graphOver L s₀ s₁ gS P.Uo)) ∉ closure {b.genericPoint} := by
    intro b; rw [od.πW_generic]; exact genericPoint_notMem_closure_primeDivisor b
  haveI hNV0 : Nonempty od.V0.toScheme := ⟨od.e.hom (w0pt P η)⟩
  haveI : TopologicalSpace.NoetherianSpace V.toScheme := inferInstance
  obtain ⟨F, hF⟩ := exists_finset_codimOne_notMem od.V0 (by
    obtain ⟨x⟩ := hNV0
    exact ⟨od.V0.ι x, x.2⟩)
  obtain ⟨u0, pu0, h0⟩ := exists_basePtWitness hdim hp hpc hbase hV hGcof hBsub P (hS := hS)
  refine ⟨fun i j => (intersMult (pencilZ L s₀ s₁ (P.par u0) gS).subschemeι (pu0 i).1 (B j).1).toNat,
    fun u pu hpu i j => ?_⟩
  obtain ⟨β, -, -, -, hrow⟩ := locH4_exists hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη od
    hY hgen F hF j (hS := hS)
  have h1 := hrow u pu hpu i
  have h2 := hrow u0 pu0 h0 i
  exact_mod_cast h2.symm.trans h1

include hS hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr in
theorem rel_Cl (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η) (M : Fin r → J → ℕ)
    (hM : ∀ (u : RatPt (P.j ≫ P1.toSpec P.k))
      (pu : Fin r → CodimOne (pencilMember L s₀ s₁ (P.par u) gS)),
      (∀ i, (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 = p i) → ∀ i j,
      M i j = (intersMult (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 (B j).1).toNat) :
    ∀ j, ∃ y : V.toScheme.picardGroup,
      picardToWeilDivisorClassGroup (graphOver L s₀ s₁ gS P.Uo) (pullbackPicardHom P.πW y) =
        ∑ i, (M i j : ℤ) • ptClass (η i) := by
  classical
  haveI : IsNoetherian S := KLOS.isNoetherian_of_isProjectiveHom hS.proj
  obtain ⟨bad, mrow, D⟩ := exists_locData hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη M hM
    (hS := hS)
  intro j
  exact PicAlg.rel_abs (picV_bijective hV) D j

include hS hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr in
theorem relComplete_Cl (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η) (M : Fin r → J → ℕ)
    (hM : ∀ (u : RatPt (P.j ≫ P1.toSpec P.k))
      (pu : Fin r → CodimOne (pencilMember L s₀ s₁ (P.par u) gS)),
      (∀ i, (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 = p i) → ∀ i j,
      M i j = (intersMult (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 (B j).1).toNat) :
    ∀ (y : V.toScheme.picardGroup) (c : Fin r → ℤ),
      picardToWeilDivisorClassGroup (graphOver L s₀ s₁ gS P.Uo) (pullbackPicardHom P.πW y) +
        ∑ i, c i • ptClass (η i) = 0 → ∃ n : J → ℚ, ∀ i, (c i : ℚ) = ∑ j, n j * (M i j : ℚ) := by
  classical
  haveI : IsNoetherian S := KLOS.isNoetherian_of_isProjectiveHom hS.proj
  obtain ⟨bad, mrow, D⟩ := exists_locData hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη M hM
    (hS := hS)
  intro y c h
  obtain ⟨n, hn⟩ := PicAlg.relComplete_abs (picV_bijective hV) D y c h
  exact ⟨n, fun i => by simpa using hn i⟩

end

end KLOS.Lsim

end
