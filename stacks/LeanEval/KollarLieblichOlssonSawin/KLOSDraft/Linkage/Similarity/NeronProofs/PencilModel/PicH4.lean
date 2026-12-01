module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicHBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH4Row
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH4Int
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH4Beta

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false



/-!
# `PicH4`: leaf `H4`: the multiplicity rows of the `B_j`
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
/-- **(H4, leaf)** each `B_j` is bad, and its multiplicity row is `M_{·j}`: `π_W^* B_j` is supported
on the `η_i` (`avoid_B`), and restricting to a fibre `C_u ≅ W_u` (`core_pullback`, `EtaSpec.fibre`)
identifies the coefficient of `η_i` with `i_{p_i(u)}(B_j, C_u)`. -/
theorem locH4_exists [IsNoetherian S] (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme] [IsNoetherian V.toScheme]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η) (od : OpenData P η)
    (hY : ∀ y : V.toScheme, UniqueFactorizationMonoid (V.toScheme.presheaf.stalk y))
    (hgen : ∀ b : PrimeDivisor V.toScheme,
      P.πW (genericPoint (graphOver L s₀ s₁ gS P.Uo)) ∉ closure {b.genericPoint})
    (F : Finset (CodimOne V.toScheme)) (hF : ∀ b : CodimOne V.toScheme, b ∈ F ↔ b.1 ∉ od.V0) :
    ∀ j, ∃ β ∈ F, V.ι β.1 = (B j).1 ∧ divClassV V (B j) = ptClass β ∧
      ∀ (u : RatPt (P.j ≫ P1.toSpec P.k))
        (pu : Fin r → CodimOne (pencilMember L s₀ s₁ (P.par u) gS)),
        (∀ i, (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 = p i) → ∀ i,
        mrowOf hY P.πW hgen η β i =
          ((intersMult (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 (B j).1).toNat : ℤ) := by
  classical
  intro j
  obtain ⟨β, hβι, hβcls⟩ := exists_beta hS.normal V hV (B j)
  have hβF : β ∈ F := by
    rw [hF]
    intro hmem
    obtain ⟨w', hw'⟩ : ∃ w' : (P.W0 η).toScheme, od.V0.ι (od.e.hom w') = β.1 :=
      ⟨od.e.inv ⟨β.1, hmem⟩, by
        have h : od.e.hom (od.e.inv (⟨β.1, hmem⟩ : od.V0.toScheme)) = ⟨β.1, hmem⟩ :=
          congrArg (fun φ => φ (⟨β.1, hmem⟩ : od.V0.toScheme)) od.e.inv_hom_id
        rw [h]; rfl⟩
    apply P.avoid_B j ((P.W0 η).ι w')
    rw [← P.πW_ι]
    have := congrArg (fun φ => φ w') od.he
    change P.πW ((P.W0 η).ι w') = od.V0.ι (od.e.hom w') at this
    show V.ι (P.πW ((P.W0 η).ι w')) = _
    rw [this, hw', hβι]
  refine ⟨β, hβF, hβι, hβcls, fun u pu hpu i => ?_⟩
  haveI hCint := (hG _ (P.par_mem u)).1
  haveI hCnoeth := (hG _ (P.par_mem u)).2.1
  haveI : IsClosedImmersion (P.ψW u ≫ P.πW) := by rw [P.ψW_πW]; infer_instance
  have hfib := hη.fibre_ideal u pu hpu i
  have hsingle : ∀ Z : PrimeDivisor (graphOver L s₀ s₁ gS P.Uo),
      Z.genericPoint ⤳ P.ψW u (codimOneEquivPrimeDivisor (pencilMember L s₀ s₁ (P.par u) gS) (pu i)).genericPoint →
      (codimOneEquivPrimeDivisor V.toScheme β).genericPoint ⤳ P.πW Z.genericPoint →
      Z = codimOneEquivPrimeDivisor (graphOver L s₀ s₁ gS P.Uo) (η i) := by
    intro Z hZ hβZ
    obtain ⟨k, hk⟩ := od.eq_eta_of_bad β ((hF β).1 hβF)
      ((codimOneEquivPrimeDivisor (graphOver L s₀ s₁ gS P.Uo)).symm Z)
      (by simpa [codimOneEquivPrimeDivisor_symm_apply, genericPoint_codimOneEquivPrimeDivisor] using hβZ)
    have hZk : Z = codimOneEquivPrimeDivisor (graphOver L s₀ s₁ gS P.Uo) (η k) := by
      rw [← hk]; exact ((codimOneEquivPrimeDivisor _).apply_symm_apply Z).symm
    have hki : k = i := by
      have h1 : (η k).1 ⤳ P.ψW u (pu i).1 := by
        subst hZk
        rwa [genericPoint_codimOneEquivPrimeDivisor, genericPoint_codimOneEquivPrimeDivisor] at hZ
      have h2 := (graphOverToS L s₀ s₁ gS P.Uo).base.hom.map_specializes h1
      have h3 : graphOverToS L s₀ s₁ gS P.Uo (P.ψW u (pu i).1) = p i := by
        rw [← hpu i, ← P.ψW_graphOverToS u]; rfl
      rw [hη.over_p k, h3] at h2
      have h4 : p i ∈ closure ({p k} : Set S) := specializes_iff_mem_closure.1 h2
      rw [(hpc k).closure_eq, Set.mem_singleton_iff] at h4
      exact (hp h4).symm
    rw [hZk, hki]
  have hrow := pullDiv_apply_eq_intersMult hY P.ufd_W P.πW hgen (P.ψW u)
    (codimOneEquivPrimeDivisor V.toScheme β) (codimOneEquivPrimeDivisor (graphOver L s₀ s₁ gS P.Uo) (η i))
    (codimOneEquivPrimeDivisor (pencilMember L s₀ s₁ (P.par u) gS) (pu i)) hfib hsingle
  have hmv : P.ψW u ≫ P.πW ≫ V.ι = (pencilZ L s₀ s₁ (P.par u) gS).subschemeι := by
    rw [P.πW_ι, P.ψW_graphOverToS]
  have hcomp := intersMult_comp_opens_ι V (P.ψW u ≫ P.πW) (pu i).1 β.1
  rw [Category.assoc, hmv, hβι] at hcomp
  show (pullDiv hY P.πW hgen (codimOneEquivPrimeDivisor V.toScheme β)).1
      (codimOneEquivPrimeDivisor (graphOver L s₀ s₁ gS P.Uo) (η i)) = _
  rw [hrow, genericPoint_codimOneEquivPrimeDivisor, genericPoint_codimOneEquivPrimeDivisor, hcomp]


open Classical in
include hS hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr in
theorem locH4 [IsNoetherian S] (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme] [IsNoetherian V.toScheme]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η) (od : OpenData P η)
    (hY : ∀ y : V.toScheme, UniqueFactorizationMonoid (V.toScheme.presheaf.stalk y))
    (hgen : ∀ b : PrimeDivisor V.toScheme,
      P.πW (genericPoint (graphOver L s₀ s₁ gS P.Uo)) ∉ closure {b.genericPoint})
    (F : Finset (CodimOne V.toScheme)) (hF : ∀ b : CodimOne V.toScheme, b ∈ F ↔ b.1 ∉ od.V0)
    (M : Fin r → J → ℕ)
    (hM : ∀ (u : RatPt (P.j ≫ P1.toSpec P.k))
      (pu : Fin r → CodimOne (pencilMember L s₀ s₁ (P.par u) gS)),
      (∀ i, (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 = p i) → ∀ i j,
      M i j = (intersMult (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 (B j).1).toNat) :
    ∀ j, ∃ β ∈ F, V.ι β.1 = (B j).1 ∧ divClassV V (B j) = ptClass β ∧
      mrowOf hY P.πW hgen η β = fun i => (M i j : ℤ) := by
  intro j
  obtain ⟨β, hβF, hβι, hβcls, hrow⟩ := locH4_exists hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη od
    hY hgen F hF j (hS := hS)
  refine ⟨β, hβF, hβι, hβcls, funext fun i => ?_⟩
  obtain ⟨u, pu, hpu⟩ := exists_basePtWitness hdim hp hpc hbase hV hGcof hBsub P (hS := hS)
  rw [hrow u pu hpu i, hM u pu hpu i j]

end

end KLOS.Lsim

end
