module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.KModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.FibreModel

set_option maxSynthPendingDepth 3

/-!
# Leaf F: `kModel_graphModel` (fibres `C_u ≅ Γ_u`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  (hS : NPVar S K gS) [IsIntegral S] [IsLocallyNoetherian S]
  (hdim : topologicalKrullDim S = 2) (L : S.Modules)
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s₀ s₁ : Γ(L, ⊤))
  (r : ℕ) (p : Fin r → S) (hp : Function.Injective p) (hpc : ∀ i, IsClosed ({p i} : Set S))
  (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
  (V : S.Opens) (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)})
  (G : Set K) (hGcof : Gᶜ.Finite)
  (hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V)
  (J : Type) [Fintype J] (B : J → CodimOne S)
  (hBsub : ∀ j, ∃ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
      closure {(B j).1} ⊆ pencilFormZero L s₀ s₁ gS g)
  (hBcomp : ∀ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree → Irreducible g →
      ¬ IsIrreducible (pencilFormZero L s₀ s₁ gS g) →
      ∀ y : CodimOne S, IsMinPt (pencilFormZero L s₀ s₁ gS g) y.1 → ∃ j, B j = y)
  (hBirr : ∃ (j : J) (u : K), closure {(B j).1} = zeroSetOf L (pencilSec L s₀ s₁ u gS))

include hG in
/-- **Leaf F (fibres).**  For `u ∈ U(k)` the fibre `T_{u,K}` of `T_K = Γ|_{U₀}` over the `K`-point
`par u` is the member `C_{par u}` (`Γ_t = Z(s₀ + t s₁)`), compatibly with the projection to `V`
and the coordinate; `par` is injective (`Spec K ⟶ Spec k` is an epimorphism). -/
theorem kModel_graphModel (M : KModel L s₀ s₁ gS r p V G J B) :
    Nonempty (GraphModel L s₀ s₁ gS r p V G J B hG) := by
  classical
  letI := M.instField
  letI := M.instAlg
  haveI : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L := ‹_›
  choose par hpar using M.rat_mem
  have fib := fun u => exists_fibre_iso L s₀ s₁ M u (par u) (hpar u).1
  choose ε hε using fib
  have hq := fun u => ratPtK_eq_linePt L s₀ s₁ M u (par u) (hpar u).1
  refine ⟨{
      k := M.k
      instField := M.instField
      instAlg := M.instAlg
      instChar := M.instChar
      fg := M.fg
      U := M.U
      T := M.T
      j := M.j
      π := M.π
      setting := M.setting
      par := par
      par_injective := ?_
      par_mem := fun u => (hpar u).2
      π₁ := M.π₁
      ψ := fun u => (ε u).hom ≫ KLOS.Descent.fibreKι (M.j ≫ P1.toSpec M.k) M.π u.1 u.2 K
      ψ_fibre := fun u => ⟨ε u, rfl⟩
      ψ_π₁ := ?_
      Uo := M.Uo
      e := M.e
      π₁_e := M.π₁_e
      par_coord := ?_
      smooth_W := M.smooth_W
      avoid_B := M.avoid_B }⟩
  · intro u u' h
    have h1 : ratPtK (K := K) u = ratPtK u' := by
      have a := hq u
      have b := hq u'
      rw [h] at a
      have := a.trans b.symm
      rw [← Category.assoc, ← Category.assoc, cancel_mono, cancel_mono] at this
      exact this
    exact Subtype.ext (specExt_cancel (K := K) _ _
      (by rw [← ratPtK_fst_fm (K := K) u, ← ratPtK_fst_fm (K := K) u', h1]))
  · intro u
    have hr : memberToV L s₀ s₁ V (par u) (hG _ (hpar u).2).2.2.2 ≫ V.ι =
        (pencilZ L s₀ s₁ (par u) gS).subschemeι := IsOpenImmersion.lift_fac _ _ _
    rw [← cancel_mono V.ι, hr, Category.assoc, Category.assoc, M.π₁_e]
    have h2 := congrArg (· ≫ graphToS L s₀ s₁) (hε u)
    simp only [Category.assoc] at h2
    simp only [graphOverToS, Category.assoc, h2]
    rw [graphToS, ← Category.assoc, pencilToGraph_ι, Category.assoc, lineSec_base,
      Category.comp_id]
  · intro u
    have h2 := congrArg (· ≫ graphToLine L s₀ s₁ gS) (hε u)
    simp only [Category.assoc] at h2
    have h3 : (ε u).hom ≫ KLOS.Descent.fibreKι (M.j ≫ P1.toSpec M.k) M.π u.1 u.2 K ≫ M.e.hom ≫
        graphOverToLine L s₀ s₁ gS M.Uo =
        ((pencilZ L s₀ s₁ (par u) gS).subschemeι ≫ gS) ≫ linePt (par u) :=
      h2.trans (isPullback_pencil_line gS (par u) L s₀ s₁).w
    simp only [Category.assoc]
    rw [h3]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, linePt_coord]
    exact (algebraMapΓ_comp _ _ _).symm

end

end KLOS.Lsim

end
