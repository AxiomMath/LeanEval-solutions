module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicLoc

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The kernel of `π₁^* : Pic V → Pic T_K`  (book 8.4.7 (c)–(d), 8.5.12 last paragraph)

`Pic(T_U) = Cl(T)/⟨B_j^T⟩`: a class `y ∈ Pic V` with `π₁^* y = 0` is a combination `Σ m_j [B_j]` of
the classes of the removed vertical components, and the exceptional coefficients cancel
(`Σ_j m_j M_ij = 0`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.SheafOfModules KLOS.Neron

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup GraphModel.instField GraphModel.instAlg

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}

section

variable [IsIntegral S] [IsLocallyNoetherian S] [IsNoetherian S]
  (hS : NPVar S K gS) (hdim : topologicalKrullDim S = 2) (L : S.Modules)
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s₀ s₁ : Γ(L, ⊤))
  (r : ℕ) (p : Fin r → S) (hp : Function.Injective p) (hpc : ∀ i, IsClosed ({p i} : Set S))
  (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
  (V : S.Opens) [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme] (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)})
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

include hS hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr in
/-- **Kernel of `πW^*` in `Cl(W)`** (leaf of `ker_pull`, same localisation argument as
`relComplete_Cl`).  If `π₁^* y = 0` in `Pic T_K = Pic W`, then `D_y ~ Σ m_j B_j` on `V` (principal
divisor of `f ∈ K(S)^×` on `W` has the shape described in `relComplete_Cl`), and the coefficients of
the `η_i` in `div_W f` vanish, i.e. `Σ_j m_j i_{p_i}(B_j, C_u) = 0`. -/
theorem kerCl (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    (y : V.toScheme.picardGroup) (hy : pullbackPicardHom P.π₁ y = 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ m : J → ℤ, (∀ (u : RatPt (P.j ≫ P1.toSpec P.k))
      (pu : Fin r → CodimOne (pencilMember L s₀ s₁ (P.par u) gS)),
      (∀ i, (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 = p i) → ∀ i,
      ∑ j, m j * ((intersMult (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 (B j).1).toNat : ℤ) = 0) ∧
      picardToWeilDivisorClassGroup V.toScheme (N • y) = ∑ j, m j • divClassV V (B j) :=
  by
  classical
  haveI := P.isIntegral_W
  haveI := P.isLocallyNoetherian_W
  obtain ⟨η, hη⟩ := exists_eta hdim hp hpc hbase hV hGcof P (hS := hS)
  obtain ⟨M, hM⟩ := exists_M hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη (hS := hS)
  obtain ⟨bad, mrow, D⟩ := exists_locData hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη M hM
    (hS := hS)
  have hinj : Function.Injective (pullbackPicardHom P.e.hom) := by
    intro a b hab
    have := congrArg (pullbackPicardHom P.e.inv) hab
    rwa [← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply, Iso.inv_hom_id,
      pullbackPicardHom_id] at this
  have hy' : pullbackPicardHom P.πW y = 0 := by
    apply hinj
    rw [map_zero, ← pullbackPicardHom_comp_apply, ← P.π₁_eq]
    exact hy
  obtain ⟨N, hN, m, hm, hc⟩ := PicAlg.ker_abs (picV_bijective hV) D y
    (by show picardToWeilDivisorClassGroup (graphOver L s₀ s₁ gS P.Uo) (pullbackPicardHom P.πW y) = 0
        rw [hy']
        exact (picardToWeilDivisorClassGroup (graphOver L s₀ s₁ gS P.Uo)).map_zero)
  refine ⟨N, hN, m, fun u pu hpu i => ?_, (map_nsmul (picardToWeilDivisorClassGroup V.toScheme) N y).trans hc⟩
  rw [← hm i]
  exact Finset.sum_congr rfl fun j _ => by rw [hM u pu hpu i j]

include hS hdim hp hpc hbase hV hGcof hG hBsub hBcomp hBirr in
/-- **Kernel of `π₁^*`.**  For a `PencilModel` `Q` (exists by `exists_pencilModel`): if
`y ∈ Pic V` pulls back to `0` on `T_K`, then `[y] = Σ_j m_j [B_j]` in `Cl(V)` for some integers with
(after multiplying `y` by some `N > 0`: the non-reduced irreducible members not in `J` have rational, not integral, rows) `Σ_j m_j M_ij = 0` for all `i` (the exceptional coefficients cancel).  Proof: `Pic T_K = Cl(T_K)` and
the localisation sequence for `W ∖ ∪E_i = V ∖ (base ∪ F)`: `π₁^* y = 0` gives `y ≡ Σ m_j B_j` (+ rows
of irreducible members, which are multiples of the row of the member of `hBirr` and of its class),
and the `E`-coefficients `Σ m_j row_j` must lie in the kernel of `⊕ ℤ E_i → Cl(W)`, which is the span
of the rows of the principal divisors `Σ n_j B_j ~ 0`; subtract those. -/
theorem PencilModel.ker_pull (Q : PencilModel L s₀ s₁ gS r p V G J B hG)
    (y : V.toScheme.picardGroup) (hy : pullbackPicardHom Q.π₁ y = 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ m : J → ℤ, (∀ i, ∑ j, m j * (Q.M i j : ℤ) = 0) ∧
      picardToWeilDivisorClassGroup V.toScheme (N • y) = ∑ j, m j • divClassV V (B j) := by
  obtain ⟨N, hN, m, hm, hc⟩ := kerCl hS hdim L s₀ s₁ r p hp hpc hbase V hV G hGcof hG J B hBsub hBcomp hBirr
    Q.toGraphModel y hy
  refine ⟨N, hN, m, fun i => ?_, hc⟩
  haveI := Q.toGraphModel.isIntegral_W
  obtain ⟨u, pu, h0⟩ := exists_basePtWitness hdim hp hpc hbase hV hGcof hBsub Q.toGraphModel (hS := hS)
  rw [← hm u pu h0 i]
  exact Finset.sum_congr rfl fun j _ => by rw [Q.M_eq u pu h0 i j]

end

end KLOS.Lsim

end
