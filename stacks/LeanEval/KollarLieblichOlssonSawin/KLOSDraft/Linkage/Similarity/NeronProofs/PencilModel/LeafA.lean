module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.KModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadMain

set_option maxSynthPendingDepth 3

/-!
# Leaf A: `exists_kModel` (spreading out, `Setting`)  — see `Leaves.lean` history / `blueprint/B-descent.md` §1.2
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

include hS hdim hp hpc hbase hV hGcof hG hBsub hBcomp hBirr in
/-- **Leaf A (spreading out, `Setting`).**  Spread `(S, L, s₀, s₁)` out to a field `k ⊆ K` finitely
generated over `ℚ` (S is projective, so a model of finite presentation exists), form the graph
closure `Γ ⊂ 𝔸¹_{S₀}` over `k`, let `U ⊂ 𝔸¹_k` be the complement of: `∞`, the image of the
non-smooth locus of `Γ → 𝔸¹_k` (proper map, so closed), the `k`-points of `Gᶜ`, and the `k`-points
closed points `x_j` of `𝔸¹_k` with `B_j ⊆ M_{g_j}` (`hBsub`: `g_j` an irreducible binary form; take `k` containing the coefficients of `g_j`).  Then `T = Γ|_U → U` is smooth (the members
over `u ∈ G` are smooth, `S` is regular along them, so `Γ → 𝔸¹` is flat with smooth fibres),
projective (closed in `S₀ × U`), with geometrically connected fibres: the generic geometric fibre is
connected by Stein factorisation/Hodge index using a base point (`r ≥ 1`; for `r = 0` use
`U = ∅`-free trivial case or a separate argument), and then all fibres by Zariski's main theorem
(`π_* O_T = O_U` for proper flat `π` with geometrically reduced fibres).  Everything is compatible
with base change to `K`. -/
theorem exists_kModel : Nonempty (KModel L s₀ s₁ gS r p V G J B) := by
  have H : PencilHyp gS L s₀ s₁ r p V G J B :=
    ⟨hS, inferInstance, inferInstance, hdim, hp, hpc, hbase, hV, hGcof, hG, hBsub, hBcomp, hBirr⟩
  haveI : CharZero K := hS.charZero
  have hproj : IsProjectiveMorphism (graphToLine L s₀ s₁ gS) :=
    isProjectiveMorphism_graphToLine (isProjectiveMorphism_of_isProjectiveHom hS.proj) L s₀ s₁
  choose Pj hPj0 hPj using fun jj => exists_poly_of_B H jj
  obtain ⟨sp⟩ := exists_spread (graphToLine L s₀ s₁ gS) hproj
    (Gᶜ ∪ ⋃ j, ((Pj j).coeffs : Set K))
    (hGcof.union (Set.finite_iUnion fun j => (Pj j).coeffs.finite_toSet))
  letI := sp.instField
  letI := sp.instAlg
  haveI := sp.instChar
  refine kModel_core H Pj hPj0 hPj sp.fg (fun c hc => sp.subset (Or.inl hc)) (fun j n => ?_)
    sp.f₀ sp.proj sp.Ψ sp.Ψ_snd
  by_cases h : (Pj j).coeff n = 0
  · exact ⟨0, by rw [h, map_zero]⟩
  · exact sp.subset (Or.inr (Set.mem_iUnion.2 ⟨j, Finset.mem_coe.2
      (Polynomial.coeff_mem_coeffs h)⟩))

end

end KLOS.Lsim

end
