module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicWitness
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaFibreHt
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaIdeal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaClass
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaLine

set_option maxSynthPendingDepth 3

/-!
# `PicClass`: the divisor classes `[η_i]` and the relations in `Cl(W)`  (book 8.4.7 step (d))

Leaves of `graphModel_pencilModel` stated in `Cl(W)` (`c₁ = picardToWeilDivisorClassGroup`):
* `EtaSpec`/`exists_eta`: the generic points `η_i` of the prime divisors `{p_i} × U₀ ⊂ W`, the only
  codimension-one points of `W` over the `p_i`; `[η_i]|_{C_u} = [p_i(u)]`;
* `rel_Cl`, `relComplete_Cl`: `π₁^* B_j = Σ M_ij η_i` and the completeness of these relations.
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

/-- Properties of the generic points `η_i` of the divisors `{p_i} × U₀ ⊂ W`. -/
structure EtaSpec (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) : Prop where
  over_p : ∀ i, graphOverToS L s₀ s₁ gS P.Uo (η i).1 = p i
  /-- the `η_i` are the only codimension-one points of `W` lying over the `p_i`. -/
  only_p : ∀ w : CodimOne (graphOver L s₀ s₁ gS P.Uo),
    graphOverToS L s₀ s₁ gS P.Uo w.1 ∈ Set.range p → ∃ i, w = η i
  /-- `E_i → 𝔸¹_K` is dominant: `η_i` maps to the generic point of the parameter line. -/
  line_generic : ∀ i, graphOverToLine L s₀ s₁ gS P.Uo (η i).1 =
    genericPoint 𝔸(PUnit.{u+1}; Spec (.of K))
  /-- `[η_i]|_{C_u} = [p_i(u)]`: any class `y ∈ Pic W` with `c₁ y = [η_i]` restricts to the point
  class (`{p_i} × U₀ → U₀` is finite étale, as `κ(p_i)/K` is separable). -/
  fibre : ∀ (u : RatPt (P.j ≫ P1.toSpec P.k))
    (pu : Fin r → CodimOne (pencilMember L s₀ s₁ (P.par u) gS)),
    (∀ i, (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 = p i) → ∀ i y,
    picardToWeilDivisorClassGroup (graphOver L s₀ s₁ gS P.Uo) y = ptClass (η i) →
    haveI := (hG _ (P.par_mem u)).1
    haveI := (hG _ (P.par_mem u)).2.1
    picardToWeilDivisorClassGroup (pencilMember L s₀ s₁ (P.par u) gS)
      (pullbackPicardHom (P.ψW u) y) = ptClass (pu i)
  /-- the exceptional divisor `E_i = closure {η_i}` meets the fibre `W_u ≅ C_u` transversally in the
  point `p_i(u)`: the inverse image of its ideal sheaf under `ψW u : C_u ⟶ W` is the ideal sheaf of the
  (reduced) point `pu i` (`E_i ≅ Spec κ(p_i) × U₀` is finite étale over `U₀`, `κ(p_i)/K` separable). -/
  fibre_ideal : ∀ (u : RatPt (P.j ≫ P1.toSpec P.k))
    (pu : Fin r → CodimOne (pencilMember L s₀ s₁ (P.par u) gS)),
    (∀ i, (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 = p i) → ∀ i,
    haveI := (hG _ (P.par_mem u)).1
    haveI := (hG _ (P.par_mem u)).2.1
    (codimOneEquivPrimeDivisor (graphOver L s₀ s₁ gS P.Uo) (η i)).idealSheaf.comap (P.ψW u) =
      (codimOneEquivPrimeDivisor (pencilMember L s₀ s₁ (P.par u) gS) (pu i)).idealSheaf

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

include hS hdim hp hpc hbase hV hGcof in
/-- The generic points `η_i` of `{p_i} × U₀` exist: `W ⊂ 𝔸¹_S` is the zero scheme of `s₀ + t s₁`,
so over a base point `p_i` (closed in `S`, `κ(p_i)/K` finite separable) the fibre of `W ⟶ S` is
`Spec κ(p_i) × U₀`, irreducible of codimension one in the regular `W`; away from the base points
`W ⟶ S` is a monomorphism (`t = -s₀/s₁`). -/
theorem exists_eta (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)] :
    ∃ η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo), EtaSpec P η := by
  classical
  have hfib : ∀ i, ∃ η : CodimOne (graphOver L s₀ s₁ gS P.Uo), closure {η.1} = P.fibreSet i := by
    intro i
    have hirr := P.isIrreducible_fibreSet i hbase
    have hcl := P.isClosed_fibreSet i (hpc i)
    refine ⟨⟨hirr.genericPoint, ?_⟩, ?_⟩
    · refine P.coheight_generic_fibreSet i hbase _ ?_
      rw [(hirr.isGenericPoint_genericPoint_closure).def, hcl.closure_eq]
    · rw [(hirr.isGenericPoint_genericPoint_closure).def, hcl.closure_eq]
  choose η hη using hfib
  have hmem : ∀ i, (η i).1 ∈ P.fibreSet i := fun i => hη i ▸ subset_closure rfl
  have hover : ∀ i, graphOverToS L s₀ s₁ gS P.Uo (η i).1 = p i := fun i => hmem i
  refine ⟨η, ⟨hover, ?_, fun i => P.line_eq_genericPoint i hbase _ (hη i), ?_, ?_⟩⟩
  · intro w ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hw : w.1 ∈ closure {(η i).1} := by
      rw [hη i]; exact hi.symm
    by_contra hne
    have hspec : (η i).1 ⤳ w.1 := specializes_iff_mem_closure.2 hw
    have hlt : w.1 < (η i).1 :=
      lt_of_le_not_ge (Scheme.le_iff_specializes.2 hspec) (fun h => hne (Subtype.ext
        ((Scheme.le_iff_specializes.1 h).antisymm hspec).eq))
    have := Order.coheight_strictAnti hlt (by rw [(η i).2]; exact ENat.one_lt_top)
    rw [w.2, (η i).2] at this
    exact absurd this (by norm_num)
  · intro u pu hpu i y hy
    haveI := (hG _ (P.par_mem u)).1
    haveI := (hG _ (P.par_mem u)).2.1
    haveI : IsNormal (pencilMember L s₀ s₁ (P.par u) gS) :=
      by
        haveI := (hG _ (P.par_mem u)).2.2.1
        exact isNormal_of_smooth_field ((pencilZ L s₀ s₁ (P.par u) gS).subschemeι ≫ gS)
          (SmoothOfRelativeDimension.smooth 1 _)
    exact picard_pullback_eq_ptClass P.ufd_W (P.ψW u) (η i) (pu i)
      (P.idealSheaf_comap_ψW i hbase (η i) (hη i) u (pu i) (hpu i)) y hy
  · intro u pu hpu i
    exact P.idealSheaf_comap_ψW i hbase (η i) (hη i) u (pu i) (hpu i)

include hS hdim hp hpc hbase hV hGcof hBsub hG in
/-- A witness for the `M_eq` condition: some `u ∈ U(k)` and points `pu_i` of `C_{par u}` over `p_i`
(the base points lie on every member, and `C_u → S` is a closed immersion). -/
theorem exists_basePtWitness (P : GraphModel L s₀ s₁ gS r p V G J B hG) :
    ∃ (u : RatPt (P.j ≫ P1.toSpec P.k))
      (pu : Fin r → CodimOne (pencilMember L s₀ s₁ (P.par u) gS)),
      ∀ i, (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 = p i := by
  obtain ⟨u⟩ := ratPt_nonempty P
  have hmem : ∀ i, ∃ q : pencilMember L s₀ s₁ (P.par u) gS,
      (pencilZ L s₀ s₁ (P.par u) gS).subschemeι q = p i := by
    intro i
    have hi : p i ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := hbase ▸ ⟨i, rfl⟩
    have := mem_zeroSetOf_pencilSec_of_base (gS := gS) hi.1 hi.2 (P.par u)
    rw [← range_pencilZ] at this
    exact this
  choose q hq using hmem
  exact ⟨u, fun i => ⟨q i, coheight_basePt hdim hpc _ (hG _ (P.par_mem u)) (q i) i (hq i)⟩, hq⟩

end

end KLOS.Lsim

end
