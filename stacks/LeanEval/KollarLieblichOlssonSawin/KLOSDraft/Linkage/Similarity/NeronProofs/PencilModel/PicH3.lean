module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicHBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH3Push
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH3Glue

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false



/-!
# `PicH3`: leaf `H3`: the relations among the exceptional divisors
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
/-- **(H3, leaf)** the relations among the `η_i` in `Cl(W)`: a relation `Σ e_i η_i = div_W f`
has `div_V f = Σ n_β β` supported on `bad` (as `W₀ ≅ V₀`) and `e = Σ n_β mrow β` (local
factoriality at `p_i`: `f = u ∏ π_β^{n_β}` with `u` a unit, so `ord_{η_i}(f) = Σ n_β ord_{η_i}(π_β)`). -/
theorem locH3 [IsNoetherian S] (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme] [IsNoetherian V.toScheme]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η) (od : OpenData P η)
    (hY : ∀ y : V.toScheme, UniqueFactorizationMonoid (V.toScheme.presheaf.stalk y))
    (hgen : ∀ b : PrimeDivisor V.toScheme,
      P.πW (genericPoint (graphOver L s₀ s₁ gS P.Uo)) ∉ closure {b.genericPoint})
    (F : Finset (CodimOne V.toScheme)) (hF : ∀ b : CodimOne V.toScheme, b ∈ F ↔ b.1 ∉ od.V0) :
    ∀ e : Fin r → ℤ, ∑ i, e i • ptClass (η i) = 0 →
      ∃ n : CodimOne V.toScheme → ℤ, ∑ β ∈ F, n β • ptClass β = 0 ∧
        ∀ i, e i = ∑ β ∈ F, n β * mrowOf hY P.πW hgen η β i := by
  intro e he
  haveI hdom : IsDominant P.πW :=
    ((tfae_isDominant_of_isIntegral P.πW).out 1 2).mpr (od.πW_generic)
  haveI hNW0 : Nonempty (P.W0 η).toScheme := ⟨w0pt P η⟩
  haveI hNV0 : Nonempty od.V0.toScheme := ⟨od.e.hom (w0pt P η)⟩
  haveI : IsDominant (P.W0 η).ι := isDominant_opensι (U := P.W0 η)
  haveI : IsDominant od.V0.ι := isDominant_opensι (U := od.V0)
  haveI : IsNoetherian (P.W0 η).toScheme := isNoetherian_opens _
  haveI : IsNoetherian od.V0.toScheme := isNoetherian_opens _
  have hηinj : Function.Injective η := by
    intro i i' h
    apply hp
    rw [← hη.over_p i, ← hη.over_p i', h]
  -- the relation as a principal divisor
  have hD : ((∑ i, e i • (codimOneEquivPrimeDivisor _ (η i)).toWeilDivisor :
      WeilDivisor (graphOver L s₀ s₁ gS P.Uo)) :
        weilDivisorClassGroup (graphOver L s₀ s₁ gS P.Uo)) = 0 := by
    rw [← he, QuotientAddGroup.mk_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QuotientAddGroup.mk_zsmul]
    rfl
  obtain ⟨f, hf⟩ := (AlgebraicGeometry.mk_eq_zero_iff _ _).1 hD
  have hcoef : ∀ i, (principalDivisor (graphOver L s₀ s₁ gS P.Uo) f).1
      (codimOneEquivPrimeDivisor _ (η i)) = e i := by
    intro i
    rw [hf, AddSubgroup.val_finset_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp only [AddSubgroup.coe_zsmul, Pi.smul_apply, smul_eq_mul]
      rw [PrimeDivisor.toWeilDivisor_val_of_ne, mul_zero]
      exact fun h => hj (hηinj ((codimOneEquivPrimeDivisor _).injective h)).symm
    · simp
  have hf0 : ∀ Z : PrimeDivisor (graphOver L s₀ s₁ gS P.Uo),
      Z.genericPoint ∈ Set.range (P.W0 η).ι →
      (principalDivisor (graphOver L s₀ s₁ gS P.Uo) f).1 Z = 0 := by
    intro Z hZ
    obtain ⟨w, hw⟩ := hZ
    rw [hf, AddSubgroup.val_finset_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [AddSubgroup.coe_zsmul, Pi.smul_apply, smul_eq_mul]
    rw [PrimeDivisor.toWeilDivisor_val_of_ne, mul_zero]
    intro hZi
    have hmem := (P.mem_W0_iff η Z.genericPoint).1 (by rw [← hw]; exact w.2) i
    apply hmem
    rw [hZi, genericPoint_codimOneEquivPrimeDivisor]
  obtain ⟨f1, hf1, hf1v⟩ := exists_pullback_function P.πW (P.W0 η).ι od.V0.ι od.e od.he f hf0
  set F1 := (Stacks.Chow.rationalFunctionsEquivFunctionField V.toScheme).val f1 with hF1
  have hF10 : F1 ≠ 0 :=
    (f1.isUnit.map (Stacks.Chow.rationalFunctionsEquivFunctionField V.toScheme).val.toRingHom).ne_zero
  -- vanishing outside `F`
  have hout : ∀ b : PrimeDivisor V.toScheme, b ∉ F.image (codimOneEquivPrimeDivisor _) →
      V.toScheme.ord F1 b.genericPoint = 0 := by
    intro b hb
    have hbF : b.genericPoint ∈ od.V0 := by
      by_contra hnot
      apply hb
      refine Finset.mem_image.2 ⟨(codimOneEquivPrimeDivisor _).symm b,
        (hF _).2 (by simpa using hnot), by simp⟩
    have := hf1v b (by simpa using hbF)
    simpa using this
  refine ⟨fun β => (principalDivisor V.toScheme f1).1 (codimOneEquivPrimeDivisor _ β), ?_, ?_⟩
  · -- the class relation
    have hs := weilDivisor_eq_sum (principalDivisor V.toScheme f1)
      (ι := F) (fun β => codimOneEquivPrimeDivisor _ β.1)
      (fun a b hab => Subtype.ext ((codimOneEquivPrimeDivisor _).injective hab)) (by
        intro Z' hZ'
        by_contra hnot
        apply hZ'
        have := hout Z' (by
          intro hmem
          obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hmem
          exact hnot ⟨⟨β, hβ⟩, rfl⟩)
        simpa using this)
    have h0 : ((principalDivisor V.toScheme f1 : WeilDivisor V.toScheme) :
        weilDivisorClassGroup V.toScheme) = 0 :=
      (AlgebraicGeometry.mk_eq_zero_iff _ _).2 ⟨f1, rfl⟩
    rw [hs, QuotientAddGroup.mk_sum] at h0
    rw [← Finset.sum_coe_sort F]
    rw [← h0]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [QuotientAddGroup.mk_zsmul]
    rfl
  · intro i
    have h1 := hcoef i
    rw [principalDivisor_apply, ← hf1] at h1
    have h2 := ord_dominantFunctionFieldMap_eq_sum_pullDiv hY P.πW hgen
      (codimOneEquivPrimeDivisor _ (η i)) F1 hF10 (F.image (codimOneEquivPrimeDivisor _))
      (fun b _ hb => hout b hb)
    rw [genericPoint_codimOneEquivPrimeDivisor] at h1 h2
    rw [← h1, h2, Finset.sum_image (fun a _ b _ h => (codimOneEquivPrimeDivisor _).injective h)]
    rfl

end

end KLOS.Lsim

end
