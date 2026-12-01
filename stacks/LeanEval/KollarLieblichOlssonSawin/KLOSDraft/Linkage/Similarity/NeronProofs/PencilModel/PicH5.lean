module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicHBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH4
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH5Rel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH3Push

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false



/-!
# `PicH5`: leaf `H5`: every bad prime divisor is a combination of the `B_j`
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
/-- **(leaf)** every bad prime divisor `β` is a generic point of a component of a member `M_g` of
the pencil for an irreducible binary form `g` (a closed point of `𝔸¹_K` outside `U₀`, or `∞` for
`g = Y`): this is the explicit description `V₀ = {s₁ ≠ 0, -s₀/s₁ ∈ U₀}` of the open part.
(The field `OpenData.bad_form`.) -/
theorem locBadForm [IsNoetherian S] (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme] [IsNoetherian V.toScheme]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η) (od : OpenData P η)
    (F : Finset (CodimOne V.toScheme)) (hF : ∀ b : CodimOne V.toScheme, b ∈ F ↔ b.1 ∉ od.V0) :
    ∀ β ∈ F, ∃ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
      IsMinPt (pencilFormZero L s₀ s₁ gS g) (V.ι β.1) :=
  fun β hβ => od.bad_form β ((hF β).1 hβ)

open Classical in
include hS hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr in
/-- **(leaf)** an irreducible member `M_g` has a single bad component `β`, with `e·[β] = d·e₀·[B_{j₀}]`
in `Cl(V)` (the rational function `g(s₀,-s₁)/s_{u₀}^d`, `hBirr`) and proportional `E`-rows
(`ord_{η_i}` of both is `d·ord_{η_i}(s₁)` since `s₀ = -t s₁` on `Γ`). -/
theorem irrMemberRelation [IsNoetherian S] (P : GraphModel L s₀ s₁ gS r p V G J B hG)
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
      M i j = (intersMult (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 (B j).1).toNat)
    (β : CodimOne V.toScheme) (hβ : β ∈ F) (g : MvPolynomial (Fin 2) K)
    (hg : g.IsHomogeneous g.totalDegree) (hgi : Irreducible g)
    (hirr : IsIrreducible (pencilFormZero L s₀ s₁ gS g))
    (hmin : IsMinPt (pencilFormZero L s₀ s₁ gS g) (V.ι β.1)) :
    ∃ N : ℕ, 0 < N ∧ ∃ mm : J → ℤ,
      N • ptClass β = ∑ j, mm j • divClassV V (B j) ∧
      ∀ i, (N : ℤ) * mrowOf hY P.πW hgen η β i = ∑ j, mm j * (M i j : ℤ) := by
  classical
  haveI hdom : IsDominant P.πW :=
    ((tfae_isDominant_of_isIntegral P.πW).out 1 2).mpr (od.πW_generic)
  obtain ⟨f, hf0, e, n, j₀, he, hord, hηord⟩ := pencilRatio_exists hdim hp hpc hbase hV hGcof hBsub
    hBcomp hBirr P η hη od β g hg hgi hirr hmin (hS := hS)
  obtain ⟨β₀, hβ₀F, hβ₀ι, hβ₀cls, hβ₀row⟩ :=
    locH4 hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη od hY hgen F hF M hM (hS := hS) j₀
  have hord' : ∀ c : CodimOne V.toScheme, V.toScheme.ord f c.1 =
      (if c = β then (e : ℤ) else 0) - (if c = β₀ then (n : ℤ) else 0) := by
    intro c
    rw [hord c]
    have : (V.ι c.1 = (B j₀).1) ↔ c = β₀ := by
      rw [← hβ₀ι]
      exact ⟨fun h => Subtype.ext (V.ι.isOpenEmbedding.injective h), fun h => by rw [h]⟩
    simp only [this]
  refine ⟨e, he, Pi.single j₀ (n : ℤ), ?_, fun i => ?_⟩
  · -- class relation from the principal divisor of `f`
    let φ := Stacks.Chow.rationalFunctionsEquivFunctionField V.toScheme
    let f' : (Stacks.Chow.rationalFunctions V.toScheme)ˣ :=
      Units.map φ.1.symm.toMonoidHom (Units.mk0 f hf0)
    have hf' : φ.1 f'.val = f := by simp [f', φ]
    have hD : principalDivisor V.toScheme f' =
        (e : ℤ) • (codimOneEquivPrimeDivisor V.toScheme β).toWeilDivisor -
          (n : ℤ) • (codimOneEquivPrimeDivisor V.toScheme β₀).toWeilDivisor := by
      refine Subtype.ext (funext fun Z => ?_)
      rw [principalDivisor_apply, hf']
      have h := hord' ((codimOneEquivPrimeDivisor V.toScheme).symm Z)
      rw [show (((codimOneEquivPrimeDivisor V.toScheme).symm Z).1) = Z.genericPoint from by
        simp [codimOneEquivPrimeDivisor_symm_apply]] at h
      rw [h]
      have tv : ∀ Z Z' : PrimeDivisor V.toScheme,
          (Z'.toWeilDivisor).1 Z = if Z = Z' then 1 else 0 := by
        intro Z Z'
        by_cases hh : Z = Z'
        · subst hh; simp [PrimeDivisor.toWeilDivisor_val_self]
        · simp [hh, PrimeDivisor.toWeilDivisor_val_of_ne hh]
      simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, tv, Equiv.symm_apply_eq]
      split_ifs <;> simp
    have h0 : ((principalDivisor V.toScheme f' : WeilDivisor V.toScheme) :
        weilDivisorClassGroup V.toScheme) = 0 :=
      (AlgebraicGeometry.mk_eq_zero_iff _ _).2 ⟨f', rfl⟩
    rw [hD, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_zsmul,
      sub_eq_zero] at h0
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp),
      Pi.single_eq_same, hβ₀cls]
    simpa [ptClass, natCast_zsmul] using h0
  · have hT := ord_dominantFunctionFieldMap_eq_sum_pullDiv hY P.πW hgen
      (codimOneEquivPrimeDivisor _ (η i)) f hf0
      ({codimOneEquivPrimeDivisor _ β, codimOneEquivPrimeDivisor _ β₀} : Finset _)
      (fun b _ hb => by
        have h := hord' ((codimOneEquivPrimeDivisor V.toScheme).symm b)
        rw [show (((codimOneEquivPrimeDivisor V.toScheme).symm b).1) = b.genericPoint from by
          simp [codimOneEquivPrimeDivisor_symm_apply]] at h
        rw [h]
        have h1 : (codimOneEquivPrimeDivisor V.toScheme).symm b ≠ β := fun h =>
          hb (by simp [← h])
        have h2 : (codimOneEquivPrimeDivisor V.toScheme).symm b ≠ β₀ := fun h =>
          hb (by simp [← h])
        simp [h1, h2])
    rw [genericPoint_codimOneEquivPrimeDivisor, hηord i] at hT
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp),
      Pi.single_eq_same]
    have hr := congrFun hβ₀row i
    have hoβ := hord' β
    have hoβ₀ := hord' β₀
    show (e : ℤ) * mrowOf hY P.πW hgen η β i = n * (M i j₀ : ℤ)
    rw [← hr]
    unfold mrowOf
    by_cases hββ : β = β₀
    · subst hββ
      rw [Finset.pair_eq_singleton, Finset.sum_singleton, genericPoint_codimOneEquivPrimeDivisor, hoβ] at hT
      simp only [if_true] at hT
      have : ((e : ℤ) - n) * (pullDiv hY P.πW hgen (codimOneEquivPrimeDivisor V.toScheme β)).1
        (codimOneEquivPrimeDivisor _ (η i)) = 0 := hT.symm
      linarith
    · rw [Finset.sum_pair (fun h => hββ ((codimOneEquivPrimeDivisor V.toScheme).injective h)),
        genericPoint_codimOneEquivPrimeDivisor, genericPoint_codimOneEquivPrimeDivisor, hoβ, hoβ₀] at hT
      simp only [if_true, hββ, Ne.symm hββ, if_false] at hT
      linarith


open Classical in
include hS hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr in
/-- **(H5, leaf)** every bad prime divisor `β` is a component of a member of the pencil over a closed
point of `𝔸¹` outside `U₀`: reducible members have all components in `J` (`hBcomp`), an irreducible
member `F` satisfies `e_F F ~ d B_{j₀}` (`hBirr`, `s_g/s_{u₀}^d`) with proportional rows. -/
theorem locH5 [IsNoetherian S] (P : GraphModel L s₀ s₁ gS r p V G J B hG)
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
    ∀ β ∈ F, ∃ N : ℕ, 0 < N ∧ ∃ mm : J → ℤ,
      N • ptClass β = ∑ j, mm j • divClassV V (B j) ∧
      ∀ i, (N : ℤ) * mrowOf hY P.πW hgen η β i = ∑ j, mm j * (M i j : ℤ) := by
  classical
  intro β hβ
  obtain ⟨g, hg, hgi, hmin⟩ := locBadForm hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη od F hF
    β hβ (hS := hS)
  by_cases hirr : IsIrreducible (pencilFormZero L s₀ s₁ gS g)
  · exact irrMemberRelation hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη od hY hgen F hF M hM
      β hβ g hg hgi hirr hmin (hS := hS)
  · have hco : Order.coheight (V.ι β.1) = 1 := by
      rw [coheight_eq_of_isOpenImmersion V.ι]; exact β.2
    obtain ⟨j, hj⟩ := hBcomp g hg hgi hirr ⟨V.ι β.1, hco⟩ hmin
    obtain ⟨β', hβ'F, hβ'ι, hβ'cls, hβ'row⟩ :=
      locH4 hdim hp hpc hbase hV hGcof hBsub hBcomp hBirr P η hη od hY hgen F hF M hM (hS := hS) j
    have hββ' : β' = β := by
      apply Subtype.ext
      apply V.ι.isOpenEmbedding.injective
      rw [hβ'ι]
      exact congrArg Subtype.val hj
    subst hββ'
    refine ⟨1, one_pos, Pi.single j 1, ?_, fun i => ?_⟩
    · simp [hβ'cls]
    · have h := congrFun hβ'row i
      rw [h]
      simp [Pi.single_apply]

end

end KLOS.Lsim

end
