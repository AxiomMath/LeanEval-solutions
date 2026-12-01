module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicHBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH5Aux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH5Stalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH5RelClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH5RelOrd

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# `PicH5Rel`: the rational function `g(s₀,-s₁)/s_{u₀}^d` attached to an irreducible member

For an irreducible member `M_g` of the pencil with generic point `β` (in `V`), the ratio
`g(s₀,-s₁)/s_{u₀}^d ∈ K(V)` (where `closure {B j₀} = Z(s₀ + u₀ s₁)`, `hBirr`) has divisor
`e [β] - n [B j₀]` on `V`, and its pullback to `W` has order `0` along each `η_i` (stalk
computation `stalk_relation_at_generic_line_point`: on `W` over the generic point of the line,
`g(a,-b) = unit · (a + u₀ b)^d`, and `η_i` lies over the generic point of the line).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Order

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup GraphModel.instField GraphModel.instAlg

/-- The function-field extension of a dominant morphism depends only on the morphism. -/
theorem dffm_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f g : X ⟶ Y) [IsDominant f]
    [IsDominant g] (h : f = g) : dominantFunctionFieldMap f = dominantFunctionFieldMap g := by
  subst h; rfl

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
/-- For an irreducible member `M_g` with minimal point `β` in `V`, there is a
nonzero rational function `f = g(s₀,-s₁)/s_{u₀}^d ∈ K(V)` (with `closure {B j₀} = Z(s_{u₀})`, `hBirr`)
whose divisor on `V` is `e [β] - n [B j₀|_V]` with `e > 0`, and whose pullback to `W = Γ|_{U₀}` has
order `0` along every `η_i`.

Math route: (1) `f` = the ratio of the sections `g(s₀,-s₁)` and `s_{u₀}^d` of `L^{⊗ d}`
(`d = deg g`), nonzero since `M_g ≠ S`; (2) `ord_c f = ord_c g(s) - d·ord_c s_{u₀}`; the zero set of
`g(s)` is the irreducible `M_g` whose only codimension-one point is `β` (`hmin`, `hirr`), and
`Z(s_{u₀}) = closure {B j₀}` has the only codimension-one point `B j₀`; put `e = ord_β g(s) > 0`,
`n = d·ord_{B j₀} s_{u₀}`; (3) `η_i` lies over `p_i` and over the generic point of the line, so by
`stalk_relation_at_generic_line_point` `g(a,-b) = unit·(a+u₀b)^d` at `η_i`, i.e. the pullback of `f`
is a unit there (`ord = 0`). -/
theorem pencilRatio_exists [IsNoetherian S] (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme] [IsNoetherian V.toScheme]
    [IsDominant P.πW]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η) (od : OpenData P η)
    (β : CodimOne V.toScheme) (g : MvPolynomial (Fin 2) K)
    (hg : g.IsHomogeneous g.totalDegree) (hgi : Irreducible g)
    (hirr : IsIrreducible (pencilFormZero L s₀ s₁ gS g))
    (hmin : IsMinPt (pencilFormZero L s₀ s₁ gS g) (V.ι β.1)) :
    ∃ f : V.toScheme.functionField, f ≠ 0 ∧ ∃ (e n : ℕ) (j₀ : J), 0 < e ∧
      (∀ c : CodimOne V.toScheme, V.toScheme.ord f c.1 =
        (if c = β then (e : ℤ) else 0) - (if V.ι c.1 = (B j₀).1 then (n : ℤ) else 0)) ∧
      ∀ i, (graphOver L s₀ s₁ gS P.Uo).ord (dominantFunctionFieldMap P.πW f) (η i).1 = 0 := by
  classical
  have hg0 : g ≠ 0 := hgi.ne_zero
  set d := g.totalDegree with hd
  have hd1 : 1 ≤ d := one_le_totalDegree_of_irreducible hgi
  have hclosed := isClosed_pencilFormZero_of_homogeneous (L := L) (s₀ := s₀) (s₁ := s₁) (gS := gS) hd1 hg
  have hβc : coheight (V.ι β.1) = 1 := by
    rw [coheight_eq_of_isOpenImmersion V.ι]; exact β.2
  have hξ0 : coheight (genericPoint S) = 0 :=
    Order.coheight_eq_zero.2 fun b _ => genericPoint_specializes b
  have hNξ : genericPoint S ∉ pencilFormZero L s₀ s₁ gS g := fun hmem => by
    have h1 := hmin.2 _ hmem (genericPoint_specializes _)
    rw [h1, hβc] at hξ0
    exact absurd hξ0 one_ne_zero
  obtain ⟨j₀, u₀, hj₀⟩ := hBirr
  have hDξ : genericPoint S ∉ zeroSetOf L (pencilSec L s₀ s₁ u₀ gS) := fun hmem => by
    rw [← hj₀] at hmem
    have h1 : (B j₀).1 ⤳ genericPoint S := specializes_iff_mem_closure.2 hmem
    have h2 : genericPoint S = (B j₀).1 := (Specializes.antisymm (genericPoint_specializes _) h1).eq
    rw [h2, (B j₀).2] at hξ0
    exact absurd hξ0 one_ne_zero
  obtain ⟨fS, hfS0, hfS⟩ := exists_ratio_fn_loc (s₀ := s₀) (s₁ := s₁) (gS := gS) hg u₀ hNξ hDξ
  choose E A Bc hP using fun x : S => exists_stalkBasis_data s₀ s₁ x
  let N : ∀ x : S, S.presheaf.stalk x := fun x => MvPolynomial.eval₂ (stalkAlg gS x) ![A x, -Bc x] g
  let D : ∀ x : S, S.presheaf.stalk x := fun x => A x + stalkAlg gS x u₀ * Bc x
  have hloc : ∀ x : S, stalkToFunctionField x (D x) ≠ 0 ∧
      stalkToFunctionField x (N x) = fS * stalkToFunctionField x (D x) ^ d := fun x =>
    hfS x (E x) (hP x).1 (A x) (Bc x) (hP x).2.1 (hP x).2.2
  have hNne : ∀ x, N x ≠ 0 := fun x h0 => by
    have h1 := (hloc x).2
    rw [h0, map_zero] at h1
    exact mul_ne_zero hfS0 (pow_ne_zero _ (hloc x).1) h1.symm
  have hDne : ∀ x, D x ≠ 0 := fun x h0 => (hloc x).1 (by rw [h0, map_zero])
  have hNmem : ∀ x, x ∈ pencilFormZero L s₀ s₁ gS g ↔ N x ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x) :=
    fun x => mem_pencilFormZero_iff s₀ s₁ x (E x) (hP x).1 (A x) (Bc x) (hP x).2.1 (hP x).2.2 g d hg
  have hDmem : ∀ x, x ∈ zeroSetOf L (pencilSec L s₀ s₁ u₀ gS) ↔
      D x ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x) := fun x =>
    mem_zeroSetOf_iff_of_basis _ x (E x) (hP x).1 _ (germ_pencilSec x (E x) (A x) (Bc x) (hP x).2.1 (hP x).2.2 u₀)
  have hord : ∀ x, S.ord fS x = S.ord (stalkToFunctionField x (N x)) x -
      d * S.ord (stalkToFunctionField x (D x)) x := fun x =>
    ord_ratio_eq hfS0 (hloc x).1 (hloc x).2
  have hxV : ∀ z : V.toScheme, V.ι z ∈ V := fun z => z.2
  have hdvr : ∀ z : V.toScheme, coheight (V.ι z) = 1 →
      IsDiscreteValuationRing (S.presheaf.stalk (V.ι z)) := fun z hz => by
    refine isDVR_stalk_of_regular hz ?_
    have : V.ι z ∈ (V : Set S) := hxV z
    rw [hV] at this
    exact this
  have hcoh : ∀ c : CodimOne V.toScheme, coheight (V.ι c.1) = 1 := fun c => by
    rw [coheight_eq_of_isOpenImmersion V.ι]; exact c.2
  have hoN0 : ∀ x : S, coheight x = 1 → x ∉ pencilFormZero L s₀ s₁ gS g →
      S.ord (stalkToFunctionField x (N x)) x = 0 := fun x hx hnot =>
    ord_stf_of_isUnit hx (IsLocalRing.notMem_maximalIdeal.mp (fun h => hnot ((hNmem x).2 h)))
  have hoD0 : ∀ x : S, coheight x = 1 → x ∉ zeroSetOf L (pencilSec L s₀ s₁ u₀ gS) →
      S.ord (stalkToFunctionField x (D x)) x = 0 := fun x hx hnot =>
    ord_stf_of_isUnit hx (IsLocalRing.notMem_maximalIdeal.mp (fun h => hnot ((hDmem x).2 h)))
  have hFβ : ∀ x : S, coheight x = 1 → x ∈ pencilFormZero L s₀ s₁ gS g → x = V.ι β.1 :=
    fun x hx hm => eq_of_mem_of_isMinPt hclosed hirr hmin hβc hm hx
  have hFB : ∀ x : S, coheight x = 1 → x ∈ zeroSetOf L (pencilSec L s₀ s₁ u₀ gS) → x = (B j₀).1 :=
    fun x hx hm => by
      rw [← hj₀] at hm
      exact (eq_of_specializes_of_coheight_eq_one (specializes_iff_mem_closure.2 hm) (B j₀).2 hx).symm
  have hepos : 1 ≤ S.ord (stalkToFunctionField (V.ι β.1) (N (V.ι β.1))) (V.ι β.1) := by
    haveI := hdvr β.1 hβc
    exact one_le_ord_stf hβc (hNne _) ((hNmem _).1 hmin.1)
  have hDnn : ∀ c : CodimOne V.toScheme,
      0 ≤ S.ord (stalkToFunctionField (V.ι c.1) (D (V.ι c.1))) (V.ι c.1) := fun c => by
    haveI := hdvr c.1 (hcoh c)
    exact ord_stf_nonneg (hcoh c) (hDne _)
  have hNformula : ∀ c : CodimOne V.toScheme,
      S.ord (stalkToFunctionField (V.ι c.1) (N (V.ι c.1))) (V.ι c.1) =
        if c = β then ((S.ord (stalkToFunctionField (V.ι β.1) (N (V.ι β.1))) (V.ι β.1)).toNat : ℤ)
          else 0 := fun c => by
    by_cases hc : c = β
    · subst hc
      rw [if_pos rfl, Int.toNat_of_nonneg (by omega)]
    · rw [if_neg hc]
      refine hoN0 _ (hcoh c) (fun hm => hc ?_)
      exact Subtype.ext (V.ι.isOpenEmbedding.injective (hFβ _ (hcoh c) hm))
  have hDformula : ∀ c : CodimOne V.toScheme,
      (d : ℤ) * S.ord (stalkToFunctionField (V.ι c.1) (D (V.ι c.1))) (V.ι c.1) =
        if V.ι c.1 = (B j₀).1 then
          ((d * (S.ord (stalkToFunctionField (B j₀).1 (D (B j₀).1)) (B j₀).1).toNat : ℕ) : ℤ)
          else 0 := fun c => by
    by_cases hc : V.ι c.1 = (B j₀).1
    · rw [if_pos hc]
      have := hDnn c
      rw [hc] at this ⊢
      push_cast
      rw [Int.toNat_of_nonneg this]
    · rw [if_neg hc, hoD0 _ (hcoh c) (fun hm => hc (hFB _ (hcoh c) hm)), mul_zero]
  haveI : IsDominant V.ι := isDominant_opensι (U := V)
  refine ⟨dominantFunctionFieldMap V.ι fS, fun h => hfS0 ((dominantFunctionFieldMap V.ι).injective
    (by rw [h, map_zero])), (S.ord (stalkToFunctionField (V.ι β.1) (N (V.ι β.1))) (V.ι β.1)).toNat,
    d * (S.ord (stalkToFunctionField (B j₀).1 (D (B j₀).1)) (B j₀).1).toNat, j₀, by omega, ?_, ?_⟩
  · intro c
    rw [Stacks.Chow.ord_dominantFunctionFieldMap_of_isOpenImmersion V.ι fS c.1]
    show S.ord fS (V.ι c.1) = _
    rw [hord, hNformula c, ← hDformula c]
  · intro i
    haveI hdomG : IsDominant (graphOverToS L s₀ s₁ gS P.Uo) := by
      rw [← P.πW_ι]; infer_instance
    have hcomp : dominantFunctionFieldMap P.πW (dominantFunctionFieldMap V.ι fS) =
        dominantFunctionFieldMap (graphOverToS L s₀ s₁ gS P.Uo) fS := by
      have e1 : dominantFunctionFieldMap (graphOverToS L s₀ s₁ gS P.Uo) =
          dominantFunctionFieldMap (P.πW ≫ V.ι) :=
        dffm_congr _ _ P.πW_ι.symm
      rw [e1, Stacks.Chow.dominantFunctionFieldMap_comp]
      rfl
    rw [hcomp]
    obtain ⟨u, hu⟩ := stalk_relation_at_generic_line_point (η i).1 (hη.line_generic i) rfl
      (E (graphOverToS L s₀ s₁ gS P.Uo (η i).1)) (hP _).1 (A _) (Bc _) (hP _).2.1 (hP _).2.2 g d hg
      u₀ (dehomogEval_ne_zero hg hg0)
    exact ord_dffm_eq_zero (graphOverToS L s₀ s₁ gS P.Uo) (η i).1 (η i).2 fS _ _ d (hloc _).1
      (hloc _).2 u hu

end

end KLOS.Lsim

end
