module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilNeron
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankGeo
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRows

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The rank-one condition (gap G5) and `pencil_detects`

* `detects_of_rankOne`: `RankOneData` + `KerStmt` give `DetectsLinSim` via `detectsLinSim_of_rank_one`.
* `fibre_relation` (proved): all members of a pencil have the same intersection
  multiplicity with `C_u`; with the unique factorisation in the regular local rings of `S` this is
  `μ·i_p(B_b, C_u) = Σ e_i·i_p(D_i, C_u)`.
* `rankOneData_of_fibre` (proved; G5): from the relation property `RelStmt`, the private base
  points and the fibre relation: `RankOneData` for every component `c i`.
* `pencil_detects`: for `P : PencilData` there is an infinite `N` such that for `u ∈ N` the curve `C_u`
  detects linear similarity (in `S`) to every component `D₀, D_x`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

section

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  {gS : S ⟶ Spec (.of K)} {W : Type u}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {c : Option W → CodimOne S}

theorem detects_of_rankOne (hS : NPVar S K gS) (V : S.Opens)
    (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)})
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] (ι : C ⟶ S) [IsClosedImmersion ι]
    [SmoothOfRelativeDimension 1 (ι ≫ gS)] (hCV : Set.range ι ⊆ V) (hker : KerStmt V ι hCV)
    (x : CodimOne S) (h : RankOneData V ι hCV x) : DetectsLinSim (Set.range ι) x := by
  obtain ⟨r, hr, pts, hinj, hpts, hrank⟩ := h
  exact KLOS.detectsLinSim_of_rank_one hS V hV ι hCV hker x r hr pts hinj hpts hrank

/-- **Leaf (fibre relation).**  For `u ∈ G`, `u ≠ u₁` there are `μ > 0` and multiplicities
`e : Option W → ℕ` (the orders of `s₀` along `D₀, D_x`) such that at every base point `y` of `C_u`
`μ·i_y(B_b, C_u) = Σ_i e_i·i_y(D_i, C_u)`.
Proof: at a base point `p` the local ring `𝒪_{S,p}` is regular (`p ∈ V`), hence a UFD, so
`s_{u₁} = unit·π_b^μ` and `s₀ = unit·∏ π_{D_i}^{e_i}`; the ideals `(s_{u₁}, s_u)` and `(s₀, s_u)` both
equal `(s₀, s₁)` since `u ≠ u₁`, `u ≠ 0`; and `length 𝒪/(π^e, h) = e·length 𝒪/(π, h)` for `π ∤ h`
(filtration by powers of `π`). -/
theorem fibre_relation [Fintype W] (hS : NPVar S K gS) (P : PencilData gS L s₀ s₁ c) (u : K) (hu : u ∈ P.G)
    (hne : u ≠ P.u₁) :
    haveI := (P.hG u hu).1
    haveI := (P.hG u hu).2.1
    ∃ (μ : ℕ) (e : Option W → ℕ), 0 < μ ∧ ∀ y : KLOS.pencilMember L s₀ s₁ u gS,
      memι gS L s₀ s₁ u y ∈ Set.range P.p →
        μ * (intersMult (memι gS L s₀ s₁ u) y P.b.1).toNat =
          ∑ i, e i * (intersMult (memι gS L s₀ s₁ u) y (c i).1).toNat := by
  haveI : IsNormal S := KLOS.isNormal_of_isNormalScheme hS.normal
  haveI : IsProper gS := hS.isProper
  haveI : CompactSpace S := (quasiCompact_iff_compactSpace gS).mp inferInstance
  exact Rk.fibre_aux P u hu hne

/-- **Leaf (G5, linear algebra on the multiplicity matrix).**  Suppose `RelStmt` holds at `u ∈ G`,
`u ≠ u₁`, together with the fibre relation.  Then `RankOneData` holds for every component `c i`.

Proof: label the base points `pu q` on `C_u` (they lie on every member and are closed points of the
curve).  `intersMult` is `≥ 1` at `p_q` exactly if `p_q` lies on the curve (`intersMult_pos_X`, using
`C_u ⊄ B` since `C_u ∩ Z(s₀)` is the finite base locus; `intersMult_eq_zero_of_not_specializes`).  Take
`pts` = the points over `{q : p_q ∈ D_i}` (`D_i ∩ C_u ⊆ Z(s₀) ∩ Z(s_u) = base locus`) and
`a₀_q = i_{p_q}(D_i, C_u)`.  If `a` (extended by `0`) is a combination `Σ_j b_j row_j` then at the private
point `q_{i'}` of every other component `i' ≠ i` (where `a = 0`, and only the rows of `b`, `D_{i'}` are
nonzero): `b_{i'} = -(e_{i'}/μ) b_b`; substituting and using the fibre relation at every `q`:
`a_q = (b_i + (e_i/μ) b_b)·i_{p_q}(D_i, C_u)`, i.e. `a ∈ ℚ·a₀`. -/
theorem rankOneData_of_fibre [Fintype W] (hS : NPVar S K gS) (P : PencilData gS L s₀ s₁ c) (u : K) (hu : u ∈ P.G)
    (hne : u ≠ P.u₁)
    (hfib :
      haveI := (P.hG u hu).1
      haveI := (P.hG u hu).2.1
      ∃ (μ : ℕ) (e : Option W → ℕ), 0 < μ ∧ ∀ y : KLOS.pencilMember L s₀ s₁ u gS,
        memι gS L s₀ s₁ u y ∈ Set.range P.p →
          μ * (intersMult (memι gS L s₀ s₁ u) y P.b.1).toNat =
            ∑ i, e i * (intersMult (memι gS L s₀ s₁ u) y (c i).1).toNat)
    (hrel :
      haveI := (P.hG u hu).1
      haveI := (P.hG u hu).2.1
      RelStmt P.V P.BF P.p (memι gS L s₀ s₁ u) (P.hG u hu).2.2.2)
    (hbad : P.badDiv = ∅) (i : Option W) :
    haveI := (P.hG u hu).1
    haveI := (P.hG u hu).2.1
    RankOneData P.V (memι gS L s₀ s₁ u) (P.hG u hu).2.2.2 (c i) := by
  haveI := (P.hG u hu).1
  haveI := (P.hG u hu).2.1
  haveI := (P.hG u hu).2.2.1
  haveI : IsNormal S := KLOS.isNormal_of_isNormalScheme hS.normal
  haveI : IsProper gS := hS.isProper
  haveI : CompactSpace S := (quasiCompact_iff_compactSpace gS).mp inferInstance
  haveI : CompactSpace (KLOS.pencilMember L s₀ s₁ u gS) :=
    (memι gS L s₀ s₁ u).isClosedEmbedding.compactSpace
  have hu0 : u ≠ 0 := fun h => P.zero_notMem (h ▸ hu)
  refine Rk.rankOne_aux P (memι gS L s₀ s₁ u) (memι gS L s₀ s₁ u ≫ gS) (P.hG u hu).2.2.2
    (fun q => Rk.base_subset_range P u q) (fun i => Rk.inter_subset P u hu0 i)
    (fun i => Rk.not_range_subset P u hu 0 hu0 _ ?_) hfib hrel hbad i
  rw [pencilSec_zero, P.zero_eq]
  exact Set.subset_iUnion (fun i => closure {(c i).1}) i

/-- **Corollary 8.4.7 + 8.5.11 on the surface** (all the pieces of 8.5.12 step (4)-(5)):
there is an infinite set `N ⊆ P.G` such that for `u ∈ N` the curve `C_u` detects linear similarity
(in `S`) to each component `c i` of the special member. -/
theorem pencil_detects [Fintype W] (hS : NPVar S K gS) (hdim : topologicalKrullDim S = 2)
    (P : PencilData gS L s₀ s₁ c) (hbad : P.badDiv = ∅) :
    ∃ N : Set K, N.Infinite ∧ ∀ u ∈ N, u ∈ P.G ∧
      ∀ i, DetectsLinSim (Set.range (memι gS L s₀ s₁ u)) (c i) := by
  obtain ⟨N₀, hN₀, hN₀'⟩ := neron_rel_ker hS hdim P hbad
  refine ⟨N₀ \ {P.u₁}, hN₀.diff (Set.finite_singleton _), fun u hu => ?_⟩
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hG, hrel, hker⟩ := hN₀' u hu0
  refine ⟨hG, fun i => ?_⟩
  haveI := (P.hG u hG).1
  haveI := (P.hG u hG).2.1
  haveI := (P.hG u hG).2.2.1
  exact detects_of_rankOne hS P.V P.hV (memι gS L s₀ s₁ u) (P.hG u hG).2.2.2 hker (c i)
    (rankOneData_of_fibre hS P u hG hu1 (fibre_relation hS P u hG hu1) hrel hbad i)

end

end KLOS.Lsim.Dense

end
