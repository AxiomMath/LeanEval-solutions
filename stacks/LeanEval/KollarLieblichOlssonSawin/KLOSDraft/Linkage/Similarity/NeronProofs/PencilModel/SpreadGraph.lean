module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSmooth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxEqB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGenWire

set_option maxSynthPendingDepth 3

/-!
# `K`-level geometry of the graph closure `Γ ⊂ 𝔸¹_S` of a pencil  (leaves of `exists_kModel`)

All statements here are about the scheme `graphZ L s₀ s₁` over `K` (no spreading out); they are the
inputs for the choice of the open `U₀` in `LeafA.lean`.  Each takes the bundled hypotheses
`PencilHyp` of the (corrected) statement of `exists_kModel`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- **Geometric connectedness of the generic fibre of the graph closure.**  The fibre of
`Γ ⟶ 𝔸¹_K` over (any geometric point over) the generic point of `𝔸¹_K` is connected.

Proof (math; this is where `hBcomp` is used).  `Γ` is integral (a Cartier divisor in `𝔸¹_S`, pure of
dimension `2`, birational to `S`, the fibres over the base points having dimension `1`), and
`K(Γ) = K(S) ∋ t = -s₀/s₁`.  The generic fibre `Γ_η` is proper over `K(t)` and integral, so
`E := H⁰(Γ_η, 𝒪)` is a finite field extension of `K(t)` inside `K(S)`, and (char `0`) `Γ_η` is
geometrically connected iff `E = K(t)`.  Suppose `d = [E : K(t)] ≥ 2`; write `E = K(t)[y]/(g)` with
`g ∈ K[t][y]` irreducible.  `g` has positive `t`-degree: otherwise `E = K'(t)` with `K' = K[y]/(g)`,
`[K' : K] ≥ 2` algebraic over `K` inside `K(S)`, contradicting `NPVar.algClosed`.  Let
`Q = Spec_{𝔸¹} π_*𝒪_Γ` (Stein factorisation; finite over `𝔸¹`, integral, `Γ ⟶ Q` surjective);
over a dense open of `𝔸¹` it is `K[t][y]/(g)`, étale of degree `d`.  For all but finitely many
`c ∈ K` the polynomial `g(t, c) ∈ K[t]` has positive degree; let `P_c` be an irreducible factor and
`z_c = (P_c)` the closed point.  Then `g_{z_c}(y) ∈ κ(z_c)[y]` has the root `c`, so (for `z_c` in the
étale locus) `Q_{z_c}` is a product of at least two fields; as `Γ_{z_c} ⟶ Q_{z_c}` is surjective,
`Γ_{z_c}` is disconnected.  A closed point `z` carries at most `d` of the values `c`, so the
`z_c` are infinitely many.  The image `C_z = π₁(Γ_z) = pencilFormZero g_z` (`g_z` the irreducible
binary form of `P_c`) is then not irreducible: each connected piece of `Γ_z` contains a generic point
over a non-base point (the fibre of `Γ_z` over the closed base points is zero-dimensional while
`Γ ⟶ 𝔸¹` is flat with pure one-dimensional fibres), and `π₁` is injective off the base points.  By
`hBcomp` these generic points of components of `C_z` are among the finitely many `B_j`; but a
non-base point lies in exactly one member, so the generic points obtained for different `z_c` are
pairwise distinct: contradiction with `J` finite.  (NB: the "section through a base point" argument
of the module docstring of `LeafA` is not enough when the base points are not rational, and
without `hBcomp` the statement is false: for the pencil of the pointless real conic `Q ⊂ ℙ²_ℝ`
pulled back to `Q × ℙ¹`, every real member is integral and smooth.) -/
theorem generic_geomConn (H : PencilHyp gS L s₀ s₁ r p V G J B) :
    ∀ (E : Type u) [Field E] (y : Spec (.of E) ⟶ Line K),
      (∀ x, y.base x = genericPoint (Line K)) →
        ConnectedSpace (pullback (graphToLine L s₀ s₁ gS) y : Scheme.{u}) :=
  generic_geomConn_aux H

/-- **The projection of the graph closure over a smooth locus lands in the regular locus.**  If
`Γ ⟶ 𝔸¹_K` is smooth over `Ω`, every point of `W = Γ|_Ω` maps to a point of the regular locus `V` of
`S`.

Proof (math).  `W` is smooth over `K` (`W ⟶ Ω ⊆ 𝔸¹_K ⟶ Spec K`) hence all stalks of `W` are regular
(Stacks: `[Smooth q] → IsRegularLocalRing (Y.presheaf.stalk y)` for `q : Y ⟶ Spec k`,
`StacksDraft/AlgebraicGeometry/Chow/ZeroCyclesBertiniStalks.lean`).  Let `w ∈ W` over `x ∈ S`.
* If `x` is not a base point: at `w` the section `s₀ + t s₁` vanishes, so `s₁(x) ≠ 0` (else
  `s₀(x) ≠ 0`, and `s₀ + t s₁` would not vanish at `w`).  On the open `S ∖ Z(s₁)` the projection
  `Γ ⟶ S` is an isomorphism (graph of `-s₀/s₁`), so `𝒪_{Γ,w} ≅ 𝒪_{S,x}` and `𝒪_{S,x}` is regular.
* If `x = p_i` is a base point: pick `u ∈ G` (`Gᶜ` finite, `K` infinite); `p_i ∈ Z(s_u) ⊆ V` by `hG`. -/
theorem graphOver_range_subset_V (H : PencilHyp gS L s₀ s₁ r p V G J B) (Ω : (Line K).Opens)
    (hΩ : SmoothOver 1 (graphToLine L s₀ s₁ gS) Ω) (w : graphOver L s₀ s₁ gS Ω) :
    graphOverToS L s₀ s₁ gS Ω w ∈ V :=
  graphOver_range_subset_V_aux H Ω hΩ w

/-- **The only point of `Γ` over the generic point of `B_j`.**  If `B_j ⊆ C_u` (`u ∈ K`), any
point of `Γ` mapping to the generic point of `B_j` lies over the rational point `u` of `𝔸¹_K`.

Proof (math).  The generic point `x` of `B_j` has codimension one so is
not a base point (`hpc`: base points are closed, `dim S = 2`), hence `(s₀(x), s₁(x)) ≠ 0` in `κ(x)`
and `s_{u_j}(x) = 0` determines `t = u_j` on the fibre. -/
theorem graphToS_eq_B (H : PencilHyp gS L s₀ s₁ r p V G J B) (jj : J) (u : K)
    (hu : closure {(B jj).1} ⊆ zeroSetOf L (pencilSec L s₀ s₁ u gS)) :
    ∀ w : graphZ L s₀ s₁, graphToS L s₀ s₁ w = (B jj).1 →
      ∃ x : Spec (.of K), (graphToLine L s₀ s₁ gS).base w = (ratLine K u).base x := by
  intro w hw
  set ι := (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)).subschemeι
    with hι
  have hmem : (B jj).1 ∈ zeroSetOf L (pencilSec L s₀ s₁ u gS) := hu (subset_closure rfl)
  -- `s₁` does not vanish at the generic point of `B jj`
  have hs1 : (B jj).1 ∉ zeroSetOf L s₁ := by
    intro h1
    have h0 : (B jj).1 ∈ zeroSetOf L s₀ := by
      have := mem_zeroSetOf_of_add_smul L s₀ s₁ (algebraMapΓ gS u) (B jj).1
        (by simpa [zeroSetOf, pencilSec] using hmem) (by simpa [zeroSetOf] using h1)
      simpa [zeroSetOf] using this
    have hb : (B jj).1 ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := ⟨h0, h1⟩
    rw [H.hbase] at hb
    obtain ⟨i, hi⟩ := hb
    exact not_isClosed_codimOne H.hS H.hdim (B jj) (hi ▸ H.hpc i)
  set z : 𝔸(PUnit.{u+1}; S) := ι.base w with hz
  have hzx : lineToBase S z = (B jj).1 := hw
  have hz3 : z ∈ zeroSetOf ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁) := by
    rw [← range_zeroSchemeOfSection]; exact ⟨w, rfl⟩
  have h4 := notMem_basicOpen_coord_sub s₀ s₁ gS u z (by rw [hzx]; exact hs1)
    (by rw [hzx]; exact hmem) hz3
  have h5 : (graphToLine L s₀ s₁ gS).base w ∉ (Line K).basicOpen
      (AffineSpace.coord (Spec (.of K)) PUnit.unit -
        (Line.toSpec K).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom u)) := by
    intro h
    apply h4
    have h6 : (AffineSpace.map PUnit.{u+1} gS).base z ∈
        (Line K).basicOpen (AffineSpace.coord (Spec (.of K)) PUnit.unit -
          (Line.toSpec K).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom u)) := h
    have h7 : AffineSpace.map PUnit.{u+1} gS ⁻¹ᵁ (Line K).basicOpen
        (AffineSpace.coord (Spec (.of K)) PUnit.unit -
          (Line.toSpec K).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom u)) =
        𝔸(PUnit.{u+1}; S).basicOpen (AffineSpace.coord S PUnit.unit -
          (lineToBase S).appTop.hom (algebraMapΓ gS u)) := by
      rw [Scheme.preimage_basicOpen]
      congr 1
      exact map_appTop_coord_sub gS u
    rw [← h7]
    exact h6
  exact exists_ratLine_of_notMem_basicOpen u _ h5

end KLOS.Lsim

end
