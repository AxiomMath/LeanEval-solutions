module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SimBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.Forward
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.Backward
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Residue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.TransvProofs.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.TransvProofs.MinRestrictive
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.SectionMeets
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.DimLemma
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.WFamilyProofs.Reduce
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.WFamilyProofs.Exist

set_option maxSynthPendingDepth 3

/-!
# Minimally restrictive linking and transversality (book 8.8.2, 8.8.3, 8.8.4, 8.8.5; Query 3)

`Q3 sa n r C H` (`Defs.lean`): linking is minimally restrictive on `H` relative to `C`.
Main result `q3_iff_reduced` (= T-8.8.5): for an ample prime divisor `H` and a geometrically
connected curve `C` with `C ∩ H ⊂ X^ns`, `Q3 ↔ C ∩ H` is reduced (equivalently transversal).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

/-- **P-8.8.2** (difficulty: very hard; gap G7).  `Z, W₁, W₂` closed integral geometrically
connected, `dim Z ≥ 1`, `dim W_i ≥ r`, `dim W₁ ≥ 2`, `dim (Z ∩ W_i) = 0`, and equal supports `Z ∩ W₁ = Z ∩ W₂`
(needed for `⇐`: for different supports it is false, e.g. `T₁` a rational point not in `T₂`; `⇒` holds
without it).  Then
`Z ∩ W₁ ⊂ Z ∩ W₂` as schemes iff linking on `W₂` determines linking on `W₁`.
Route (`⇒`): restriction `H⁰(T₂) → H⁰(T₁)`, `8.7.2` = `isLinkedL_iff_sections` and `8.3.10`;
(`⇐`, contrapositive): the kernel `N` of `k[T₁]^× → k[T₁∩T₂]^×` is a commutative unipotent group times
Weil restrictions of `G_m`; Case A (rank `N(k) = ∞`: Bertini on `W₁`, Hilbert on curves), Case B
(`k` a number field via `finiteRank_coker_iff`-type arguments).  Needs
`exists_goodLift`, `exists_goodLift_curve`, `isLinkedL_iff_sections`, algebra of `Algebra.lean`. -/
theorem schemeLE_iff_linkingDetermines {n r : ℕ} [CharZero k] (h : Hr X k f n r)
    {H₀ : CodimOne X} (h₀ : saOf X H₀ H₀) (Z W₁ W₂ : Set X)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hW₁ : IsClosed W₁ ∧ IsIrreducible W₁)
    (hW₂ : IsClosed W₂ ∧ IsIrreducible W₂) (hZc : GeomConn f Z) (hW₁c : GeomConn f W₁)
    (hW₂c : GeomConn f W₂) (hZd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z)
    (hW₁d : (2 : WithBot ℕ∞) ≤ topologicalKrullDim W₁) (hW₁r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₁)
    (hW₂r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₂)
    (h₁ : topologicalKrullDim (Z ∩ W₁ : Set X) = (0 : ℕ))
    (h₂ : topologicalKrullDim (Z ∩ W₂ : Set X) = (0 : ℕ)) (hsupp : Z ∩ W₁ = Z ∩ W₂) :
    SchemeLE (ιT Z W₁) (ιT Z W₂) ↔ LinkingDetermines (saOf X) H₀ Z W₁ W₂ :=
  ⟨SLE.linkingDetermines_of_schemeLE h h₀ Z W₁ W₂ hZ hW₁ hW₂ hZc hW₁c hW₂c hZd hW₁d hW₁r hW₂r h₁ h₂,
   SLE.schemeLE_of_linkingDetermines h h₀ Z W₁ W₂ hZ hW₁ hW₂ hZc hW₁c hW₂c hZd hW₁d hW₁r hW₂r h₁ h₂ hsupp⟩

/-- The family `𝒲(Z, P)` of book 8.8.4: `L`-isci's of dimension `r` with `Z ∩ W = P` as sets. -/
def WFamily (sa : CodimOne X → CodimOne X → Prop) (n r : ℕ) (H₀ : CodimOne X) (Z P : Set X) :
    Set (Set X) :=
  {W | IsLisci sa n r H₀ W ∧ Z ∩ W = P}

/-- **L-8.8.4** (difficulty: hard; Bertini smoothness/jets, 10.1.2–10.1.5, 10.1.16).  `Z` of dimension
`< n − r`, `P ⊂ Z` finite set of closed points.  The scheme-theoretic intersection of all
`W ∈ 𝒲(Z, P)` is the reduced scheme on `P`: any `j : S ⟶ X` factoring through every `redSub W`
factors through `redSub P`. -/
theorem iInter_wFamily {n r : ℕ} (h : Hr X k f n r) {H₀ : CodimOne X} (h₀ : saOf X H₀ H₀)
    (Z : Set X) (hZ : IsClosed Z) (hZd : topologicalKrullDim Z + r < n) (P : Set X)
    (hP : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x}) (hPZ : P ⊆ Z) (hPne : P.Nonempty)
    {S : Scheme.{u}} (j : S ⟶ X)
    (hj : ∀ W ∈ WFamily (saOf X) n r H₀ Z P, ∃ g : S ⟶ redSub W, g ≫ redSubι W = j) :
    ∃ g : S ⟶ redSub P, g ≫ redSubι P = j := by
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom h.np.proj
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  refine WF.exists_factor_redSub (WFamily (saOf X) n r H₀ Z P) (fun W hW => hW.1.1) P hP hPc
    ?_ ?_ j hj
  · intro q hq hqP
    obtain ⟨W, hW, hZW, hqW⟩ := WF.exists_lisci_missing h h₀ Z hZ hZd P hP hPc hPZ q hq hqP
    exact ⟨W, ⟨hW, hZW⟩, hqW⟩
  · intro p hp
    exact WF.exists_lisci_jets h h₀ Z hZ hZd P hP hPc hPZ p hp

/-- **C-8.8.3** (difficulty: medium; from `schemeLE_iff_linkingDetermines` and `iInter_wFamily`).
`Z`, `W` integral geometrically connected, `dim (Z∩W) = 0`, `dim Z + r < n`, `dim W ≥ 2`:
linking is minimally restrictive on `W` relative to `Z` iff `Z ∩ W` is reduced. -/
theorem minRestrictive_iff_reduced {n r : ℕ} [CharZero k] (h : Hr X k f n r) {H₀ : CodimOne X}
    (h₀ : saOf X H₀ H₀) (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hW : IsClosed W ∧ IsIrreducible W) (hZc : GeomConn f Z) (hWc : GeomConn f W)
    (hZd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z) (hZn : topologicalKrullDim Z + r < n)
    (hWd : (2 : WithBot ℕ∞) ≤ topologicalKrullDim W)
    (hWr : (r : WithBot ℕ∞) ≤ topologicalKrullDim W)
    (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ)) :
    MinRestrictive (saOf X) n r H₀ Z W ↔ IsReduced (interSch Z W) := by
  haveI : IsNoetherian X := isNoetherian_of_isProjectiveHom h.np.proj
  have hr1 : 1 ≤ r := by rcases h.adm with h | ⟨h, _⟩ <;> omega
  have hPcl : IsClosed (Z ∩ W) := hZ.1.inter hW.1
  obtain ⟨hPfin, hPpts⟩ := TransvProofs.finite_closed_of_dim_zero hPcl hdim
  have hPne : (Z ∩ W).Nonempty := Lift.nonempty_inter_of_dim_zero hdim
  have key : ∀ W₂, IsLisci (saOf X) n r H₀ W₂ → Z ∩ W₂ = Z ∩ W →
      (SchemeLE (ιT Z W) (ιT Z W₂) ↔ LinkingDetermines (saOf X) H₀ Z W W₂) := by
    intro W₂ hl he
    obtain ⟨hc, hirr, hdim2, -⟩ := id hl
    refine schemeLE_iff_linkingDetermines h h₀ Z W W₂ hZ hW ⟨hc, hirr⟩ hZc hWc
      (lisci_geomConnected h (by omega) H₀ W₂ hl) hZd hWd hWr hdim2.ge hdim
      (he ▸ hdim) he.symm
  constructor
  · intro mr
    obtain ⟨g, hg⟩ := iInter_wFamily h h₀ Z hZ.1 hZn (Z ∩ W) hPfin hPpts Set.inter_subset_left
      hPne (j := ιT Z W) (fun W₂ hW₂ => by
        obtain ⟨hl, he⟩ := hW₂
        have he' : Z ∩ W₂ = Z ∩ W := he
        obtain ⟨g, hg⟩ := (key W₂ hl he').2 (mr W₂ hl he')
        exact ⟨g ≫ TransvProofs.interSnd Z W₂, by
          rw [Category.assoc, TransvProofs.interSnd_comp]; exact hg⟩)
    exact TransvProofs.isReduced_of_factor (ιT Z W) (Z ∩ W) hPcl (LP.range_ιT hZ.1 hW.1) g hg
  · intro hred W₂ hl he
    haveI := hred
    refine (key W₂ hl he).1 ?_
    obtain ⟨l, hl'⟩ := TransvProofs.exists_lift_of_reduced (ιT Z W₂) (ιT Z W) (by
      rw [LP.range_ιT hZ.1 hW.1, LP.range_ιT hZ.1 (hl.1), he])
    exact ⟨l, hl'⟩

/-- The curve-versus-Cartier-divisor equivalence at nonsingular points: the intersection of a curve
`C` with an effective Cartier divisor `H` is reduced iff it is transversal, i.e. the local
`Tor`/length is `1`: for every `x ∈ C ∩ H` the ideals satisfy `𝔪_x = I_C + I_H + 𝔪_x²` in
`𝒪_{X,x}` (difficulty: medium, [Fulton Ex. 8.2]).  Stated here as: `C ∩ H` reduced iff each
local ring of `C ∩ H` is a field. -/
def TransversalAt (C : Set X) (H : CodimOne X) : Prop :=
  ∀ x : interSch C (PD H), IsField ((interSch C (PD H)).presheaf.stalk x)

/-- A prime divisor of an `n`-dimensional `NPVar` has dimension `n - 1` (difficulty: easy–medium;
dimension = transcendence degree, `Basic/Dimension.lean`). -/
theorem topologicalKrullDim_PD {n r : ℕ} (h : Hr X k f n r) (H : CodimOne X) :
    topologicalKrullDim (PD H) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
  haveI := h.np.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom h.np.proj
  exact TransvProofs.dim_closure_of_coheight_one (f := f) h.dim H.2

/-- An ample prime divisor meets every closed irreducible curve not contained in it in a finite
nonempty set, i.e. `dim (C ∩ H) = 0` (difficulty: medium; the complement of `H` is affine
(`IsAmpleDiv`) and a proper curve is not affine). -/
theorem dim_inter_primeDiv_curve {n r : ℕ} (h : Hr X k f n r) (H : CodimOne X) (hH : saOf X H H)
    (C : Set X) (hC : IsClosed C ∧ IsIrreducible C) (hCd : topologicalKrullDim C = 1)
    (hCH : ¬ C ⊆ PD H) : topologicalKrullDim (C ∩ PD H : Set X) = (0 : ℕ) := by
  haveI := h.np.isProper
  haveI := h.np.irreducible
  obtain ⟨L, instL, hL, hQL⟩ := exists_ample_inQL h.np hH
  obtain ⟨a, ha, s, hs⟩ := hQL
  have hM : Stacks.Ample.IsAmple X (tensorPowModule X L (a : ℤ)) :=
    Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple L a ha hL
  have hCdim : (1 : WithBot ℕ∞) ≤ topologicalKrullDim C := by rw [hCd]
  have hne : (C ∩ PD H : Set X).Nonempty := by
    have := Gen.section_meets f (tensorPowModule X L (a : ℤ)) hM s C hC.1 hC.2 hCdim
    rw [hs] at this
    obtain ⟨x, hx1, hx2⟩ := this
    exact ⟨x, hx2, hx1⟩
  refine le_antisymm ?_ ?_
  · haveI : IrreducibleSpace C := Subtype.irreducibleSpace hC.2
    have hDc : IsClosed (Subtype.val ⁻¹' PD H : Set C) :=
      (isClosed_closure).preimage continuous_subtype_val
    have hDne : (Subtype.val ⁻¹' PD H : Set C) ≠ Set.univ := by
      intro h0
      exact hCH fun x hx => by
        have : (⟨x, hx⟩ : C) ∈ (Subtype.val ⁻¹' PD H : Set C) := h0 ▸ Set.mem_univ _
        exact this
    have h1 := Gen.topologicalKrullDim_le_zero_of_ssubset _ hDc hDne (by rw [hCd])
    let g : (C ∩ PD H : Set X) → (Subtype.val ⁻¹' PD H : Set C) :=
      fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
    have hg : Topology.IsInducing g := by
      refine Topology.IsInducing.of_comp (f := g) (g := fun y => (y.1.1 : X)) ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · exact Topology.IsInducing.subtypeVal
    exact (hg.topologicalKrullDim_le).trans (by simpa using h1)
  · obtain ⟨x, hx⟩ := hne
    haveI : Nonempty (TopologicalSpace.IrreducibleCloseds (C ∩ PD H : Set X)) :=
      ⟨⟨closure {(⟨x, hx⟩ : (C ∩ PD H : Set X))}, isIrreducible_singleton.closure,
        isClosed_closure⟩⟩
    have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (C ∩ PD H : Set X) :=
      Order.krullDim_nonneg_iff.mpr this
    simpa using h0

/-- **T-8.8.5** (Query 3: transversality of `C ∩ H`; difficulty: easy from `minRestrictive_iff_reduced`).
`n > 1 + r`, `H` an ample irreducible divisor, `C` an irreducible geometrically connected curve not
contained in `H` with `C ∩ H ⊂ X^ns`: the topological predicate `Q3` holds iff `C ∩ H` is reduced
(equivalently `TransversalAt C H`, all intersection points transversal). -/
theorem q3_iff_reduced {n r : ℕ} [CharZero k] (h : Hr X k f n r) (H : CodimOne X)
    (hH : saOf X H H) (C : Set X) (hC : IsClosed C ∧ IsIrreducible C)
    (hCd : topologicalKrullDim C = 1) (hCc : GeomConn f C) (hCH : ¬ C ⊆ PD H)
    (hns : ∀ x ∈ C ∩ PD H, x ∈ nonsingularLocus X) :
    Q3 (saOf X) n r C H ↔ IsReduced (interSch C (PD H)) := by
  have hr1 : 1 ≤ r := by rcases h.adm with h | ⟨h, _⟩ <;> omega
  have hn2 : n - (n - 1) = 1 := by have := h.lt; omega
  have hdimH := topologicalKrullDim_PD h H
  have hPD : IsClosed (PD H) ∧ IsIrreducible (PD H) :=
    ⟨isClosed_closure, isIrreducible_singleton.closure⟩
  have hWc : GeomConn f (PD H) :=
    lisci_geomConnected h (r' := n - 1) (by have := h.lt; omega) H (PD H)
      ⟨hPD.1, hPD.2, hdimH, fun _ => H, fun _ => hH, by
        haveI : Nonempty (Fin (n - (n - 1))) := ⟨⟨0, by omega⟩⟩
        exact (Set.iInter_const _).symm⟩
  refine minRestrictive_iff_reduced h hH C (PD H) hC hPD hCc hWc ?_ ?_ ?_ ?_ ?_
  · rw [hCd]
  · rw [hCd]
    have := h.lt
    exact_mod_cast (by omega : 1 + r < n)
  · rw [hdimH]; have := h.lt; exact_mod_cast (by omega : 2 ≤ n - 1)
  · rw [hdimH]; have := h.lt; exact_mod_cast (by omega : r ≤ n - 1)
  · exact dim_inter_primeDiv_curve h H hH C hC hCd hCH

end Link

end KLOS

end
