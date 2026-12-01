module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Wire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.TransvProofs.MinRestrictive

set_option maxSynthPendingDepth 3

/-!
# P-8.8.2, direction `(1) ⇒ (2)` (`Z ∩ W₁ ⊂ Z ∩ W₂` ⇒ linking on `W₂` determines linking on `W₁`)

Only `T₁ ⊂ W₂` is used.  Take `S = (Z ∩ W₁) ∪ (Z ∩ W₂) ∪ {closed points of closure y : y ∈ Σ(W₂)}`.
Given `HZ, HW` avoiding `S` with `W₂ ∩ H_W` irreducible and linked on `Z ∪ W₂` by a global
section `t'` of `L^{a'}` (`IsLinkedL`), compare `t'^b` and `t^{a'}` (`t` cuts out `H_W`) on `W₂`
by `ratio_single_orbit` (with the pair `(Z, W₁)` and `Y = W₂`, `g : T₁ → W₂`); the unit lies in
`k^×` (`W₂` geometrically connected) hence comes from `W₁`, so `(R^Z ∩ R^{W₁})(T₁)` is nonempty.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.SLE

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

/-- A unit of `Γ(W₂)` (a field equal to `k`) pulled back to `T` is the pullback of a unit of
`Γ(W₁)`. -/
theorem unit_transfer {W₁ W₂ : Set X} (hW₁c : GeomConn f W₁) (hW₂c : GeomConn f W₂)
    {T : Scheme.{u}} (ι : T ⟶ X) (g₁ : T ⟶ redSub W₁) (g₂ : T ⟶ redSub W₂)
    (e₁ : g₁ ≫ redSubι W₁ = ι) (e₂ : g₂ ≫ redSubι W₂ = ι) (v : Γ(redSub W₂, ⊤)ˣ) :
    ∃ w : Γ(redSub W₁, ⊤)ˣ, g₁.appTop.hom (w : Γ(redSub W₁, ⊤)) = g₂.appTop.hom (v : Γ(redSub W₂, ⊤)) := by
  letI algW₁ := gammaAlg (redSubι W₁ ≫ f)
  letI algW₂ := gammaAlg (redSubι W₂ ≫ f)
  obtain ⟨c, hc⟩ := hW₂c.2 (v : Γ(redSub W₂, ⊤))
  haveI : Nontrivial Γ(redSub W₂, ⊤) := hW₂c.1.nontrivial
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact v.ne_zero hc.symm
  refine ⟨Units.map (algebraMap k Γ(redSub W₁, ⊤)).toMonoidHom (Units.mk0 c hc0), ?_⟩
  have h1 := LP.appTop_algebraMap g₁ (redSubι W₁ ≫ f) (ι ≫ f) (by rw [← Category.assoc, e₁]) c
  have h2 := LP.appTop_algebraMap g₂ (redSubι W₂ ≫ f) (ι ≫ f) (by rw [← Category.assoc, e₂]) c
  rw [← hc]
  change g₁.appTop.hom (algebraMap k Γ(redSub W₁, ⊤) c) = g₂.appTop.hom (algebraMap k Γ(redSub W₂, ⊤) c)
  rw [h1, h2]

theorem exists_closedPt_in_closure [IsProper f] (y : X) : ∃ c : X, IsClosed ({c} : Set X) ∧ c ∈ closure {y} := by
  haveI : CompactSpace X := LP.compactSpace_of_isProper (f := f)
  obtain ⟨c, hc, hcl⟩ := (isClosed_closure (s := ({y} : Set X))).exists_closed_singleton
    ⟨y, subset_closure rfl⟩
  exact ⟨c, hcl, hc⟩

/-- **P-8.8.2 `(1) ⇒ (2)`**. -/
theorem linkingDetermines_of_schemeLE {n r : ℕ} [CharZero k] (h : Hr X k f n r)
    {H₀ : CodimOne X} (h₀ : saOf X H₀ H₀) (Z W₁ W₂ : Set X)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hW₁ : IsClosed W₁ ∧ IsIrreducible W₁)
    (hW₂ : IsClosed W₂ ∧ IsIrreducible W₂) (hZc : GeomConn f Z) (hW₁c : GeomConn f W₁)
    (hW₂c : GeomConn f W₂) (hZd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z)
    (hW₁d : (2 : WithBot ℕ∞) ≤ topologicalKrullDim W₁) (hW₁r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₁)
    (hW₂r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₂)
    (h₁ : topologicalKrullDim (Z ∩ W₁ : Set X) = (0 : ℕ))
    (h₂ : topologicalKrullDim (Z ∩ W₂ : Set X) = (0 : ℕ)) :
    SchemeLE (ιT Z W₁) (ιT Z W₂) → LinkingDetermines (saOf X) H₀ Z W₁ W₂ := by
  rintro ⟨g, hg⟩
  haveI : IsProper f := h.np.isProper
  haveI : IsNoetherian X := isNoetherian_of_isProjectiveHom h.np.proj
  obtain ⟨L, hLi, hL, hH₀⟩ := exists_ample_inQL h.np h₀
  haveI := hLi
  have hcl1 : IsClosed (Z ∩ W₁) := hZ.1.inter hW₁.1
  have hcl2 : IsClosed (Z ∩ W₂) := hZ.1.inter hW₂.1
  obtain ⟨hf1, hc1⟩ := TransvProofs.finite_closed_of_dim_zero hcl1 h₁
  obtain ⟨hf2, hc2⟩ := TransvProofs.finite_closed_of_dim_zero hcl2 h₂
  classical
  let cp : X → X := fun y =>
    if hy : ∃ c : X, IsClosed ({c} : Set X) ∧ c ∈ closure {y} then hy.choose else y
  have hcp : ∀ y, IsClosed ({cp y} : Set X) ∧ cp y ∈ closure {y} := fun y => by
    have hy := exists_closedPt_in_closure (f := f) y
    simp only [cp, dif_pos hy]
    exact hy.choose_spec
  refine ⟨(Z ∩ W₁) ∪ (Z ∩ W₂) ∪ cp '' LP.SigmaX W₂,
    (hf1.union hf2).union ((LP.sigmaX_finite (f := f) W₂).image _), ?_, ?_⟩
  · rintro s ((hs | hs) | ⟨y, -, rfl⟩)
    · exact hc1 s hs
    · exact hc2 s hs
    · exact (hcp y).1
  intro HZ HW hHZ hHW hdZ hdW hirr hlink
  have hInZ : InQL L HZ := (sa_iff_inQL h.np L hL hH₀ HZ).1 hHZ
  have hInW : InQL L HW := (sa_iff_inQL h.np L hL hH₀ HW).1 hHW
  have hdZ1 : Disjoint (PD HZ) (Z ∩ W₁) := hdZ.mono_right
    (Set.subset_union_left.trans Set.subset_union_left)
  have hdW1 : Disjoint (PD HW) (Z ∩ W₁) := hdW.mono_right
    (Set.subset_union_left.trans Set.subset_union_left)
  have hdSig : Disjoint (PD HW) (LP.SigmaX W₂) := by
    rw [Set.disjoint_left]
    intro y hyP hyS
    have : cp y ∈ PD HW := (isClosed_closure.closure_subset_iff.2 (Set.singleton_subset_iff.2 hyP))
      (hcp y).2
    exact Set.disjoint_left.1 hdW this (Or.inr ⟨y, hyS, rfl⟩)
  -- linking on `Z ∪ W₂` by a global section
  obtain ⟨H, ⟨a', ha', t', ht'⟩, hHZ', hHW'⟩ :=
    (isLinked_iff_isLinkedL h.np L hL hH₀ Z W₂ HZ HW hInZ hInW).1 hlink
  obtain ⟨b, hb, t, ht⟩ := id hInW
  obtain ⟨d1, p1, hp1⟩ := LP.exists_isPow t' b hb
  obtain ⟨d2, p2, hp2⟩ := LP.exists_isPow t a' ha'
  have e12 : d1 = d2 := by rw [hp1.degree_eq, hp2.degree_eq]; exact Nat.mul_comm _ _
  subst e12
  have z1 : LP.zeroSet L p1 = PD H := by rw [hp1.zeroSet_eq]; exact ht'
  have z2 : LP.zeroSet L p2 = PD HW := by rw [hp2.zeroSet_eq]; exact ht
  have hd0 : 0 < d1 := by rw [hp1.degree_eq]; exact Nat.mul_pos ha' hb
  have hqZ : LP.zeroSet L p1 ∩ Z = PD HZ ∩ Z := by rw [z1]; exact hHZ'
  have hqW : LP.zeroSet L p2 ∩ W₁ = PD HW ∩ W₁ := by rw [z2]
  have hqW2 : LP.zeroSet L p2 ∩ W₂ = PD HW ∩ W₂ := by rw [z2]
  have hpW2 : LP.zeroSet L p1 ∩ W₂ = PD HW ∩ W₂ := by rw [z1]; exact hHW'
  let gT : interSch Z W₁ ⟶ redSub W₂ := g ≫ LP.sndI Z W₂
  have egT : gT ≫ redSubι W₂ = ιT Z W₁ := by
    rw [Category.assoc]
    exact (congrArg (g ≫ ·) (snd_comp_eq Z W₂)).trans hg
  have hHY : Disjoint (PD HW) (LP.SigmaX W₂ ∪ (Z ∩ W₁)) :=
    Set.disjoint_union_right.2 ⟨hdSig, hdW1⟩
  obtain ⟨v, hv⟩ := LP.ratio_single_orbit L Z W₁ h hL hZ hW₁ h₁ W₂ hW₂ gT egT HW hirr hHY d1 p2 p1
    hqW2 hpW2
  obtain ⟨w, hw⟩ := unit_transfer hW₁c hW₂c (ιT Z W₁) (LP.sndI Z W₁) gT (snd_comp_eq Z W₁) egT v
  have hmemZ := LP.mem_RZ_of_unit_smul L Z W₁ hZ.1 d1 hd0 p1 HZ hqZ 1
  have hmemW := LP.mem_RW_of_unit_smul L Z W₁ hW₁.1 d1 hd0 p2 HW hqW w
  have hwv : LP.unitsMap Z W₁ (LP.sndI Z W₁) w = LP.unitsMap Z W₁ gT v := Units.ext hw
  have hne : (RZ L Z W₁ HZ ∩ RW L Z W₁ HW).Nonempty := by
    refine ⟨⟨d1, LP.resT L Z W₁ p1⟩, ?_, ?_⟩
    · have := hmemZ
      simpa using this
    · rw [hwv] at hmemW
      unfold LP.RatioT at hv
      rw [hv]
      exact hmemW
  have hlk := (isLinkedL_iff_sections h L hL Z W₁ hZ hW₁ h₁ HZ HW hInZ hInW hdZ1 hdW1).2 hne
  exact (isLinked_iff_isLinkedL h.np L hL hH₀ Z W₁ HZ HW hInZ hInW).2 hlk

end KLOS.Link.SLE

end
