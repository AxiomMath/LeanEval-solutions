module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Wire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.KerScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.Contra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.AlgSel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.NilTorsion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianBasic

set_option maxSynthPendingDepth 3

/-!
# P-8.8.2, direction `(2) ⇒ (1)` (contrapositive)

If `T₁ ⊄ T₂` then linking on `W₂` does not determine linking on `W₁`.  Let
`N = ker(Γ(T₁)ˣ → Γ(T₁ ×_X T₂)ˣ)` (`T₁ ×_X T₂ = T₁ ∩ T₂`).

* `kerUnits_dichotomy` (algebra, 10.4.2 / `finiteRank_coker_iff`-type): `T₁ ⊄ T₂` implies
  Case A: `N` has infinite ℚ-rank; or Case B: `k` is a number field and `N ≠ 1` consists of
  unipotent units (`N ≤ nilUnits`).
* `notDetermines_of_caseA`, `notDetermines_of_caseB` (geometry: 8.6.2, 7.5.15, 8.3.10, 8.7.2).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.SLE

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

/-- **Algebra of `N`** (book 10.4.2, 10.4.6–7): if `T₁ ⊄ T₂` (as closed subschemes of `X`; `T_i`
finite over `k`, char 0) then either `N` has infinite ℚ-rank, or `k` is a number field and
`N` is a nontrivial group of unipotent units. -/
theorem kerUnits_dichotomy {n r : ℕ} [CharZero k] (h : Hr X k f n r)
    {H₀ : CodimOne X} (h₀ : saOf X H₀ H₀) (Z W₁ W₂ : Set X)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hW₁ : IsClosed W₁ ∧ IsIrreducible W₁)
    (hW₂ : IsClosed W₂ ∧ IsIrreducible W₂) (hZc : GeomConn f Z) (hW₁c : GeomConn f W₁)
    (hW₂c : GeomConn f W₂) (hZd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z)
    (hW₁d : (2 : WithBot ℕ∞) ≤ topologicalKrullDim W₁) (hW₁r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₁)
    (hW₂r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₂)
    (h₁ : topologicalKrullDim (Z ∩ W₁ : Set X) = (0 : ℕ))
    (h₂ : topologicalKrullDim (Z ∩ W₂ : Set X) = (0 : ℕ)) :
    ¬ SchemeLE (ιT Z W₁) (ιT Z W₂) →
      ¬ QRankFinite (kerUnits Z W₁ W₂) ∨
        (Module.Finite ℚ k ∧ kerUnits Z W₁ W₂ ≠ ⊥ ∧ kerUnits Z W₁ W₂ ≤ nilUnits Γ(interSch Z W₁, ⊤)) := by
  intro hn
  haveI : IsProper f := h.np.isProper
  haveI : IsFinite (ιT Z W₁ ≫ f) := LP.isFinite_interSch hZ.1 hW₁.1 h₁
  haveI : IsAffine (interSch Z W₁) := isAffine_of_isAffineHom (ιT Z W₁ ≫ f)
  letI algB := gammaAlg (ιT Z W₁ ≫ f)
  haveI : Module.Finite k Γ(interSch Z W₁, ⊤) :=
    LP.moduleFinite_gamma _ (Scheme.Hom.finite_appTop _)
  have hker : RingHom.ker (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)).appTop.hom ≠ ⊥ := by
    intro hbot
    exact hn (schemeLE_of_injective_appTop hZ.1 hW₁.1 hW₂.1
      ((RingHom.injective_iff_ker_eq_bot _).2 hbot))
  exact kerUnits_algebra (k := k) _ hker

/-- **Case A** (book 8.8.2): `rank_ℚ N = ∞` ⇒ linking on `W₂` does not determine linking on `W₁`
(lifts with prescribed non-torsion ratio in `N`; `exists_goodLift`, `exists_goodLift_curve`,
8.3.10, `isLinkedL_iff_sections`). -/
theorem notDetermines_of_caseA {n r : ℕ} [CharZero k] (h : Hr X k f n r)
    {H₀ : CodimOne X} (h₀ : saOf X H₀ H₀) (Z W₁ W₂ : Set X)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hW₁ : IsClosed W₁ ∧ IsIrreducible W₁)
    (hW₂ : IsClosed W₂ ∧ IsIrreducible W₂) (hZc : GeomConn f Z) (hW₁c : GeomConn f W₁)
    (hW₂c : GeomConn f W₂) (hZd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z)
    (hW₁d : (2 : WithBot ℕ∞) ≤ topologicalKrullDim W₁) (hW₁r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₁)
    (hW₂r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₂)
    (h₁ : topologicalKrullDim (Z ∩ W₁ : Set X) = (0 : ℕ))
    (h₂ : topologicalKrullDim (Z ∩ W₂ : Set X) = (0 : ℕ))
    (hsupp : Z ∩ W₁ = Z ∩ W₂) :
    ¬ SchemeLE (ιT Z W₁) (ιT Z W₂) → ¬ QRankFinite (kerUnits Z W₁ W₂) →
      ¬ LinkingDetermines (saOf X) H₀ Z W₁ W₂ := by
  intro hn hN hLD
  haveI : IsProper f := h.np.isProper
  obtain ⟨L, hLi, hL, hH₀⟩ := exists_ample_inQL h.np h₀
  haveI := hLi
  obtain ⟨S, hSfin, -, hlink⟩ := hLD
  have hT : (Z ∩ W₁).Finite := LP.finite_inter (f := f) hZ.1 hW₁.1 h₁
  have hS' : (S ∪ LP.SigmaX Z ∪ (Z ∩ W₁)).Finite :=
    (hSfin.union (LP.sigmaX_finite (f := f) Z)).union hT
  obtain ⟨HZ, hHZ, hdisj⟩ := exists_inQL_avoiding h L hL _ hS'
  have hHZsa : saOf X HZ H₀ := (sa_iff_inQL h.np L hL hH₀ HZ).2 hHZ
  obtain ⟨a, ha, s₀, hs₀⟩ := hHZ
  have hdSig : Disjoint (PD HZ) (LP.SigmaX Z ∪ (Z ∩ W₁)) :=
    Set.disjoint_union_right.2 ⟨hdisj.mono_right (Set.subset_union_right.trans
      Set.subset_union_left), hdisj.mono_right Set.subset_union_right⟩
  obtain ⟨Γz, hFG, hz⟩ := LP.zSide_group L Z W₁ h hL hZ hW₁ h₁ HZ hdSig
  have hne1 : Nonempty ((Limits.pullback (ιT Z W₁) (ιT Z W₂) : Scheme.{u})) :=
    nonempty_pullback hZ.1 hW₁.1 hW₂.1 hsupp (Lift.nonempty_inter_of_dim_zero h₁)
  have hNK := kerUnits_inf_K (f := f) hZc hne1
  obtain ⟨ν, hν, hνj⟩ := exists_n_not_pow_mem _ _ Γz hFG hNK hN
  exact false_of_choice h hL hH₀ Z W₁ W₂ hZ hW₁ hW₂ hW₁c hW₁d hW₂r h₁ h₂ hsupp S hSfin hlink
    HZ hHZsa hdisj ha s₀ hs₀ Γz hz ⟨ν, hν, hνj⟩

/-- **Case B** (book 8.8.2): `k` a number field, `N ≠ 1` unipotent ⇒ same conclusion (choose
`s_Z` with `Z ∩ H_Z` irreducible so that `R^Z_{T₂}` meets `N` trivially). -/
theorem notDetermines_of_caseB {n r : ℕ} [CharZero k] (h : Hr X k f n r)
    {H₀ : CodimOne X} (h₀ : saOf X H₀ H₀) (Z W₁ W₂ : Set X)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hW₁ : IsClosed W₁ ∧ IsIrreducible W₁)
    (hW₂ : IsClosed W₂ ∧ IsIrreducible W₂) (hZc : GeomConn f Z) (hW₁c : GeomConn f W₁)
    (hW₂c : GeomConn f W₂) (hZd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z)
    (hW₁d : (2 : WithBot ℕ∞) ≤ topologicalKrullDim W₁) (hW₁r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₁)
    (hW₂r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₂)
    (h₁ : topologicalKrullDim (Z ∩ W₁ : Set X) = (0 : ℕ))
    (h₂ : topologicalKrullDim (Z ∩ W₂ : Set X) = (0 : ℕ))
    (hsupp : Z ∩ W₁ = Z ∩ W₂) :
    ¬ SchemeLE (ιT Z W₁) (ιT Z W₂) → Module.Finite ℚ k → kerUnits Z W₁ W₂ ≠ ⊥ →
      kerUnits Z W₁ W₂ ≤ nilUnits Γ(interSch Z W₁, ⊤) →
      ¬ LinkingDetermines (saOf X) H₀ Z W₁ W₂ := by
  intro hn hk hne hnil hLD
  haveI : IsProper f := h.np.isProper
  have hilb : IsHilbertian k := IsHilbertian.of_finite isHilbertian_rat
  obtain ⟨L, hLi, hL, hH₀⟩ := exists_ample_inQL h.np h₀
  haveI := hLi
  obtain ⟨S, hSfin, -, hlink⟩ := hLD
  have hT : (Z ∩ W₁).Finite := LP.finite_inter (f := f) hZ.1 hW₁.1 h₁
  have hS' : (S ∪ LP.SigmaX Z ∪ (Z ∩ W₁)).Finite :=
    (hSfin.union (LP.sigmaX_finite (f := f) Z)).union hT
  obtain ⟨H', hH', hdH'⟩ := exists_inQL_avoiding h L hL _ hT
  obtain ⟨a, ha, s', hs'⟩ := hH'
  obtain ⟨N, d, t, s₁, hpow, hratio, HZ, hzero, hdisj, hirr⟩ :=
    LP.exists_lift_of_goodLift h L hL (exists_goodLift h L hL)
      (fun hk => exists_goodLift_curve h hk L hL) _ hS' Z W₁ hZ hW₁ h₁ Z hZ (LP.fstI Z W₁)
      (LP.fst_comp_eq Z W₁)
      (by
        rcases LP.two_le_or_eq_one hZd with h2 | h1
        · exact Or.inl h2
        · exact Or.inr ⟨h1, hilb⟩) ha s' (by unfold LP.zeroSet; rw [hs']; exact hdH') 1
  have hd0 : 0 < d := by rw [hpow.degree_eq]; exact Nat.mul_pos ha hpow.pos
  have hHZ : InQL L HZ := ⟨d, hd0, s₁, hzero⟩
  have hHZsa : saOf X HZ H₀ := (sa_iff_inQL h.np L hL hH₀ HZ).2 hHZ
  have hdSig : Disjoint (PD HZ) (LP.SigmaX Z ∪ (Z ∩ W₁)) :=
    Set.disjoint_union_right.2 ⟨hdisj.mono_right (Set.subset_union_right.trans
      Set.subset_union_left), hdisj.mono_right Set.subset_union_right⟩
  have hz : ∀ (m : ℕ) (s₁' s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)),
      LP.zeroSet L s₁' ∩ Z = PD HZ ∩ Z → LP.zeroSet L s₂ ∩ Z = PD HZ ∩ Z →
      ∃ u ∈ (LP.unitsMap Z W₁ (LP.fstI Z W₁)).range ⊔ ⊥, LP.RatioT L Z W₁ s₁' s₂ u := by
    intro m s₁' s₂ e₁ e₂
    obtain ⟨v, hv⟩ := LP.ratio_single_orbit L Z W₁ h hL hZ hW₁ h₁ Z hZ (LP.fstI Z W₁)
      (LP.fst_comp_eq Z W₁) HZ hirr hdSig m s₁' s₂ e₁ e₂
    exact ⟨_, Subgroup.mem_sup_left ⟨v, rfl⟩, hv⟩
  have hne1 : Nonempty ((Limits.pullback (ιT Z W₁) (ιT Z W₂) : Scheme.{u})) :=
    nonempty_pullback hZ.1 hW₁.1 hW₂.1 hsupp (Lift.nonempty_inter_of_dim_zero h₁)
  have hNK := kerUnits_inf_K (f := f) hZc hne1
  obtain ⟨ν, hν1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hne
  haveI : IsProper f := h.np.isProper
  haveI : IsFinite (ιT Z W₁ ≫ f) := LP.isFinite_interSch hZ.1 hW₁.1 h₁
  haveI : IsAffine (interSch Z W₁) := isAffine_of_isAffineHom (ιT Z W₁ ≫ f)
  letI algB := gammaAlg (ιT Z W₁ ≫ f)
  haveI : Module.Finite k Γ(interSch Z W₁, ⊤) :=
    LP.moduleFinite_gamma _ (Scheme.Hom.finite_appTop _)
  refine false_of_choice h hL hH₀ Z W₁ W₂ hZ hW₁ hW₂ hW₁c hW₁d hW₂r h₁ h₂ hsupp S hSfin hlink
    HZ hHZsa (hdisj) hd0 s₁ hzero ⊥ hz ⟨ν.1, ν.2, fun j hj hmem => ?_⟩
  rw [sup_bot_eq] at hmem
  have h1 : ν.1 ^ j ∈ kerUnits Z W₁ W₂ ⊓ (LP.unitsMap Z W₁ (LP.fstI Z W₁)).range :=
    ⟨Subgroup.pow_mem _ ν.2 j, hmem⟩
  rw [hNK, Subgroup.mem_bot] at h1
  exact hν1 (Subtype.ext (nilUnits_pow_eq_one (k := k) _ (hnil ν.2) j hj h1))

/-- **P-8.8.2 `(2) ⇒ (1)`**, wiring. -/
theorem schemeLE_of_linkingDetermines {n r : ℕ} [CharZero k] (h : Hr X k f n r)
    {H₀ : CodimOne X} (h₀ : saOf X H₀ H₀) (Z W₁ W₂ : Set X)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hW₁ : IsClosed W₁ ∧ IsIrreducible W₁)
    (hW₂ : IsClosed W₂ ∧ IsIrreducible W₂) (hZc : GeomConn f Z) (hW₁c : GeomConn f W₁)
    (hW₂c : GeomConn f W₂) (hZd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z)
    (hW₁d : (2 : WithBot ℕ∞) ≤ topologicalKrullDim W₁) (hW₁r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₁)
    (hW₂r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₂)
    (h₁ : topologicalKrullDim (Z ∩ W₁ : Set X) = (0 : ℕ))
    (h₂ : topologicalKrullDim (Z ∩ W₂ : Set X) = (0 : ℕ))
    (hsupp : Z ∩ W₁ = Z ∩ W₂) :
    LinkingDetermines (saOf X) H₀ Z W₁ W₂ → SchemeLE (ιT Z W₁) (ιT Z W₂) := by
  intro hLD
  by_contra hn
  rcases kerUnits_dichotomy h h₀ Z W₁ W₂ hZ hW₁ hW₂ hZc hW₁c hW₂c hZd hW₁d hW₁r hW₂r h₁ h₂ hn with hA | ⟨hk, hne, hnil⟩
  · exact notDetermines_of_caseA h h₀ Z W₁ W₂ hZ hW₁ hW₂ hZc hW₁c hW₂c hZd hW₁d hW₁r hW₂r h₁ h₂ hsupp hn hA hLD
  · exact notDetermines_of_caseB h h₀ Z W₁ W₂ hZ hW₁ hW₂ hZc hW₁c hW₂c hZd hW₁d hW₁r hW₂r h₁ h₂ hsupp hn hk hne hnil hLD

end KLOS.Link.SLE

end
