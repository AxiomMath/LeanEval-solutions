module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Wire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.KerK
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Trace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.Union
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGen

set_option maxSynthPendingDepth 3

/-!
# Lifts with prescribed traces on `T₁` and `T₂` (book 8.8.2, Cases A and B, geometry)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.SLE

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

open KLOS.Link.Lift in
/-- **Gluing on the scheme-theoretic union `T₁ ∪ T₂`.**  There is a closed subscheme `U ⊂ X` with
ideal `ker ιT₁ ⊓ ker ιT₂`, containing `T₁`, `T₂` and with `range ι = T₁ ∪ T₂`, such that for every
global section `t` of `L^m` not vanishing on `T` and every `ν ∈ N`, the pair
`(ν · t|_{T₁}, t|_{T₂})` (compatible on `T₁ ∩ T₂` since `ν ↦ 1`) glues to a nowhere vanishing
section `τ` along `ι`.  From `exists_glue_closed`. -/
theorem exists_union_glue (L : X.Modules) [IsInvertibleModule X L] (Z W₁ W₂ : Set X)
    (hZ : IsClosed Z) (hW₁ : IsClosed W₁) (hW₂ : IsClosed W₂) :
    ∃ (U : Scheme.{u}) (ι : U ⟶ X) (_ : IsClosedImmersion ι) (j₁ : interSch Z W₁ ⟶ U)
      (j₂ : interSch Z W₂ ⟶ U) (e₁ : j₁ ≫ ι = ιT Z W₁) (e₂ : j₂ ≫ ι = ιT Z W₂),
      Set.range ι = Set.range (ιT Z W₁) ∪ Set.range (ιT Z W₂) ∧
      ∀ (m : ℕ) (t : Γ(tensorPowModule X L (m : ℤ), ⊤)) (ν : Γ(interSch Z W₁, ⊤)ˣ),
        ν ∈ kerUnits Z W₁ W₂ →
        Disjoint (LP.zeroSet L t) (Z ∩ W₁ ∪ Z ∩ W₂) →
        ∃ τ : SecAlong ι L m, Stacks.Ample.nonvanishingLocus _ τ = Set.univ ∧
          (congrArg (fun ι => SecAlong ι L m) e₁).mp (resAlong ι j₁ L m τ) =
            ((ν : Γ(interSch Z W₁, ⊤)) • pullbackGlobalSections (ιT Z W₁) _ t) ∧
          (congrArg (fun ι => SecAlong ι L m) e₂).mp (resAlong ι j₂ L m τ) =
            pullbackGlobalSections (ιT Z W₂) _ t := by
  obtain ⟨U, ι, hι, j₁, j₂, e₁, e₂, hrange, hglue⟩ :=
    exists_glue_closed (X := X) L (ιT Z W₁) (ιT Z W₂)
  refine ⟨U, ι, hι, j₁, j₂, e₁, e₂, hrange, ?_⟩
  intro m t ν hν hdisj
  have hνker : (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)).appTop.hom (ν : Γ(interSch Z W₁, ⊤)) =
      1 := congrArg Units.val (MonoidHom.mem_ker.1 hν)
  have hag : resAlong (ιT Z W₁) (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)) L m
      ((ν : Γ(interSch Z W₁, ⊤)) • pullbackGlobalSections (ιT Z W₁) _ t) =
      (congrArg (fun ι => SecAlong ι L m) Limits.pullback.condition.symm).mp
        (resAlong (ιT Z W₂) (Limits.pullback.snd (ιT Z W₁) (ιT Z W₂)) L m
          (pullbackGlobalSections (ιT Z W₂) _ t)) := by
    rw [LP.resAlong_unit_smul, hνker, one_smul, resAlong_pullbackGlobalSections]
    exact (cast_pullbackGlobalSections Limits.pullback.condition.symm L m t).symm
  obtain ⟨τ, hτ1, hτ2⟩ := hglue m _ _ hag
  refine ⟨τ, ?_, hτ1, hτ2⟩
  have hT1 : Disjoint (LP.zeroSet L t) (Z ∩ W₁) := hdisj.mono_right Set.subset_union_left
  have hT2 : Disjoint (LP.zeroSet L t) (Z ∩ W₂) := hdisj.mono_right Set.subset_union_right
  have hnv1 : nonvanishingLocus _ (resAlong ι j₁ L m τ) = Set.univ := by
    have h1 := LP.nonvanishingLocus_cast e₁ L (resAlong ι j₁ L m τ)
    rw [hτ1, LP.nv_smul_unit] at h1
    rw [← h1]
    exact LP.nv_resT_eq_univ hZ hW₁ t hT1
  have hnv2 : nonvanishingLocus _ (resAlong ι j₂ L m τ) = Set.univ := by
    have h1 := LP.nonvanishingLocus_cast e₂ L (resAlong ι j₂ L m τ)
    rw [hτ2] at h1
    rw [← h1]
    exact LP.nv_resT_eq_univ hZ hW₂ t hT2
  rw [nv_resAlong] at hnv1 hnv2
  ext u
  simp only [Set.mem_univ, iff_true]
  have hu : ι.base u ∈ Set.range (ιT Z W₁) ∪ Set.range (ιT Z W₂) := hrange ▸ ⟨u, rfl⟩
  rcases hu with ⟨a, ha⟩ | ⟨b, hb⟩
  · have : u = j₁.base a := ι.isClosedEmbedding.injective (by
      rw [← ha, ← e₁]; rfl)
    subst this
    exact (Set.eq_univ_iff_forall.1 hnv1) a
  · have : u = j₂.base b := ι.isClosedEmbedding.injective (by
      rw [← hb, ← e₂]; rfl)
    subst this
    exact (Set.eq_univ_iff_forall.1 hnv2) b

theorem isFinite_of_closed_range [IsProper f] {U : Scheme.{u}} (ι : U ⟶ X) [IsClosedImmersion ι]
    (hdim : topologicalKrullDim (Set.range ι) = (0 : ℕ)) : IsFinite (ι ≫ f) := by
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian ι
  have hA : IsLocallyArtinian U := by
    apply IsLocallyArtinian.of_topologicalKrullDim_le_zero
    have e := ι.isClosedEmbedding.isEmbedding.toHomeomorph
    rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph, hdim]
    simp
  have : IsProper (ι ≫ f) := inferInstance
  have : LocallyQuasiFinite (ι ≫ f) := by
    rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
    intro x
    exact DiscreteTopology.isDiscrete
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- **Lift with two prescribed traces** (book 8.8.2, "glue `σ₂` with `σ_W` on `T₁ ∪ T₂` and lift").
`s₀ ∈ Γ(X, L^a)` does not vanish on `T = Z ∩ W₁ = Z ∩ W₂` (equal supports) and
`ν ∈ N = ker(Γ(T₁)ˣ → Γ(T₁ ∩ T₂)ˣ)`.  Then for a suitable power `t = s₀^j` there is a section `p` of
the same degree, with zero set a prime divisor `H_W` avoiding `S ∪ Σ(W₁) ∪ Σ(W₂) ∪ T`,
`W₁ ∩ H_W` and `W₂ ∩ H_W` irreducible, such that `p|_{T₁} = ν · t|_{T₁}` and `p|_{T₂} = t|_{T₂}`.
From `exists_union_glue`, `exists_goodLift` (`W₂` of dimension `≥ 2`) or `exists_goodLift_curve_gen`
(`W₂` a curve, `k` Hilbertian by `Hr`). -/
theorem exists_wLift {n r : ℕ} [CharZero k] (h : Hr X k f n r) (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L) (Z W₁ W₂ : Set X)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hW₁ : IsClosed W₁ ∧ IsIrreducible W₁)
    (hW₂ : IsClosed W₂ ∧ IsIrreducible W₂)
    (hW₁d : (2 : WithBot ℕ∞) ≤ topologicalKrullDim W₁)
    (hW₂r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₂)
    (h₁ : topologicalKrullDim (Z ∩ W₁ : Set X) = (0 : ℕ))
    (h₂ : topologicalKrullDim (Z ∩ W₂ : Set X) = (0 : ℕ)) (hsupp : Z ∩ W₁ = Z ∩ W₂)
    (S : Set X) (hS : S.Finite) {a : ℕ} (ha : 0 < a)
    (s₀ : Γ(tensorPowModule X L (a : ℤ), ⊤)) (hs₀ : Disjoint (LP.zeroSet L s₀) (Z ∩ W₁))
    (ν : Γ(interSch Z W₁, ⊤)ˣ) (hν : ν ∈ kerUnits Z W₁ W₂) :
    ∃ (j d : ℕ) (t p : Γ(tensorPowModule X L (d : ℤ), ⊤)) (HW : CodimOne X),
      LP.IsPow L s₀ j t ∧ LP.RatioT L Z W₁ t p ν ∧ LP.RatioT L Z W₂ t p 1 ∧
      LP.zeroSet L p = PD HW ∧
      Disjoint (PD HW) (S ∪ LP.SigmaX W₁ ∪ LP.SigmaX W₂ ∪ (Z ∩ W₁)) ∧
      IsIrreducible (W₁ ∩ PD HW) ∧ IsIrreducible (W₂ ∩ PD HW) := by
  classical
  haveI : IsProper f := h.np.isProper
  obtain ⟨U, ι, hι, j₁, j₂, e₁, e₂, hrange, hglue⟩ := exists_union_glue (X := X) L Z W₁ W₂ hZ.1 hW₁.1 hW₂.1
  haveI := hι
  have hrU : Set.range ι = Z ∩ W₁ := by
    rw [hrange, LP.range_ιT hZ.1 hW₁.1, LP.range_ιT hZ.1 hW₂.1, ← hsupp, Set.union_self]
  haveI : IsFinite (ι ≫ f) := isFinite_of_closed_range ι (by rw [hrU]; exact h₁)
  have hSb : (S ∪ LP.SigmaX W₁ ∪ LP.SigmaX W₂).Finite :=
    (hS.union (LP.sigmaX_finite (f := f) W₁)).union (LP.sigmaX_finite (f := f) W₂)
  set S₁ : Set X := (S ∪ LP.SigmaX W₁ ∪ LP.SigmaX W₂) \ (Z ∩ W₁) with hS₁def
  have hS₁ : S₁.Finite := hSb.diff
  have hdisj : Disjoint S₁ (Set.range ι) := by
    rw [hrU, Set.disjoint_left]; exact fun p hp => hp.2
  have hWs1 : ∀ W ∈ ({W₁} : Set (Set X)), IsClosed W ∧ IsIrreducible W ∧
      (2 : WithBot ℕ∞) ≤ topologicalKrullDim W := by
    intro W hW; rw [Set.mem_singleton_iff] at hW; subst hW; exact ⟨hW₁.1, hW₁.2, hW₁d⟩
  -- a good lift of every nowhere vanishing section in large degree
  have hgood : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ τ : SecAlong ι L m,
      Stacks.Ample.nonvanishingLocus _ τ = Set.univ →
      ∃ (H : CodimOne X) (s : Γ(tensorPowModule X L (m : ℤ), ⊤)),
        pullbackGlobalSections ι _ s = τ ∧ (Stacks.Ample.nonvanishingLocus _ s)ᶜ = PD H ∧
        Disjoint (PD H) S₁ ∧ IsIrreducible (W₁ ∩ PD H) ∧ IsIrreducible (W₂ ∩ PD H) := by
    rcases LP.wDim_of_hr h hW₂r with h2 | ⟨hdim1, hk⟩
    · obtain ⟨m₀, hm₀⟩ := exists_goodLift h L hL S₁ hS₁ ι hdisj {W₁, W₂}
        ((Set.finite_singleton _).insert _) (by
          intro W hW
          rcases hW with rfl | hW
          · exact ⟨hW₁.1, hW₁.2, hW₁d⟩
          · rw [Set.mem_singleton_iff] at hW; subst hW; exact ⟨hW₂.1, hW₂.2, h2⟩)
      refine ⟨m₀, fun m hm τ hτ => ?_⟩
      obtain ⟨H, s, h1, h2, h3, h4⟩ := hm₀ m hm τ hτ
      exact ⟨H, s, h1, h2, h3, h4 W₁ (by simp), h4 W₂ (by simp)⟩
    · obtain ⟨m₀, hm₀⟩ := exists_goodLift_curve_gen h hk L hL S₁ hS₁ W₂ hW₂ hdim1 ι hdisj
        {W₁} (Set.finite_singleton _) hWs1
      refine ⟨m₀, fun m hm τ hτ => ?_⟩
      obtain ⟨H, s, ⟨h1, h2, h3, h4⟩, h5⟩ := hm₀ m hm τ hτ
      exact ⟨H, s, h1, h2, h3, h4 W₁ (Set.mem_singleton _), h5⟩
  obtain ⟨m₀, hm₀⟩ := hgood
  obtain ⟨d, t, ht⟩ := LP.exists_isPow s₀ (m₀ + 1) (by omega)
  have hd : m₀ ≤ d := by rw [ht.degree_eq]; nlinarith
  have hzt : LP.zeroSet L t = LP.zeroSet L s₀ := ht.zeroSet_eq
  have htT : Disjoint (LP.zeroSet L t) (Z ∩ W₁ ∪ Z ∩ W₂) := by
    rw [hzt, ← hsupp, Set.union_self]; exact hs₀
  obtain ⟨τ, hτnv, hτ1, hτ2⟩ := hglue d t ν hν htT
  obtain ⟨H, s, hs1, hs2, hs3, hirr1, hirr2⟩ := hm₀ d hd τ hτnv
  have hsT : Disjoint (PD H) (Z ∩ W₁) := by
    rw [← hrU, Set.disjoint_left]
    rintro x hxH ⟨y, rfl⟩
    have hy : y ∈ Stacks.Ample.nonvanishingLocus _ τ := by rw [hτnv]; trivial
    rw [← hs1, ← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
      at hy
    rw [← hs2] at hxH
    exact hxH hy
  have hpbg : ∀ {V : Scheme.{u}} (j : V ⟶ U) (ιV : V ⟶ X) (e : j ≫ ι = ιV),
      pullbackGlobalSections ιV _ s =
        (congrArg (fun ι => SecAlong ι L d) e).mp (resAlong ι j L d τ) := by
    intro V j ιV e
    rw [← hs1, Lift.resAlong_pullbackGlobalSections, Lift.cast_pullbackGlobalSections e]
  refine ⟨m₀ + 1, d, t, s, H, ht, ?_, ?_, hs2, ?_, hirr1, hirr2⟩
  · unfold LP.RatioT LP.resT
    rw [hpbg j₁ _ e₁, hτ1]
  · unfold LP.RatioT LP.resT
    rw [hpbg j₂ _ e₂, hτ2]; simp
  · rw [Set.disjoint_left]
    intro x hxH hx
    by_cases hxT : x ∈ Z ∩ W₁
    · exact Set.disjoint_left.1 hsT hxH hxT
    · rcases hx with hx | hx
      · exact Set.disjoint_left.1 hs3 hxH ⟨hx, hxT⟩
      · exact hxT hx

end KLOS.Link.SLE

end
