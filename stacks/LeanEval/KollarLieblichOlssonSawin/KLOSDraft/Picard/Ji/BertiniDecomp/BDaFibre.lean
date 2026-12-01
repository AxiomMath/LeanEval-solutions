module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Top
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.BDaTop
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.BDaExc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.PreimageClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Facts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphExistDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Top.Dim

set_option maxSynthPendingDepth 3

/-!
# Dimension of the fibres of a graph closure (helpers for `BertiniDecomp`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Topology

universe u

namespace KLOS.Ji.BDa

/-- Subspace form of the chain argument: if for every irreducible closed `W` of the subspace `Y`
the set `closure W ∩ Y` has dimension `≤ N`, then `dim Y ≤ N`. -/
theorem dim_le_of_closure_inter {α : Type*} [TopologicalSpace α] {Y : Set α} {N : ℕ}
    (h : ∀ W : IrreducibleCloseds Y,
      topologicalKrullDim (closure (Subtype.val '' (W : Set Y)) ∩ Y : Set α) ≤ (N : WithBot ℕ∞)) :
    topologicalKrullDim Y ≤ (N : WithBot ℕ∞) := by
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun l => ?_
  set T : Set α := closure (Subtype.val '' (l.last : Set Y)) with hT
  set S : Set Y := {v | (v : α) ∈ T} with hSdef
  have hS : (l.last : Set Y) ⊆ S := fun v hv => subset_closure ⟨v, hv, rfl⟩
  have h1 := Top.le_dim_of_chain (α := Y) l rfl hS
  have h2 : topologicalKrullDim S ≤ topologicalKrullDim (T ∩ Y : Set α) := by
    let g : S → (T ∩ Y : Set α) := fun v => ⟨v.1.1, v.2, v.1.2⟩
    have hg : Continuous g := by fun_prop
    refine Topology.IsInducing.topologicalKrullDim_le (f := g) ?_
    refine Topology.IsInducing.of_comp (g := Subtype.val) hg continuous_subtype_val ?_
    have : Topology.IsInducing
        ((Subtype.val : Y → α) ∘ (Subtype.val : S → Y)) :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    exact this
  exact h1.trans (h2.trans (h l.last))

theorem le_of_nat_add_le_nat_add {x y : WithBot ℕ∞} {e : ℕ}
    (h : (e : WithBot ℕ∞) + x ≤ (e : WithBot ℕ∞) + y) : x ≤ y := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe x =>
    induction y using WithBot.recBotCoe with
    | bot => simp at h
    | coe y =>
      induction x using ENat.recTopCoe with
      | top =>
        induction y using ENat.recTopCoe with
        | top => exact le_rfl
        | coe y =>
          exfalso
          have : ((e : ℕ∞) + ⊤ : ℕ∞) ≤ (e : ℕ∞) + (y : ℕ∞) := by exact_mod_cast h
          simp at this
      | coe x =>
        induction y using ENat.recTopCoe with
        | top => exact_mod_cast le_top
        | coe y =>
          have : e + x ≤ e + y := by exact_mod_cast h
          exact_mod_cast (by omega : x ≤ y)

theorem nat_le_of_succ_le_succ {a : WithBot ℕ∞} {n : ℕ}
    (h : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ a + 1) : (n : WithBot ℕ∞) ≤ a := by
  induction a using WithBot.recBotCoe with
  | bot => simp at h
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact le_top
    | coe a =>
      have : n + 1 ≤ a + 1 := by exact_mod_cast h
      exact_mod_cast (by omega : n ≤ a)

theorem exists_nat_of_add_one_le {a : WithBot ℕ∞} {n : ℕ} (hbot : a ≠ ⊥)
    (h : a + 1 ≤ (n : WithBot ℕ∞)) : ∃ d : ℕ, a = (d : WithBot ℕ∞) ∧ d + 1 ≤ n := by
  induction a using WithBot.recBotCoe with
  | bot => exact absurd rfl hbot
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) + 1 : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast h
      simp at this
    | coe d => exact ⟨d, rfl, by exact_mod_cast h⟩

theorem isIrreducible_of_image_inducing {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Topology.IsInducing f) {s : Set α} (h : IsIrreducible (f '' s)) :
    IsIrreducible s := by
  obtain ⟨⟨_, ⟨a, ha, rfl⟩⟩, hpre⟩ := h
  refine ⟨⟨a, ha⟩, ?_⟩
  intro u v hu hv ⟨a₁, ha₁, hau⟩ ⟨a₂, ha₂, hav⟩
  obtain ⟨u', hu', rfl⟩ := hf.isOpen_iff.1 hu
  obtain ⟨v', hv', rfl⟩ := hf.isOpen_iff.1 hv
  obtain ⟨_, ⟨c, hc, rfl⟩, hcu, hcv⟩ := hpre u' v' hu' hv' ⟨f a₁, ⟨a₁, ha₁, rfl⟩, hau⟩
    ⟨f a₂, ⟨a₂, ha₂, rfl⟩, hav⟩
  exact ⟨c, hc, hcu, hcv⟩

/-- Points of a fibre have closure of dimension `≤ dim closure {b} + 1` ⟹ the fibre has
dimension `≤ 1`. -/
theorem dim_fibre_le {S R : Scheme.{u}} {k : Type u} [Field k] (gS : S ⟶ Spec (.of k))
    (gR : R ⟶ Spec (.of k)) [LocallyOfFiniteType gS] [QuasiCompact gS]
    [LocallyOfFiniteType gR] [QuasiCompact gR] (q : S ⟶ R) (hq : q ≫ gR = gS) (b : R) {e : ℕ}
    (hDb : topologicalKrullDim (closure {b} : Set R) = (e : WithBot ℕ∞))
    (hpts : ∀ g ∈ q ⁻¹' {b}, topologicalKrullDim (closure {g} : Set S) ≤ ((e + 1 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim (q ⁻¹' {b} : Set S) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  refine dim_le_of_closure_inter fun W => ?_
  set T : Set S := closure (Subtype.val '' (W : Set (q ⁻¹' {b}))) with hT
  have hTirr : IsIrreducible T :=
    (W.isIrreducible.image _ continuous_subtype_val.continuousOn).closure
  have hTc : IsClosed T := isClosed_closure
  obtain ⟨w, hw⟩ := W.isIrreducible.nonempty
  have hwT : (w : S) ∈ T := subset_closure ⟨w, hw, rfl⟩
  set g := hTirr.genericPoint with hgdef
  have hg : closure ({g} : Set S) = T := by
    have := hTirr.isGenericPoint_genericPoint_closure
    rw [hTc.closure_eq] at this
    exact this
  have hcont : Continuous q := q.continuous
  -- closure of the image of T
  have himg : closure (q '' T) = closure {b} := by
    apply le_antisymm
    · refine closure_minimal ?_ isClosed_closure
      have : q '' T ⊆ closure (q '' (Subtype.val '' (W : Set (q ⁻¹' {b})))) :=
        image_closure_subset_closure_image hcont
      refine this.trans (closure_mono ?_)
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact v.2
    · refine closure_minimal ?_ isClosed_closure
      rintro _ rfl
      exact subset_closure ⟨w, hwT, w.2⟩
  have hgY : g ∈ q ⁻¹' {b} := by
    have h1 : closure (q '' T) = closure {q g} := by
      rw [← hg]
      apply le_antisymm
      · exact closure_minimal ((image_closure_subset_closure_image hcont).trans
          (closure_mono (by simp))) isClosed_closure |>.trans le_rfl
      · exact closure_mono (by simpa using ⟨g, subset_closure rfl, rfl⟩)
    have : closure ({q g} : Set R) = closure {b} := h1.symm.trans himg
    exact ((inseparable_iff_closure_eq.2 this).eq : q g = b)
  have hform := KLOS.Chow.N2.dim_formula gS gR q hq hTirr hTc b himg
  have hcl : topologicalKrullDim T ≤ ((e + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← hg]; exact hpts g hgY
  rw [hform, hDb] at hcl
  have : (e : WithBot ℕ∞) + topologicalKrullDim (T ∩ q ⁻¹' {b} : Set S) ≤
      (e : WithBot ℕ∞) + ((1 : ℕ) : WithBot ℕ∞) := by
    refine hcl.trans (le_of_eq ?_)
    norm_cast
  have key := le_of_nat_add_le_nat_add this
  exact key

theorem coheight_eq_of_isOpenImmersion {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g] (x : X) :
    Order.coheight (g x) = Order.coheight x := by
  have h := ringKrullDim_stalk_eq_of_etale g x
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
  exact_mod_cast h.symm

theorem eq_of_add_eq_add {a a' c : ℕ∞} (hc : c ≠ ⊤) (h : a + c = a' + c) : a = a' := by
  lift c to ℕ using hc
  induction a using ENat.recTopCoe with
  | top =>
    induction a' using ENat.recTopCoe with
    | top => rfl
    | coe a' =>
      exact absurd h (by rw [← Nat.cast_add]; exact (ENat.coe_ne_top _).symm)
  | coe a =>
    induction a' using ENat.recTopCoe with
    | top => simp at h
    | coe a' =>
      have : a + c = a' + c := by exact_mod_cast h
      have : a = a' := by omega
      rw [this]

/-- Heights agree on a nonempty open of an integral scheme of finite type over a field. -/
theorem height_eq_of_isOpen {k : Type u} [Field k] {X' : Scheme.{u}} [IsIntegral X']
    (gS : X' ⟶ Spec (.of k)) [LocallyOfFiniteType gS] [QuasiCompact gS] (V' : X'.Opens)
    (v : V'.toScheme) [LocallyOfFiniteType (V'.ι ≫ gS)] [IrreducibleSpace V'.toScheme] [QuasiCompact (V'.ι ≫ gS)] :
    Order.height (V'.ι v) = Order.height v := by
  have h1 := KLOS.height_add_coheight_eq (f := gS) (V'.ι v)
  have h2 := KLOS.height_add_coheight_eq (f := V'.ι ≫ gS) v
  have h3 : topologicalKrullDim V' = topologicalKrullDim X' :=
    KLOS.Ji.Abstract.topologicalKrullDim_open_eq gS V' ⟨v⟩
  rw [coheight_eq_of_isOpenImmersion V'.ι v] at h1
  rw [← h3, h2] at h1
  have hlt : topologicalKrullDim V' < ⊤ := by
    rw [h3]
    exact topologicalKrullDim_lt_top_of_isIntegral k gS (𝟙 X')
  have hc : Order.coheight v ≠ ⊤ := by
    intro hc
    rw [hc] at h2
    rw [h2] at hlt
    have e : ((Order.height v : ℕ∞) : WithBot ℕ∞) + (((⊤ : ℕ∞)) : WithBot ℕ∞) = ⊤ := by
      rw [← WithBot.coe_add]; simp
    rw [e] at hlt
    exact lt_irrefl _ hlt
  have : ((Order.height v : ℕ∞) : WithBot ℕ∞) + (Order.coheight v : ℕ∞) =
      ((Order.height (V'.ι v) : ℕ∞) : WithBot ℕ∞) + (Order.coheight v : ℕ∞) := h1
  have h4 : Order.height v + Order.coheight v = Order.height (V'.ι v) + Order.coheight v := by
    exact_mod_cast this
  exact (eq_of_add_eq_add hc h4).symm

theorem dim_closure_le_of_mem_open {k : Type u} [Field k] {X' R : Scheme.{u}} [IsIntegral X']
    (gS : X' ⟶ Spec (.of k)) (gR : R ⟶ Spec (.of k)) [LocallyOfFiniteType gS] [QuasiCompact gS]
    [LocallyOfFiniteType gR] [QuasiCompact gR] (q : X' ⟶ R) (hq : q ≫ gR = gS) (V' : X'.Opens)
    [QuasiCompact (V'.ι ≫ gS)] (b : R) {e : ℕ}
    (hDb : topologicalKrullDim (closure {b} : Set R) = (e : WithBot ℕ∞))
    (hfib : topologicalKrullDim {v : V'.toScheme | (V'.ι ≫ q) v = b} ≤ ((1 : ℕ) : WithBot ℕ∞))
    (g : X') (hg : g ∈ V') (hgb : q g = b) :
    topologicalKrullDim (closure {g} : Set X') ≤ ((e + 1 : ℕ) : WithBot ℕ∞) := by
  set v : V'.toScheme := ⟨g, hg⟩ with hv
  haveI : Nonempty V'.toScheme := ⟨v⟩
  haveI : IrreducibleSpace V'.toScheme := inferInstance
  have hheight := height_eq_of_isOpen gS V' v
  have h1 : topologicalKrullDim (closure {g} : Set X') = ((Order.height g : ℕ∞) : WithBot ℕ∞) :=
    topologicalKrullDim_closure_singleton_eq_height g
  have h2 : topologicalKrullDim (closure {v} : Set V'.toScheme) =
      ((Order.height v : ℕ∞) : WithBot ℕ∞) := topologicalKrullDim_closure_singleton_eq_height v
  have hvg : V'.ι v = g := rfl
  rw [h1, ← hvg, hheight, ← h2]
  have hqv : (V'.ι ≫ q) v = b := hgb
  have hT : IsIrreducible (closure {v} : Set V'.toScheme) := isIrreducible_singleton.closure
  have himg : closure ((V'.ι ≫ q) '' (closure {v} : Set V'.toScheme)) = closure {b} := by
    have hc : Continuous (V'.ι ≫ q) := (V'.ι ≫ q).continuous
    apply le_antisymm
    · refine closure_minimal ?_ isClosed_closure
      refine (image_closure_subset_closure_image hc).trans ?_
      rw [Set.image_singleton]
      exact closure_mono (Set.singleton_subset_iff.2 (Set.mem_singleton_iff.2 hqv))
    · refine closure_minimal ?_ isClosed_closure
      rintro _ rfl
      exact subset_closure ⟨v, subset_closure rfl, hqv⟩
  have hform := KLOS.Chow.N2.dim_formula (V'.ι ≫ gS) gR (V'.ι ≫ q) (by rw [Category.assoc, hq]) hT
    isClosed_closure b himg
  rw [hform, hDb]
  have : topologicalKrullDim (closure {v} ∩ (V'.ι ≫ q) ⁻¹' {b} : Set V'.toScheme) ≤
      ((1 : ℕ) : WithBot ℕ∞) :=
    (KLOS.Bertini.topologicalKrullDim_mono (fun x hx => hx.2)).trans hfib
  calc (e : WithBot ℕ∞) + _ ≤ (e : WithBot ℕ∞) + ((1 : ℕ) : WithBot ℕ∞) := by gcongr
    _ = _ := by norm_cast

section Graph

open KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))

/-- **Assembly of the fibre dimension bound** from the bound for the fibre of `φ_U` and the
(0-dimensionality of the) part of the fibre over the base locus. -/
theorem fibre_dim_le_one_aux [IsProper f]
    {X' : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}
    (hG : IsGraphClosure σ f X' p q) (b : projectiveSpaceOver m (Spec (.of k)))
    (hφ : topologicalKrullDim {x : X | ∃ hx : x ∈ baseFreeOpen σ,
      graphMap σ f ⟨x, hx⟩ = b} ≤ ((1 : ℕ) : WithBot ℕ∞))
    (hS2 : ∀ g : X', p g ∈ baseLocus σ → q g = b →
      topologicalKrullDim (closure {g} : Set X') ≤
        topologicalKrullDim (closure {b} : Set (projectiveSpaceOver m (Spec (.of k))))) :
    topologicalKrullDim (q ⁻¹' {b} : Set X') ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  haveI := hG.isIntegral
  haveI := hG.isProper_p
  haveI := hG.isProper_q
  set gR := projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) with hgR
  have hq : q ≫ gR = p ≫ f := hG.over_k
  haveI : LocallyOfFiniteType (p ≫ f) := inferInstance
  haveI : QuasiCompact (p ≫ f) := inferInstance
  haveI : LocallyOfFiniteType gR := inferInstance
  haveI : QuasiCompact gR := inferInstance
  -- dimension of the closure of `b`
  obtain ⟨e, he⟩ : ∃ e : ℕ, topologicalKrullDim (closure {b} : Set (projectiveSpaceOver m (Spec (.of k))))
      = (e : WithBot ℕ∞) := by
    haveI : Nonempty (closure {b} : Set (projectiveSpaceOver m (Spec (.of k)))) :=
      ⟨⟨b, subset_closure rfl⟩⟩
    have hle : topologicalKrullDim (closure {b} : Set (projectiveSpaceOver m (Spec (.of k)))) ≤
        (m : WithBot ℕ∞) := by
      refine (KLOS.Bertini.topologicalKrullDim_mono (Set.subset_univ _)).trans ?_
      rw [KLOS.Bertini.topologicalKrullDim_univ]
      exact (KLOS.Ji.Abstract.topologicalKrullDim_projectiveSpaceOver_field (k := k) m).le
    obtain ⟨d, hd, -⟩ := exists_nat_of_lt topologicalKrullDim_ne_bot
      (lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self m) : _ < ((m + 1 : ℕ) : WithBot ℕ∞))
    exact ⟨d, hd⟩
  haveI : TopologicalSpace.NoetherianSpace X' := by
    haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (p ≫ f)
    haveI : CompactSpace X' := (quasiCompact_iff_compactSpace (p ≫ f)).1 inferInstance
    haveI : AlgebraicGeometry.IsNoetherian X' := AlgebraicGeometry.IsNoetherian.mk
    infer_instance
  set V' : X'.Opens := p ⁻¹ᵁ baseFreeOpen σ with hV'
  haveI : QuasiCompact (V'.ι ≫ (p ≫ f)) := by
    haveI : CompactSpace V'.toScheme := inferInstanceAs (CompactSpace ↥(V' : Set X'))
    exact (quasiCompact_iff_compactSpace _).2 inferInstance
  have hfib : topologicalKrullDim {v : V'.toScheme | (V'.ι ≫ q) v = b} ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    haveI := hG.isIso_over
    have hcompat := hG.compat
    have hι : (p ∣_ baseFreeOpen σ) ≫ (baseFreeOpen σ).ι = V'.ι ≫ p := morphismRestrict_ι p _
    have hmem : ∀ v : V'.toScheme, p (V'.ι v) ∈ baseFreeOpen σ := fun v => v.2
    have hgm : ∀ v : V'.toScheme, (V'.ι ≫ q) v = b →
        graphMap σ f ⟨p (V'.ι v), hmem v⟩ = b := by
      intro v hv
      have hpt : (⟨p (V'.ι v), hmem v⟩ : (baseFreeOpen σ).toScheme) = (p ∣_ baseFreeOpen σ) v := by
        apply Subtype.ext
        have := congrArg (fun φ => φ v) hι
        exact this.symm
      rw [hpt, ← hcompat]
      have : ((p ∣_ baseFreeOpen σ) ≫ inv (p ∣_ baseFreeOpen σ) ≫ V'.ι ≫ q) v = (V'.ι ≫ q) v := by
        rw [IsIso.hom_inv_id_assoc]
      exact this.trans hv
    let h : {v : V'.toScheme | (V'.ι ≫ q) v = b} →
        {x : X | ∃ hx : x ∈ baseFreeOpen σ, graphMap σ f ⟨x, hx⟩ = b} :=
      fun v => ⟨p (V'.ι v.1), hmem v.1, hgm v.1 v.2⟩
    have hemb : Topology.IsEmbedding (V'.ι ≫ p) := by
      rw [← hι]
      exact ((p ∣_ baseFreeOpen σ) ≫ (baseFreeOpen σ).ι).isOpenEmbedding.isEmbedding
    have hh : Continuous h := by
      refine Continuous.subtype_mk ?_ _
      exact (V'.ι ≫ p).continuous.comp continuous_subtype_val
    refine (Topology.IsInducing.topologicalKrullDim_le (f := h) ?_).trans hφ
    refine Topology.IsInducing.of_comp (g := Subtype.val) hh continuous_subtype_val ?_
    exact hemb.isInducing.comp Topology.IsInducing.subtypeVal
  have hpts : ∀ g ∈ q ⁻¹' {b}, topologicalKrullDim (closure {g} : Set X') ≤ ((e + 1 : ℕ) : WithBot ℕ∞) := by
    intro g hg
    by_cases hgV : g ∈ V'
    · exact dim_closure_le_of_mem_open (p ≫ f) gR q hq V' b he hfib g hgV hg
    · have hpB : p g ∈ baseLocus σ := by
        by_contra hnot
        exact hgV (show p g ∈ baseFreeOpen σ from hnot)
      refine (hS2 g hpB hg).trans ?_
      rw [he]
      exact_mod_cast Nat.le_succ e
  exact dim_fibre_le (p ≫ f) gR q hq b he hpts

/-- Irreducibility of the fibre of `φ_U` over `y` gives irreducibility of the part
`q⁻¹ y ∖ p⁻¹ B` of the fibre of `q`. -/
theorem irreducible_A_of_graphFibre [IsProper f]
    {X' : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}
    (hG : IsGraphClosure σ f X' p q) (y : projectiveSpaceOver m (Spec (.of k)))
    (h : IsIrreducible {x : X | ∃ hx : x ∈ baseFreeOpen σ, graphMap σ f ⟨x, hx⟩ = y}) :
    IsIrreducible (q ⁻¹' {y} \ p ⁻¹' baseLocus σ) := by
  haveI := hG.isIso_over
  have hcompat := hG.compat
  set V' : X'.Opens := p ⁻¹ᵁ baseFreeOpen σ with hV'
  have hι : (p ∣_ baseFreeOpen σ) ≫ (baseFreeOpen σ).ι = V'.ι ≫ p := morphismRestrict_ι p _
  have hemb : Topology.IsEmbedding (V'.ι ≫ p) := by
    rw [← hι]
    exact ((p ∣_ baseFreeOpen σ) ≫ (baseFreeOpen σ).ι).isOpenEmbedding.isEmbedding
  set A' : Set V'.toScheme := {v | (V'.ι ≫ q) v = y} with hA'
  have hAeq : q ⁻¹' {y} \ p ⁻¹' baseLocus σ = V'.ι '' A' := by
    ext z
    constructor
    · rintro ⟨hz, hzB⟩
      exact ⟨⟨z, show p z ∈ baseFreeOpen σ from hzB⟩, hz, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, v.2⟩
  have himg : (V'.ι ≫ p) '' A' = {x : X | ∃ hx : x ∈ baseFreeOpen σ, graphMap σ f ⟨x, hx⟩ = y} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hmem : (V'.ι ≫ p) v ∈ baseFreeOpen σ := v.2
      refine ⟨hmem, ?_⟩
      have hpt : (⟨(V'.ι ≫ p) v, hmem⟩ : (baseFreeOpen σ).toScheme) = (p ∣_ baseFreeOpen σ) v := by
        apply Subtype.ext
        exact (congrArg (fun φ => φ v) hι).symm
      rw [hpt, ← hcompat]
      have : ((p ∣_ baseFreeOpen σ) ≫ inv (p ∣_ baseFreeOpen σ) ≫ V'.ι ≫ q) v = (V'.ι ≫ q) v := by
        rw [IsIso.hom_inv_id_assoc]
      exact this.trans hv
    · rintro ⟨hx, hgx⟩
      set u : (baseFreeOpen σ).toScheme := ⟨x, hx⟩ with hu
      set v : V'.toScheme := (inv (p ∣_ baseFreeOpen σ)) u with hv
      refine ⟨v, ?_, ?_⟩
      · show (V'.ι ≫ q) v = y
        rw [← hgx, ← hcompat]
        rfl
      · have h1 : (p ∣_ baseFreeOpen σ) v = u := by
          rw [hv]
          have := congrArg (fun φ => φ u) (IsIso.inv_hom_id (p ∣_ baseFreeOpen σ))
          exact this
        have h2 : ((p ∣_ baseFreeOpen σ) ≫ (baseFreeOpen σ).ι) v = (V'.ι ≫ p) v := by
          rw [hι]
        rw [← h2]
        show (baseFreeOpen σ).ι ((p ∣_ baseFreeOpen σ) v) = x
        rw [h1]
        rfl
  have hA'irr : IsIrreducible A' := by
    refine isIrreducible_of_image_inducing hemb.isInducing ?_
    rw [himg]; exact h
  rw [hAeq]
  exact hA'irr.image _ (V'.ι).continuous.continuousOn

/-- **Assembly of irreducibility of the fibre over a codimension-one point.**  Under the
dimension bounds on all fibres of `q` (`hfib`) and on the exceptional part (`hS2`), if the part
`A = q⁻¹ y ∖ p⁻¹ B` of the fibre is irreducible then so is the whole fibre `q⁻¹ y`: every point
`e` of the exceptional part lies in the closure of `A`.  Proof: a maximal irreducible subset `C` of
`q⁻¹ (closure {y})` through `e` has `dim C ≥ dim X' - 1 = m` (Krull's principal ideal theorem,
`PreimageClosure.dim_ge_of_isComp_preimage`); its generic point `ζ` has `q ζ = y` (the fibre
dimension bound forces `dim closure {q ζ} ≥ m - 1 ≥ dim closure {y}`), and `ζ ∉ p⁻¹ B` by `hS2`. -/
theorem irreducible_fibre_aux [IsProper f]
    {X' : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}
    (hG : IsGraphClosure σ f X' p q)
    (hdim : topologicalKrullDim X' = ((m + 1 : ℕ) : WithBot ℕ∞))
    (hfib : ∀ b, topologicalKrullDim (q ⁻¹' {b}) ≤ ((1 : ℕ) : WithBot ℕ∞))
    (hS2 : ∀ g : X', p g ∈ baseLocus σ →
      topologicalKrullDim (closure {g} : Set X') ≤
        topologicalKrullDim (closure {q g} : Set (projectiveSpaceOver m (Spec (.of k)))))
    {y : projectiveSpaceOver m (Spec (.of k))} (hy : Order.coheight y = 1)
    (hirrA : IsIrreducible (q ⁻¹' {y} \ p ⁻¹' baseLocus σ)) :
    IsIrreducible (q ⁻¹' {y}) := by
  haveI := hG.isIntegral
  haveI := hG.isProper_p
  haveI := hG.isProper_q
  haveI : LocallyOfFiniteType q := inferInstance
  have hdimy : topologicalKrullDim (closure {y} : Set (projectiveSpaceOver m (Spec (.of k)))) + 1 ≤
      (m : WithBot ℕ∞) := by
    have := PreimageClosure.dim_closure_add_one_le
      (Y := projectiveSpaceOver m (Spec (.of k))) (fun a b => (Iff.rfl : a ≤ b ↔ b ⤳ a)) hy
    rw [KLOS.Ji.Abstract.topologicalKrullDim_projectiveSpaceOver_field (k := k) m] at this
    exact this
  have key : ∀ e ∈ q ⁻¹' {y}, e ∈ closure (q ⁻¹' {y} \ p ⁻¹' baseLocus σ) := by
    intro e he
    by_cases hep : p e ∈ baseLocus σ
    · have hyF : q e ∈ closure ({y} : Set (projectiveSpaceOver m (Spec (.of k)))) := by
        rw [he]; exact subset_closure rfl
      obtain ⟨C, heC, hC⟩ := PreimageClosure.exists_maximal_irreducible
        (F := q ⁻¹' closure ({y} : Set (projectiveSpaceOver m (Spec (.of k))))) hyF
      have hFc : IsClosed (q ⁻¹' closure ({y} : Set (projectiveSpaceOver m (Spec (.of k))))) :=
        isClosed_closure.preimage q.continuous
      have hCc : IsClosed C := by
        have : closure C ⊆ C :=
          hC.2 ⟨closure_minimal hC.1.1 hFc, hC.1.2.closure⟩ subset_closure
        exact closure_subset_iff_isClosed.1 this
      obtain ⟨ζ, hζ⟩ := QuasiSober.sober hC.1.2 hCc
      have hCeq : C = closure {ζ} := hζ.def.symm
      have hζC : ζ ∈ C := hζ.mem
      have hdimC := PreimageClosure.dim_ge_of_isComp_preimage q (hq := inferInstance) hy hC
      rw [hdim] at hdimC
      have hmC : (m : WithBot ℕ∞) ≤ topologicalKrullDim C := nat_le_of_succ_le_succ hdimC
      have hζq := PreimageClosure.dim_closure_le_add_one q
        (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) hfib ζ
      -- `d = dim closure {y}`
      have hnb : topologicalKrullDim (closure {y} : Set (projectiveSpaceOver m (Spec (.of k)))) ≠ ⊥ := by
        haveI : Nonempty (closure {y} : Set (projectiveSpaceOver m (Spec (.of k)))) :=
          ⟨⟨y, subset_closure rfl⟩⟩
        exact topologicalKrullDim_ne_bot
      obtain ⟨d, hd, hdm⟩ := exists_nat_of_add_one_le hnb hdimy
      have hmz : (m : WithBot ℕ∞) ≤ topologicalKrullDim (closure {ζ} : Set X') := by
        rw [← hCeq]; exact hmC
      have hmw := hmz.trans hζq
      have hζF : q ζ ∈ closure ({y} : Set (projectiveSpaceOver m (Spec (.of k)))) := hC.1.1 hζC
      have hqζ : q ζ = y := by
        by_contra hne
        have hsub : closure ({q ζ} : Set (projectiveSpaceOver m (Spec (.of k)))) ⊂ closure {y} := by
          refine lt_of_le_of_ne (closure_minimal (Set.singleton_subset_iff.2 hζF) isClosed_closure)
            fun heq => hne ?_
          exact (inseparable_iff_closure_eq.2 heq).eq
        have := PreimageClosure.dim_add_one_le_of_ssubset isIrreducible_singleton.closure
          isClosed_closure isIrreducible_singleton.closure isClosed_closure hsub
        rw [hd] at this
        have h3 := hmw.trans this
        have : m ≤ d := by exact_mod_cast h3
        omega
      have hζA : ζ ∈ q ⁻¹' {y} \ p ⁻¹' baseLocus σ := by
        refine ⟨hqζ, fun hpB => ?_⟩
        have h1 := hS2 ζ hpB
        rw [hqζ, hd] at h1
        have : m ≤ d := by exact_mod_cast hmz.trans h1
        omega
      rw [hCeq] at heC
      exact closure_mono (Set.singleton_subset_iff.2 hζA) heC
    · exact subset_closure ⟨he, hep⟩
  have hcl : closure (q ⁻¹' {y} : Set X') = closure (q ⁻¹' {y} \ p ⁻¹' baseLocus σ) :=
    le_antisymm (closure_minimal key isClosed_closure) (closure_mono Set.diff_subset)
  exact isIrreducible_iff_closure.1 (by rw [hcl]; exact hirrA.closure)

end Graph

end KLOS.Ji.BDa

end
