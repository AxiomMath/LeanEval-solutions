module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.AlgClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.DimDrop.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.GlueGeneral

set_option maxSynthPendingDepth 3

/-!
# Fulton–Hansen connectedness over an algebraically closed field (auxiliary)

* `hartshorne_ample_section_general` (proved sub-lemma): Hartshorne's connectedness theorem for an
  ample section *without* equidimensionality / dimension-exactness hypotheses.
* `nonempty_cut_of_pos_dim`: an ample section has a zero on a positive dimensional closed subscheme.
* `connectedInDim_cut_gfh`: the induction on the number of sections.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow Topology

universe u

namespace KLOS.Bertini.Conn

variable {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) [IsProper g]

include g

/-- **Hartshorne's connectedness theorem for an ample section, general form** (Hartshorne 1962,
Prop. 2.1 / Cor. 2.4; SGA 2 XIII 2.1).  `Y` proper over an algebraically closed field, connected in
dimension `c ≥ 1`, `s` a section of an ample invertible sheaf with `dim Z(s) ≥ e + 1`.  Then `Z(s)`
is connected in dimension `min (c - 1) e`.

This is `hartshorne_ample_section` without the hypotheses that `Y` is equidimensional and
`dim Z(s) = dim Y - 1`.  Math route: same as for `hartshorne_ample_section` (embed `Y ⊂ ℙᴺ`, `Z(s)` a
hyperplane section, pass to the completed affine cone `A = Ŝ/J`, `A/ℓ`, apply Hartshorne's local
theorem `c(A/ℓ) ≥ min (c(A) - 1, dim A/ℓ - 1)`, which has no equidimensionality hypothesis; here
`c(cone Y) = c(Y) + 1`, `dim cone Z = dim Z + 1`).  The equidimensionality hypothesis of
`hartshorne_ample_section` is only used there to compute the connectedness dimension of the cone
(`coneRing_minimalPrimes_dim`). -/
theorem hartshorne_ample_section_general {L : Y.Modules} [Stacks.Ample.IsInvertibleModule Y L]
    (hL : Scheme.Modules.IsAmple Y L) (s : Γ(L, ⊤)) {c e : ℕ} (hc : 1 ≤ c)
    (he : ((e + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (zeroSchemeOfSection Y L s).subscheme)
    (hY : IsConnectedInDim Y c) :
    IsConnectedInDim (zeroSchemeOfSection Y L s).subscheme (min (c - 1) e) :=
  Hartshorne.Glue.hartshorne_ample_section_general_of_embedding g hL s hc he hY

/-- An ample section vanishes somewhere on a closed subscheme of positive dimension. -/
theorem nonempty_cut_of_pos_dim (Z : Y.IdealSheafData) (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (hL : Scheme.Modules.IsAmple Y L) (s : Γ(L, ⊤))
    (hpos : 1 ≤ topologicalKrullDim Z.subscheme) :
    Nonempty (Z ⊔ zeroSchemeOfSection Y L s).subscheme := by
  rw [Stacks.Chow.topologicalKrullDim_eq_iSup_irreducibleComponents] at hpos
  obtain ⟨C, hC, h0⟩ : ∃ C ∈ irreducibleComponents Z.subscheme, ¬ topologicalKrullDim C ≤ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have : (⨆ C ∈ irreducibleComponents Z.subscheme, topologicalKrullDim C) ≤ 0 :=
      iSup₂_le fun C hC => hcon C hC
    have := hpos.trans this
    exact absurd this (by decide)
  have hirr : IsIrreducible C := hC.1
  have hclosed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  set c := hirr.genericPoint with hc
  have hcl : closure ({c} : Set Z.subscheme) = C := by
    rw [hirr.isGenericPoint_genericPoint_closure.def]
    exact hclosed.closure_eq
  set x : Y := Z.subschemeι.base c with hx
  have hemb : IsClosedEmbedding Z.subschemeι.base := IsClosedImmersion.isClosedEmbedding _
  have hclx : closure ({x} : Set Y) = Z.subschemeι.base '' C := by
    rw [← hcl, hx, ← Set.image_singleton, hemb.closure_image_eq]
  have hxZ : closure ({x} : Set Y) ⊆ (Z.support : Set Y) := by
    rw [hclx, ← Scheme.IdealSheafData.range_subschemeι]
    exact Set.image_subset_range _ _
  haveI := isIntegral_integralComponentAt x
  set ι := (integralComponentAt x).subschemeι with hι
  have hrange : Set.range ((integralComponentAt x).subschemeι.base) =
      Z.subschemeι.base '' C := by
    rw [Scheme.IdealSheafData.range_subschemeι, coe_support_integralComponentAt, hclx]
  have hCX : topologicalKrullDim C ≤ topologicalKrullDim (integralComponentAt x).subscheme := by
    refine dim_le_of_isEmbedding_of_range_subset
      (a := fun p : C => Z.subschemeι.base p.1)
      (b := (integralComponentAt x).subschemeι.base) ?_
      (IsClosedImmersion.isClosedEmbedding _).isEmbedding ?_
    · exact hemb.isEmbedding.comp IsEmbedding.subtypeVal
    · rw [hrange]; rintro _ ⟨p, rfl⟩; exact ⟨p.1, p.2, rfl⟩
  haveI : IsProper (ι ≫ g) := inferInstance
  have hL' := isAmple_pullback_of_isAffineHom ι L hL
  have hne : Nonempty (zeroSchemeOfSection (integralComponentAt x).subscheme
      ((Scheme.Modules.pullback ι).obj L) (AlgebraicGeometry.pullbackGlobalSections ι L s)).subscheme := by
    by_contra hcon
    exact h0 (hCX.trans (topologicalKrullDim_le_zero_of_zeroScheme_isEmpty (ι ≫ g) _ hL' _
      (not_nonempty_iff.1 hcon)))
  obtain ⟨z⟩ := hne
  set Z' := zeroSchemeOfSection (integralComponentAt x).subscheme ((Scheme.Modules.pullback ι).obj L)
    (AlgebraicGeometry.pullbackGlobalSections ι L s)
  have h1 : (Z'.subschemeι ≫ ι).base z ∈ closure ({x} : Set Y) := by
    rw [← coe_support_integralComponentAt, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨_, rfl⟩
  have h2 : (Z'.subschemeι ≫ ι).base z ∈ (zeroSchemeOfSection Y L s).support := by
    have : Z'.subschemeι.base z ∈ (Z'.support : Set _) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨_, rfl⟩
    have h3 := support_zeroSchemeOfSection_pullback ι L s
    rw [h3] at this
    exact this
  have hmem : (Z'.subschemeι ≫ ι).base z ∈ ((Z ⊔ zeroSchemeOfSection Y L s).support : Set Y) := by
    rw [Scheme.IdealSheafData.support_sup]
    exact ⟨hxZ h1, h2⟩
  rw [← Scheme.IdealSheafData.range_subschemeι] at hmem
  obtain ⟨w, -⟩ := hmem
  exact ⟨w⟩

theorem natCast_le_of_add_one_le {a : ℕ} {d : WithBot ℕ∞} (hd : d ≠ ⊥)
    (h : ((a + 1 : ℕ) : WithBot ℕ∞) ≤ d + 1) : (a : WithBot ℕ∞) ≤ d := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd rfl hd
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact le_top
    | coe d =>
      have : ((a + 1 : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
      have : a + 1 ≤ d + 1 := by exact_mod_cast this
      exact_mod_cast (by omega : a ≤ d)

/-- **Induction on the number of sections** (Fulton–Hansen over an algebraically closed field).
If `Z` is connected in dimension `c ≥ r` with `dim Z ≥ c + 1`, then `Z ∩ Z(s₁) ∩ ⋯ ∩ Z(s_r)`
is connected in dimension `c - r`. -/
theorem connectedInDim_cut_gfh : ∀ (r : ℕ) (Z : Y.IdealSheafData) (L : Fin r → Y.Modules)
    [∀ i, Stacks.Ample.IsInvertibleModule Y (L i)] (_ : ∀ i, Scheme.Modules.IsAmple Y (L i))
    (s : ∀ i, Γ(L i, ⊤)) (c : ℕ) (_ : r ≤ c) (_ : IsConnectedInDim Z.subscheme c)
    (_ : ((c + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z.subscheme),
    IsConnectedInDim (cut Z L s).subscheme (c - r) := by
  intro r
  induction r with
  | zero =>
    intro Z L _ hL s c _ hconn _
    rw [cut_zero]
    simpa using hconn
  | succ r ih =>
    intro Z L _ hL s c hrc hconn hdim
    rw [cut_succ]
    set Z' := Z ⊔ zeroSchemeOfSection Y (L 0) (s 0) with hZ'
    have hne : Nonempty Z'.subscheme :=
      nonempty_cut_of_pos_dim g Z (L 0) (hL 0) (s 0)
        (le_trans (by exact_mod_cast (by omega : 1 ≤ c + 1)) hdim)
    have hup := dim_le_dim_cut_add_one g Z (L 0) (hL 0) (s 0) hne
    have hbot : topologicalKrullDim Z'.subscheme ≠ ⊥ := by
      intro h
      exact (topologicalKrullDim_eq_bot_iff_isEmpty _).1 h |>.false hne.some
    have hdim' : ((c : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z'.subscheme :=
      natCast_le_of_add_one_le g hbot (hdim.trans hup)
    obtain ⟨e⟩ := nonempty_homeo_zeroScheme_restrict (L 0) (s 0) Z
    haveI : IsProper (Z.subschemeι ≫ g) := inferInstance
    have hdimZ'' : ((c - 1 + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (zeroSchemeOfSection Z.subscheme
        ((Scheme.Modules.pullback Z.subschemeι).obj (L 0))
        (AlgebraicGeometry.pullbackGlobalSections Z.subschemeι (L 0) (s 0))).subscheme := by
      rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph]
      have : c - 1 + 1 = c := by omega
      rw [this]; exact hdim'
    have hH := hartshorne_ample_section_general (Z.subschemeι ≫ g)
      (isAmple_pullback_of_isAffineHom Z.subschemeι (L 0) (hL 0))
      (AlgebraicGeometry.pullbackGlobalSections Z.subschemeι (L 0) (s 0)) (c := c) (e := c - 1)
      (by omega) hdimZ'' hconn
    rw [min_self] at hH
    have hconn' : IsConnectedInDim Z'.subscheme (c - 1) := IsConnectedInDim.of_homeo e hH
    have := ih Z' (fun i => L i.succ) (fun i => hL i.succ) (fun i => s i.succ) (c - 1)
      (by omega) hconn' (by
        have : c - 1 + 1 = c := by omega
        rw [this]; exact hdim')
    have e2 : c - 1 - r = c - (r + 1) := by omega
    rwa [e2] at this

end KLOS.Bertini.Conn
