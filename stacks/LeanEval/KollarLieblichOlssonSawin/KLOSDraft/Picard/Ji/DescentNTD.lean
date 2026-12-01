module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDm
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExt

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Ji's field-extension step from the Néron torsion descent (`blueprint/B-descent.md` §1.3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron KLOS.Descent

universe u

namespace KLOS.Ji

section NeronExt

variable {k : Type u} [Field k] {U T : Scheme.{u}} {m : ℕ}

theorem ptOfCoords_comp (a : Fin m → k) : ptOfCoords a ≫ Pn.toSpec k m = 𝟙 _ := by
  unfold ptOfCoords
  rw [Category.assoc, chart_comp, ← Spec.map_comp]
  convert Spec.map_id (CommRingCat.of k) using 2
  ext r
  simp

theorem comap_eval_mem_basicOpen (a : Fin m → k) (g : MvPolynomial (Fin m) k)
    (hg : MvPolynomial.eval a g ≠ 0) (y : PrimeSpectrum k) :
    PrimeSpectrum.comap (MvPolynomial.eval a) y ∈ PrimeSpectrum.basicOpen g := by
  have hy : y.asIdeal = ⊥ := Ideal.eq_bot_of_prime y.asIdeal
  rw [PrimeSpectrum.mem_basicOpen]
  show g ∉ Ideal.comap (MvPolynomial.eval a) y.asIdeal
  rw [hy, Ideal.mem_comap, Ideal.mem_bot]
  exact hg

theorem ptOfCoords_base (a : Fin m → k) (y : Spec (CommRingCat.of k)) :
    (ptOfCoords a).base y =
      (chart k m).base (PrimeSpectrum.comap (MvPolynomial.eval a) y : PrimeSpectrum _) := by
  unfold ptOfCoords
  rw [Scheme.Hom.comp_base, TopCat.comp_app]
  rfl

/-- **Néron over `ℙᵐ` for an arbitrary extension `K ⊇ k`** (the analogue of `neron_specialization_Pn`
with `SpecKerTorsionK`): every nonempty open `W ⊆ U` contains a rational point `u` such that
`Ker(Pic T_K → Pic T_{u,K})` is torsion.  Derived from `neron_torsion_descent_Pm`. -/
theorem neron_specialization_Pn_ext [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K] (hm : 1 ≤ m) {j : U ⟶ Pn k m} {π : T ⟶ U}
    (h : SettingPn k m U T j π) (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x)
    (W : U.Opens) [Nonempty W] :
    ∃ u : RatPt (j ≫ Pn.toSpec k m), Set.range u.1.base ⊆ (W : Set U) ∧
      SpecKerTorsionK (j ≫ Pn.toSpec k m) π u K := by
  haveI := h.isOpenImmersion
  obtain ⟨H, hH, hgood⟩ := neron_torsion_descent_Pm hk K hm h hPic
  obtain ⟨w⟩ := ‹Nonempty W›
  set O : (Pn k m).Opens := (W.ι ≫ j).opensRange with hO
  have hOne : (O : Set (Pn k m)).Nonempty := ⟨(W.ι ≫ j).base w, w, rfl⟩
  obtain ⟨x, hx⟩ := (chart_denseRange (k := k) (m := m)).exists_mem_open O.isOpen hOne
  have hZ : IsOpen ((chart k m).base ⁻¹' (O : Set (Pn k m))) :=
    O.isOpen.preimage (chart k m).base.hom.continuous
  obtain ⟨_, ⟨g, rfl⟩, hxg, hgZ⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hZ
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen _ _).1 hxg (Ideal.zero_mem _)
  obtain ⟨a, haH, hga⟩ := IsNestedHilbert.exists_eval_ne_zero
    (KLOS.isHilbertian_of_essFiniteType k hk) m H hH g hg0
  have hrange : Set.range (ptOfCoords a).base ⊆ Set.range (W.ι ≫ j).base := by
    rintro _ ⟨y, rfl⟩
    have h1 := comap_eval_mem_basicOpen a g hga y
    rw [ptOfCoords_base]
    exact hgZ h1
  obtain ⟨u0, hu0⟩ : ∃ u0 : Spec (CommRingCat.of k) ⟶ W.toScheme, u0 ≫ W.ι ≫ j = ptOfCoords a :=
    ⟨IsOpenImmersion.lift (W.ι ≫ j) (ptOfCoords a) hrange, IsOpenImmersion.lift_fac _ _ _⟩
  have hu1 : (u0 ≫ W.ι) ≫ j = ptOfCoords a := by rw [Category.assoc]; exact hu0
  have hu2 : (u0 ≫ W.ι) ≫ j ≫ Pn.toSpec k m = 𝟙 _ := by
    rw [← Category.assoc, hu1, ptOfCoords_comp]
  refine ⟨⟨u0 ≫ W.ι, hu2⟩, ?_, hgood a haH _ hu1⟩
  rintro _ ⟨y, rfl⟩
  rw [Scheme.Hom.comp_base, TopCat.comp_app]
  exact (u0.base y).2

end NeronExt

section Assembly

open Lefschetz Order Classical Stacks.Ample KLOS.LeanEvalDefs

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- **(D1, spreading out, Ji's shape)** `(X, L₀, d)` with `L₀` very ample, `V ⊆ Γ(L₀^d)` containing a Veronese system
descends to a subfield `k₀ ⊆ k` f.g. over `ℚ`: `X₀`, a *very ample* `L₀' ` on `X₀` (the same `d`),
`V₀` again containing a Veronese system, `e : X₀,k ≅ X`, a semilinear `emb : V₀ → V` matching bases, compatibly with zero
schemes of sections.  Very-ampleness of the spread `L₀'` is part of the conclusion (it follows
from EGA IV 8 + openness of the very-ample locus; any hidden base-change input is this node). -/
theorem exists_spreadOut_pow {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 3 ≤ topologicalKrullDim X)
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀]
    (hL₀ : IsVeryAmpleModule f L₀) {d : ℕ} (hd : 2 ≤ d)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]
    (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))
    (hV : ContainsVeronese f L₀ d V) :
    ∃ (k₀ : Type u) (_ : Field k₀) (_ : Algebra k₀ k) (_ : CharZero k₀)
      (_ : Algebra.EssFiniteType ℚ k₀)
      (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k₀)) (_ : NPVar X₀ k₀ f₀) (_ : IsIntegral X₀)
      (_ : IsLocallyNoetherian X₀) (_ : IsProper f₀) (_ : 3 ≤ topologicalKrullDim X₀)
      (L₀' : X₀.Modules) (_ : SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2 L₀')
      (_ : IsVeryAmpleModule f₀ L₀')
      (_ : SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2
        (tensorPowModule X₀ L₀' (d : ℤ)))
      (V₀ : Submodule k₀ (Stacks.Bertini.globalSections k₀ f₀ (tensorPowModule X₀ L₀' (d : ℤ))))
      (_ : ContainsVeronese f₀ L₀' d V₀)
      (e : Bertini.baseChange f₀ k ≅ X) (_ : e.hom ≫ f = Lefschetz.bcStruct f₀ k)
      (n : ℕ) (b₀ : Module.Basis (Fin n) k₀ V₀) (b : Module.Basis (Fin n) k V)
      (emb : V₀ →ₛₗ[algebraMap k₀ k] V), (∀ i, emb (b₀ i) = b i) ∧
      ∀ s₀ : V₀, ∃ eZ : Bertini.baseChange
          ((zs f₀ (tensorPowModule X₀ L₀' (d : ℤ)) s₀.1).subschemeι ≫ f₀) k ≅
          (zs f (tensorPowModule X L₀ (d : ℤ)) (emb s₀).1).subscheme,
        eZ.hom ≫ (zs f (tensorPowModule X L₀ (d : ℤ)) (emb s₀).1).subschemeι =
          bcMap (f := f₀) k (zs f₀ (tensorPowModule X₀ L₀' (d : ℤ)) s₀.1).subschemeι ≫ e.hom := by
  obtain ⟨k₀, i1, i2, i3, i4, X₀, f₀, h1, h2, h3, h4, h5, L₀', h6, h7, h8, V₀, hV₀, e, he, -, n, b₀,
    b, emb, hb, hZ⟩ := exists_spread_model_V hX hdim L₀ hL₀ hd V hV
  exact ⟨k₀, i1, i2, i3, i4, X₀, f₀, h1, h2, h3, h4, h5, L₀', h6, h7, h8, V₀, hV₀, e, he, n, b₀,
    b, emb, hb, hZ⟩

/-- **The finitely generated case with goodness over an arbitrary extension**, in Ji's shape
(`L = L₀^d`, `L₀` very ample, `d ≥ 2`, `V` containing the Veronese system (`ContainsVeronese`); same hypotheses as `Ji.lefschetz_cl_hypersurface_dense`).
Replaces `lefschetz_cl_hypersurface_dense_fg_geom` + `cl_kernel_extension` (and with them
`chow_trace_exists`, `lang_neron_trace`, `neron_thin_geometric`).  Sorried leaf: Ji's §3 assembly
(`Ji/Kernel.lean`: `exists_good_subspaces`, `lefschetzGood_of_goodFibre`, ...) run over `K`, using
`neron_specialization_Pn_ext` (i.e. `neron_torsion_descent_Pm`) for the good fibres.
`GeomGood` is defined in `Ji/DescentNodes.lean`. -/
theorem lefschetz_cl_hypersurface_dense_fg_ext [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K]
    {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 3 ≤ topologicalKrullDim X)
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀]
    (hL₀ : IsVeryAmpleModule f L₀) {d : ℕ} (hd : 2 ≤ d)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]
    (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))
    (hV : ContainsVeronese f L₀ d V) :
    IsDenseSet (k := k) {s : V |
      ∃ _ : NPVar (zeroLocus f (tensorPowModule X L₀ (d : ℤ)) s.1) k
          ((zs f (tensorPowModule X L₀ (d : ℤ)) s.1).subschemeι ≫ f),
        GeomGood f K (zs f (tensorPowModule X L₀ (d : ℤ)) s.1).subschemeι} :=
  lefschetz_cl_hypersurface_dense_fg_ext' hk K hX hdim L₀ hL₀ hd V hV

/-- **Ji's theorem from NTD**: the statement of `Ji.lefschetz_cl_hypersurface_dense`, proved from
`exists_spreadOut_pow`, `lefschetzGood_of_iso_pair`, `isDenseSet_baseChange` and the single leaf
`lefschetz_cl_hypersurface_dense_fg_ext` (applied with `K := k`). -/
theorem lefschetz_cl_hypersurface_dense_of_ntd [Infinite k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 3 ≤ topologicalKrullDim X)
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀]
    (hL₀ : IsVeryAmpleModule f L₀) {d : ℕ} (hd : 2 ≤ d)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]
    (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))
    (hV : ContainsVeronese f L₀ d V) :
    IsDenseSet (k := k) {s : V |
      LefschetzGood (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
        (s.1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subschemeι} := by
  haveI := hX.charZero
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  obtain ⟨k₀, _, _, _, hk₀, X₀, f₀, hX₀, _, _, _, hdim₀, L₀', _, hL₀', _, V₀, hV₀, e, he, n, b₀, b,
    emb, hb, hZ⟩ := exists_spreadOut_pow hX hdim L₀ hL₀ hd V hV
  have hfg := lefschetz_cl_hypersurface_dense_fg_ext hk₀ k hX₀ hdim₀ L₀' hL₀' hd V₀ hV₀
  refine IsDenseSet.mono ?_ (isDenseSet_baseChange b₀ b emb hb hfg)
  rintro _ ⟨s₀, ⟨hZ₀, hgood⟩, rfl⟩
  obtain ⟨eZ, heZ⟩ := hZ s₀
  obtain ⟨i1, i2, i3, hg⟩ := hgood
  exact lefschetzGood_of_iso_pair _ _ e eZ heZ hg

end Assembly

end KLOS.Ji

end
