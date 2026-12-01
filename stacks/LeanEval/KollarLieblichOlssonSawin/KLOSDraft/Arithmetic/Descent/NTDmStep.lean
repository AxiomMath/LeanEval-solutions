module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDmInduction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExt
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDmStepLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDmStepSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDmStepPt

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The induction step `NTDmStmt k K n → NTDmStmt k K (n+1)`

## Plan (math)

Coordinates: a point of `kⁿ⁺¹` is `Fin.cons t a` with `t ∈ k` the *line* coordinate (the variable
`X` of `k[x₁,…,xₙ][X]`, see `chartR`) and `a ∈ kⁿ`.  `ℓ_a ⊆ ℙⁿ⁺¹` is the line `{(t, a)}` through the
point at infinity of the `t`-axis; `T_{ℓ_a} = π⁻¹(U ∩ ℓ_a)`.

The nested Hilbert set is `H = {Fin.cons t a | a ∈ H', t ∈ H_a}` where

* `H' ⊆ kⁿ` (nested Hilbert) is such that for `a ∈ H'` the line `ℓ_a` is *good*:
  `Ker(Pic T_K → Pic T_{ℓ_a,K})` is torsion.  This is proved from the induction hypothesis: the
  argument of `neron_core_step_K` (`NeronPnExt.lean`; generic line over `k(x)`, one good `k(x)`-point
  spread to a section `s : V → U` over an open `V ⊆ ℙⁿ`, `genericLine_ker_torsion_K`) shows that if a
  point `v ∈ V` over `a` is good for `T_V → V` then `s(v) ∈ ℓ_a` is good for `T → U`; the induction
  hypothesis for `V` gives a nested Hilbert set `H''` of such `a`, shrunk to `V(k)` (`A2`) using
  `IsNestedHilbert.inter_eval_ne_zero`.  A good point `u₀ ∈ ℓ_a` makes the line good since
  `T_{u₀} ⊆ T_{ℓ_a}`.
* `H_a ⊆ k` is the one-variable Hilbert set `neron_torsion_descent_hilbert_one` for the family
  `T_{ℓ_a} → U ∩ ℓ_a ⊆ 𝔸¹ ⊆ ℙ¹` (a `SettingPn k 1`, `line_setting`).  For `t ∈ H_a` and `u` over
  `(t,a)`: `z ∈ Pic T_K` with `z|_{T_{u,K}} = 0` restricts to a class on `T_{ℓ_a,K}` trivial on
  `T_{u,K}`, hence torsion, so `N z` is trivial on `ℓ_a` and `z` is torsion by line-goodness.

Sub-lemmas (size estimates; `IsNestedHilbert.inter_eval_ne_zero` and `exists_basic_open_points`
are proved):
* `exists_section_family` (`A1`, medium ≈3h: repackaging of `exists_section'` + the `hker`
  computation of `neron_core_step_K`),
* `line_setting` (`B`, medium ≈3h: the special-line analogue of `gsetting`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
  KLOS.Neron KLOS.Ji KLOS.Descent.PnExt Stacks.SheafOfModules KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-- A nested Hilbert set minus a proper algebraic subset `{g = 0}` is still nested Hilbert. -/
theorem IsNestedHilbert.inter_eval_ne_zero :
    ∀ (m : ℕ) (H : Set (Fin m → k)), IsNestedHilbert k m H → ∀ g : MvPolynomial (Fin m) k,
      g ≠ 0 → IsNestedHilbert k m (H ∩ {a | MvPolynomial.eval a g ≠ 0})
  | 0, H, hH, g, hg => by
    obtain ⟨a, ha⟩ := hH
    refine ⟨a, ha, ?_⟩
    rw [MvPolynomial.eq_C_of_isEmpty g] at hg ⊢
    simpa using hg
  | m + 1, H, hH, g, hg => by
    classical
    obtain ⟨H', hH', hfib⟩ := hH
    set P := MvPolynomial.finSuccEquiv k m g with hP
    have hP0 : P ≠ 0 := by
      intro h0
      exact hg ((MvPolynomial.finSuccEquiv k m).injective (by rw [← hP, h0, map_zero]))
    have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    refine ⟨H' ∩ {a | MvPolynomial.eval a P.leadingCoeff ≠ 0},
      IsNestedHilbert.inter_eval_ne_zero m H' hH' _ hlc, ?_⟩
    rintro a ⟨haH, hac⟩
    have hQ : P.map (MvPolynomial.eval a) ≠ 0 := by
      intro h0
      apply hac
      have := congrArg (fun q => Polynomial.coeff q P.natDegree) h0
      simpa [Polynomial.coeff_map] using this
    obtain ⟨m', f, g', hg', hf, hsub⟩ :=
      (hfib a haH).diff_finite (Polynomial.finite_setOf_isRoot hQ)
    refine ⟨m', f, g', hg', hf, hsub.trans ?_⟩
    rintro t ⟨ht, htr⟩
    refine ⟨ht, ?_⟩
    show MvPolynomial.eval (Fin.cons t a : Fin (m + 1) → k) g ≠ 0
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    exact htr

/-- **Rational points over a basic open (sorried; small).**  If `ι : V ⟶ Spec k[x₁,…,xₙ]` is an
open immersion with `V` nonempty, there is `g ≠ 0` such that for every `a ∈ kⁿ` with `g(a) ≠ 0` the
chart point `ptOfCoords a` lifts to a rational point `v` of `V ⊆ ℙⁿ`.
Math: `V` contains a basic open `D(g)` (nonempty open of an irreducible affine scheme); the `k`-point
`a` of `Spec k[x]` with `g(a) ≠ 0` lies in `D(g)`; lift through the open immersion. -/
theorem exists_basic_open_points {n : ℕ} {V : Scheme.{u}}
    (ι : V ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) k))) [IsOpenImmersion ι] [Nonempty V] :
    ∃ g : MvPolynomial (Fin n) k, g ≠ 0 ∧ ∀ a : Fin n → k, MvPolynomial.eval a g ≠ 0 →
      ∃ v : RatPt ((ι ≫ KLOS.Ji.chart k n) ≫ Pn.toSpec k n),
        v.1 ≫ (ι ≫ KLOS.Ji.chart k n) = ptOfCoords a := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have hopen : IsOpen (Set.range ι.base) := ι.isOpenEmbedding.isOpen_range
  obtain ⟨_, ⟨g, rfl⟩, hxg, hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := MvPolynomial (Fin n) k)).exists_subset_of_mem_open
      (a := (ι.base x : PrimeSpectrum (MvPolynomial (Fin n) k)))
      (show (ι.base x : PrimeSpectrum (MvPolynomial (Fin n) k)) ∈ Set.range ι.base from ⟨x, rfl⟩)
      hopen
  refine ⟨g, ?_, fun a ha => ?_⟩
  · rintro rfl
    exact hxg (by simp)
  · set ev : MvPolynomial (Fin n) k →+* k := MvPolynomial.eval a with hev
    have hrange : Set.range (Spec.map (CommRingCat.ofHom ev)).base ⊆ Set.range ι.base := by
      rintro _ ⟨z, rfl⟩
      refine hsub ?_
      show g ∉ (PrimeSpectrum.comap ev z).asIdeal
      intro hg
      apply ha
      have hz : z.asIdeal = ⊥ := by
        haveI := z.isPrime
        exact Ideal.eq_bot_of_prime z.asIdeal
      have : ev g ∈ z.asIdeal := hg
      rw [hz] at this
      simpa using this
    let l := IsOpenImmersion.lift ι (Spec.map (CommRingCat.ofHom ev)) hrange
    have hl : l ≫ ι = Spec.map (CommRingCat.ofHom ev) := IsOpenImmersion.lift_fac _ _ _
    refine ⟨⟨l, ?_⟩, ?_⟩
    · rw [← Category.assoc, ← Category.assoc, hl, Category.assoc, KLOS.Ji.chart_comp,
        ← Spec.map_comp]
      convert Spec.map_id (CommRingCat.of k)
      refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
      simp [hev]
    · show l ≫ ι ≫ KLOS.Ji.chart k n = Spec.map (CommRingCat.ofHom (MvPolynomial.eval a)) ≫ _
      rw [← Category.assoc, hl]

/-- **Sections over `ℙⁿ` (sorried; medium).**  This is the construction part of
`neron_core_step_K` (`NeronPnExt.lean`), with the induction hypothesis not yet applied:
there is a family `T_V → V ⊆ ℙⁿ` (the pullback of `T → U` along a section `s : V → U` of the
projection from the point at infinity, obtained by spreading out a good point of the generic line
`genericLine hk hn h`), such that a good point `v ∈ V` over `a ∈ kⁿ` yields a good point of `U` on the
line `ℓ_a`.  Math: `exists_section'` gives `s`, `σ`, `ιa`, and the fibre isomorphisms
`T_{s(v)} ≅ T_v` (clause `hfib`); the kernel computation `hker` of `neron_core_step_K`
(using `genericLine_ker_torsion_K`) shows `Ker(Pic T_K → Pic T_{V,K})` is torsion, hence
`s(v)` is good if `v` is.  That `s(v)` lies over `(τ, a)` follows from `hs1 : s ≫ gj0 ≫ specPr = ι`
in `exists_section'`. -/
theorem exists_section_family [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K] {n : ℕ} (hn : 1 ≤ n) {U T : Scheme.{u}}
    {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) :
    ∃ (V Ta : Scheme.{u}) (ι : V ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) k)))
      (_ : IsOpenImmersion ι) (πa : Ta ⟶ V),
      SettingPn k n V Ta (ι ≫ KLOS.Ji.chart k n) πa ∧
      (∀ x : V.picardGroup, IsOfFinAddOrder x) ∧
      ∀ (a : Fin n → k) (v : RatPt ((ι ≫ KLOS.Ji.chart k n) ≫ Pn.toSpec k n)),
        v.1 ≫ (ι ≫ KLOS.Ji.chart k n) = ptOfCoords a →
        SpecKerTorsionK ((ι ≫ KLOS.Ji.chart k n) ≫ Pn.toSpec k n) πa v K →
        ∃ (t₀ : k) (u : RatPt (j ≫ Pn.toSpec k (n + 1))),
          u.1 ≫ j = ptOfCoords (Fin.cons t₀ a : Fin (n + 1) → k) ∧
          SpecKerTorsionK (j ≫ Pn.toSpec k (n + 1)) π u K := by
  haveI := h.isOpenImmersion
  have hPicK : ∀ x : (bcK K (j ≫ Pn.toSpec k (n + 1))).picardGroup, IsOfFinAddOrder x :=
    picU_torsion_baseChange K (by omega) hPic
  set G := genericLine hk hn h with hG
  letI : Algebra G.K (FractionRing (MvPolynomial (Fin n) K)) := fracAlgebra k K n
  obtain ⟨a, ha⟩ : ∃ a : RatPt (G.j1 ≫ P1.toSpec G.K),
      SpecKerTorsionK (G.j1 ≫ P1.toSpec G.K) G.π1 a (FractionRing (MvPolynomial (Fin n) K)) :=
    (neron_torsion_descent G.essFiniteType (FractionRing (MvPolynomial (Fin n) K))
      G.setting).nonempty
  obtain ⟨V, Ta, ja, πa, sa, σ, ιa, hS, hPicV, hpb, hcomm, hfib, hsa, hιa, ι, hι, hja, gs, hgs1,
    hgs2⟩ := exists_section_strong hk hn h a
  subst hja
  haveI := hι
  refine ⟨V, Ta, ι, hι, πa, hS, hPicV, fun a₀ v hv hgood => ?_⟩
  obtain ⟨u, hu, e, he⟩ := hfib v
  have hσ : σ ≫ π ≫ j ≫ Pn.toSpec k (n + 1) = πa ≫ (ι ≫ KLOS.Ji.chart k n) ≫ Pn.toSpec k n := by
    rw [← hsa, ← Category.assoc, hpb.w, Category.assoc]
  -- the coordinates of `u`
  have hv' : v.1 ≫ ι = Spec.map (CommRingCat.ofHom (MvPolynomial.eval a₀)) := by
    rw [← cancel_mono (KLOS.Ji.chart k n)]
    rw [Category.assoc]; exact hv
  obtain ⟨t₀, ht₀⟩ := exists_chartR_pt a₀ (v.1 ≫ gs) (by rw [Category.assoc, hgs2]; exact hv')
  have hcoord : u.1 ≫ j = ptOfCoords (Fin.cons t₀ a₀ : Fin (n + 1) → k) := by
    rw [hu, Category.assoc, ← hgs1, ← Category.assoc, ht₀]
  refine ⟨t₀, u, hcoord, ?_⟩
  have hker : ∀ z : (bcK K (π ≫ j ≫ Pn.toSpec k (n + 1))).picardGroup,
      pullbackPicardHom (bcMap K σ hσ) z = 0 → IsOfFinAddOrder z := by
    intro z hz
    have hε : ιa ≫ πa ≫ (ι ≫ KLOS.Ji.chart k n) ≫ Pn.toSpec k n = fibreStructure G.π1 a.1 ≫
        specExt k (FractionRing (MvPolynomial (Fin n) k)) := hιa
    let ε := bcGen (k := k) (k₁ := FractionRing (MvPolynomial (Fin n) k)) (K := K)
      (K₁ := FractionRing (MvPolynomial (Fin n) K)) ιa hε
    have hcomp : fibreKι (G.j1 ≫ P1.toSpec G.K) G.π1 a.1 a.2
        (FractionRing (MvPolynomial (Fin n) K)) ≫ muK K hk hn h = ε ≫ bcMap K σ hσ := by
      rw [fibreKι_eq_bcMap]
      exact bcMap_bcGen_eq (k₁ := FractionRing (MvPolynomial (Fin n) k))
        (K₁ := FractionRing (MvPolynomial (Fin n) K)) (K := K) (fibreι G.π1 a.1)
        (fibreι_comp (G.j1 ≫ P1.toSpec G.K) G.π1 a.1 a.2) G.ρ (genericLine_struct hk hn h) ιa hε
        σ hσ hcomm.symm
    have hw : IsOfFinAddOrder (pullbackPicardHom (muK K hk hn h) z) := by
      refine ha _ ?_
      exact pic_chain _ _ _ _ hcomp z hz
    exact genericLine_ker_torsion_K K hk hn h hPicK z hw
  intro x hx
  have heS : e.hom ≫ fibreStructure π u.1 = fibreStructure πa v.1 := by
    rw [← fibreι_comp (j ≫ Pn.toSpec k (n + 1)) π u.1 u.2, ← Category.assoc, he, Category.assoc (fibreι πa v.1) σ,
      hσ, fibreι_comp ((ι ≫ KLOS.Ji.chart k n) ≫ Pn.toSpec k n) πa v.1 v.2]
  let eK := bcMap K e.hom heS
  have h1 : fibreKι ((ι ≫ KLOS.Ji.chart k n) ≫ Pn.toSpec k n) πa v.1 v.2 K ≫ bcMap K σ hσ =
      eK ≫ fibreKι (j ≫ Pn.toSpec k (n + 1)) π u.1 u.2 K := by
    rw [fibreKι_eq_bcMap, fibreKι_eq_bcMap, bcMap_comp, bcMap_comp]
    exact bcMap_congr K he.symm _ _
  have hy : pullbackPicardHom (fibreKι ((ι ≫ KLOS.Ji.chart k n) ≫ Pn.toSpec k n) πa v.1 v.2 K)
      (pullbackPicardHom (bcMap K σ hσ) x) = 0 := by
    exact pic_chain _ _ _ _ h1 x hx
  obtain ⟨N, hN, hNz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hgood _ hy)
  refine isOfFinAddOrder_of_nsmul hN (hker _ ?_)
  rw [map_nsmul]; exact hNz

/-- **Line goodness from the induction hypothesis.**  For `a` in a nested Hilbert set `H' ⊆ kⁿ` the
line `ℓ_a` contains a rational point `u₀` of `U` that is good over `K`. -/
theorem exists_good_point_on_lines [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K] {n : ℕ} (hn : 1 ≤ n) (IH : NTDmStmt k K n)
    {U T : Scheme.{u}} {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) :
    ∃ H' : Set (Fin n → k), IsNestedHilbert k n H' ∧ ∀ a ∈ H',
      ∃ (t₀ : k) (u₀ : RatPt (j ≫ Pn.toSpec k (n + 1))),
        u₀.1 ≫ j = ptOfCoords (Fin.cons t₀ a : Fin (n + 1) → k) ∧
        SpecKerTorsionK (j ≫ Pn.toSpec k (n + 1)) π u₀ K := by
  obtain ⟨V, Ta, ι, hι, πa, hS, hPicV, hsec⟩ := exists_section_family hk K hn h hPic
  haveI := hι
  haveI : Nonempty V := hS.nonempty
  obtain ⟨H'', hH'', hgood⟩ := IH hS hPicV
  obtain ⟨g, hg, hgpt⟩ := exists_basic_open_points ι
  refine ⟨H'' ∩ {a | MvPolynomial.eval a g ≠ 0},
    IsNestedHilbert.inter_eval_ne_zero n H'' hH'' g hg, ?_⟩
  rintro a ⟨haH, hga⟩
  obtain ⟨v, hv⟩ := hgpt a hga
  exact hsec a v hv (hgood a haH v hv)

/-- **The line `ℓ_a` as a `SettingPn k 1` (sorried; medium).**  For `a ∈ kⁿ` such that `ℓ_a` meets
`U` in a rational point, the pullback of `T → U` to `U ∩ ℓ_a ⊆ 𝔸¹ ⊆ ℙ¹` is a `SettingPn k 1`
(with `Pic` torsion since `U ∩ ℓ_a` is an open of `𝔸¹`), together with a map `ρ : T_{ℓ_a} → T` and
a dictionary between rational points of `U` over `(t, a)` and of `U ∩ ℓ_a` over the chart point `t`,
compatible on fibres.  Math: copy of `gsetting` (`NeronLines/Construction.lean`) with
`Spec k(x)[X] → Spec k[x][X]` replaced by `Spec k[X] → Spec k[x][X]` (evaluation at `a`):
`Ua := U ×_{ℙⁿ⁺¹} 𝔸¹` via `Spec.map (aeval (Fin.cons X (C ∘ a))) ≫ chart k (n+1)`, `Ta := T ×_U Ua`,
`ja : Ua ⟶ 𝔸¹ ⟶ ℙ¹` (non-surjective since it lands in the chart; open immersion; nonempty by the
rational point; smooth/projective/connected by `FamCurve.of_isPullback`). -/
theorem line_setting {n : ℕ} {U T : Scheme.{u}} {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U}
    (h : SettingPn k (n + 1) U T j π) (a : Fin n → k) (t₀ : k)
    (u₀ : RatPt (j ≫ Pn.toSpec k (n + 1)))
    (hu₀ : u₀.1 ≫ j = ptOfCoords (Fin.cons t₀ a : Fin (n + 1) → k)) :
    ∃ (Ua Ta : Scheme.{u}) (ja : Ua ⟶ Pn k 1) (πa : Ta ⟶ Ua) (ρ : Ta ⟶ T),
      ρ ≫ π ≫ j ≫ Pn.toSpec k (n + 1) = πa ≫ ja ≫ Pn.toSpec k 1 ∧
      SettingPn k 1 Ua Ta ja πa ∧ (∀ x : Ua.picardGroup, IsOfFinAddOrder x) ∧
      ∀ (t : k) (u : RatPt (j ≫ Pn.toSpec k (n + 1))),
        u.1 ≫ j = ptOfCoords (Fin.cons t a : Fin (n + 1) → k) →
        ∃ (u' : RatPt (ja ≫ Pn.toSpec k 1)), u'.1 ≫ ja = ptOfCoords (fun _ : Fin 1 => t) ∧
          ∃ e : fibre πa u'.1 ≅ fibre π u.1, e.hom ≫ fibreι π u.1 = fibreι πa u'.1 ≫ ρ :=
  line_setting_aux h a t₀ u₀ hu₀

/-- Transfer of the kernel conditions along a map of families `ρ : T' → T` and a compatible
isomorphism of fibres `e : T'_{u'} ≅ T_u`. -/
theorem fibre_transfer {U T U' T' : Scheme.{u}} (K : Type u) [Field K] [Algebra k K]
    {p : U ⟶ Spec (.of k)} {p' : U' ⟶ Spec (.of k)} {π : T ⟶ U} {π' : T' ⟶ U'} (ρ : T' ⟶ T)
    (hρ : ρ ≫ π ≫ p = π' ≫ p') (u : RatPt p) (u' : RatPt p') (e : fibre π' u'.1 ≅ fibre π u.1)
    (he : e.hom ≫ fibreι π u.1 = fibreι π' u'.1 ≫ ρ) :
    (∀ z : (bcK K (π ≫ p)).picardGroup, pullbackPicardHom (fibreKι p π u.1 u.2 K) z = 0 →
      pullbackPicardHom (fibreKι p' π' u'.1 u'.2 K) (pullbackPicardHom (bcMap K ρ hρ) z) = 0) ∧
    (∀ z : (bcK K (π ≫ p)).picardGroup, pullbackPicardHom (bcMap K ρ hρ) z = 0 →
      pullbackPicardHom (fibreKι p π u.1 u.2 K) z = 0) := by
  have hfU := fibreι_comp p π u.1 u.2
  have hfU' := fibreι_comp p' π' u'.1 u'.2
  have heS : e.hom ≫ Spec.fibreStructure π u.1 = Spec.fibreStructure π' u'.1 := by
    rw [← hfU, ← hfU', ← Category.assoc, he, Category.assoc, hρ]
  have heS' : e.inv ≫ Spec.fibreStructure π' u'.1 = Spec.fibreStructure π u.1 := by
    rw [← heS, e.inv_hom_id_assoc]
  constructor
  · intro z hz
    have h1 : fibreKι p' π' u'.1 u'.2 K ≫ bcMap K ρ hρ =
        bcMap K e.hom heS ≫ fibreKι p π u.1 u.2 K := by
      rw [fibreKι_eq_bcMap, fibreKι_eq_bcMap, bcMap_comp, bcMap_comp]
      exact bcMap_congr K he.symm _ _
    exact (pic_chain _ _ _ _ h1 z hz)
  · intro z hz
    have h2 : bcMap K e.inv heS' ≫ fibreKι p' π' u'.1 u'.2 K ≫ bcMap K ρ hρ =
        fibreKι p π u.1 u.2 K := by
      rw [fibreKι_eq_bcMap, fibreKι_eq_bcMap, ← Category.assoc, bcMap_comp, bcMap_comp]
      exact bcMap_congr K (by rw [Category.assoc, ← he, e.inv_hom_id_assoc]) _ _
    rw [← h2, pullbackPicardHom_comp_apply, pullbackPicardHom_comp_apply, hz, map_zero,
      map_zero]

/-- **Induction step on lines.**  `NTDmStmt k K n → NTDmStmt k K (n+1)` for `n ≥ 1`; see the plan
at the top of the file. -/
theorem neron_torsion_descent_step [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K] {n : ℕ} (hn : 1 ≤ n)
    (IH : NTDmStmt k K n) : NTDmStmt k K (n + 1) := by
  intro U T j π h hPic
  obtain ⟨H', hH', hgood⟩ := exists_good_point_on_lines hk K hn IH h hPic
  classical
  have key : ∀ a ∈ H', ∃ Ha : Set k, IsHilbertSet Ha ∧ ∀ t ∈ Ha,
      ∀ u : RatPt (j ≫ Pn.toSpec k (n + 1)), u.1 ≫ j = ptOfCoords (Fin.cons t a : Fin (n + 1) → k) →
        SpecKerTorsionK (j ≫ Pn.toSpec k (n + 1)) π u K := by
    intro a ha
    obtain ⟨t₀, u₀, hu₀, hg₀⟩ := hgood a ha
    obtain ⟨Ua, Ta, ja, πa, ρ, hρ, hS, hPicL, hpts⟩ := line_setting h a t₀ u₀ hu₀
    obtain ⟨Ha, hHa, hgoodL⟩ := neron_torsion_descent_hilbert_one hk K hS hPicL
    obtain ⟨u₀', hu₀', e₀, he₀⟩ := hpts t₀ u₀ hu₀
    refine ⟨Ha, hHa, fun t ht u hu z hz => ?_⟩
    obtain ⟨u', hu', e, he⟩ := hpts t u hu
    obtain ⟨T1, -⟩ := fibre_transfer K ρ hρ u u' e he
    have hw := hgoodL t ht u' hu' _ (T1 z hz)
    obtain ⟨N, hN, hNz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hw
    refine isOfFinAddOrder_of_nsmul hN (hg₀ _ ?_)
    obtain ⟨-, T2⟩ := fibre_transfer K ρ hρ u₀ u₀' e₀ he₀
    refine T2 _ ?_
    rw [map_nsmul]; exact hNz
  choose! Ha hHa hkey using key
  refine ⟨{c | Fin.tail c ∈ H' ∧ c 0 ∈ Ha (Fin.tail c)}, ⟨H', hH', fun a ha => ?_⟩, ?_⟩
  · obtain ⟨m, f, g, hg, hf, hsub⟩ := hHa a ha
    refine ⟨m, f, g, hg, hf, hsub.trans ?_⟩
    intro t ht
    simpa using And.intro ha ht
  · intro c hc u hu
    have hc' : (Fin.cons (c 0) (Fin.tail c) : Fin (n + 1) → k) = c := Fin.cons_self_tail c
    rw [← hc'] at hu
    exact hkey _ hc.1 _ hc.2 u hu

/-- Base case `m = 1` of `NTDmStmt` from the one-variable Hilbert-set NTD. -/
theorem ntdmStmt_one [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K] : NTDmStmt k K 1 := by
  intro U T j π h hPic
  obtain ⟨H₁, hH₁, hgood⟩ := neron_torsion_descent_hilbert_one hk K h hPic
  refine ⟨{a | a 0 ∈ H₁}, ⟨Set.univ, ⟨fun i => i.elim0, trivial⟩, ?_⟩, ?_⟩
  · intro a _
    have e : {t : k | (Fin.cons t a : Fin 1 → k) ∈ {a : Fin 1 → k | a 0 ∈ H₁}} = H₁ := by
      ext t; simp
    rw [e]; exact hH₁
  · intro a ha u hu
    have : a = fun _ => a 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [this] at hu
    exact hgood _ ha u hu

/-- `NTDmStmt k K m` for all `m ≥ 1`. -/
theorem ntdmStmt [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K] {m : ℕ} (hm : 1 ≤ m) : NTDmStmt k K m := by
  induction m, hm using Nat.le_induction with
  | base => exact ntdmStmt_one hk K
  | succ n hn ih => exact neron_torsion_descent_step hk K hn ih

end KLOS.Descent

end
