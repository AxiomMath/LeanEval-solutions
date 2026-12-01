module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExt.BCFacts2

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Ji, field-extension step (part 5): Néron, dense forms, Bertini, admissible families, final theorem
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Neron

universe u

namespace KLOS.Ji

namespace Ext

/-! ### Néron over `ℙᵐ` for an arbitrary extension (copy of `DescentNTD.neron_specialization_Pn_ext`)

Duplicated here (with primes) because `DescentNTD.lean` imports this file's consumers; the
statement and proof are those of `KLOS.Ji.neron_specialization_Pn_ext`. -/

section NeronExtCopy

open KLOS.Descent

variable {k : Type u} [Field k] {U T : Scheme.{u}} {m : ℕ}

theorem ptOfCoords_comp' (a : Fin m → k) : ptOfCoords a ≫ Pn.toSpec k m = 𝟙 _ := by
  unfold ptOfCoords
  rw [Category.assoc, chart_comp, ← Spec.map_comp]
  convert Spec.map_id (CommRingCat.of k) using 2
  ext r
  simp

theorem comap_eval_mem_basicOpen' (a : Fin m → k) (g : MvPolynomial (Fin m) k)
    (hg : MvPolynomial.eval a g ≠ 0) (y : PrimeSpectrum k) :
    PrimeSpectrum.comap (MvPolynomial.eval a) y ∈ PrimeSpectrum.basicOpen g := by
  have hy : y.asIdeal = ⊥ := Ideal.eq_bot_of_prime y.asIdeal
  rw [PrimeSpectrum.mem_basicOpen]
  show g ∉ Ideal.comap (MvPolynomial.eval a) y.asIdeal
  rw [hy, Ideal.mem_comap, Ideal.mem_bot]
  exact hg

theorem ptOfCoords_base' (a : Fin m → k) (y : Spec (CommRingCat.of k)) :
    (ptOfCoords a).base y =
      (chart k m).base (PrimeSpectrum.comap (MvPolynomial.eval a) y : PrimeSpectrum _) := by
  unfold ptOfCoords
  rw [Scheme.Hom.comp_base, TopCat.comp_app]
  rfl

/-- **Néron over `ℙᵐ` for an arbitrary extension `K ⊇ k`** (the analogue of `neron_specialization_Pn`
with `SpecKerTorsionK`): every nonempty open `W ⊆ U` contains a rational point `u` such that
`Ker(Pic T_K → Pic T_{u,K})` is torsion.  Derived from `neron_torsion_descent_Pm`. -/
theorem neron_specialization_Pn_ext' [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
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
    have h1 := comap_eval_mem_basicOpen' a g hga y
    rw [ptOfCoords_base']
    exact hgZ h1
  obtain ⟨u0, hu0⟩ : ∃ u0 : Spec (CommRingCat.of k) ⟶ W.toScheme, u0 ≫ W.ι ≫ j = ptOfCoords a :=
    ⟨IsOpenImmersion.lift (W.ι ≫ j) (ptOfCoords a) hrange, IsOpenImmersion.lift_fac _ _ _⟩
  have hu1 : (u0 ≫ W.ι) ≫ j = ptOfCoords a := by rw [Category.assoc]; exact hu0
  have hu2 : (u0 ≫ W.ι) ≫ j ≫ Pn.toSpec k m = 𝟙 _ := by
    rw [← Category.assoc, hu1, ptOfCoords_comp']
  refine ⟨⟨u0 ≫ W.ι, hu2⟩, ?_, hgood a haH _ hu1⟩
  rintro _ ⟨y, rfl⟩
  rw [Scheme.Hom.comp_base, TopCat.comp_app]
  exact (u0.base y).2


end NeronExtCopy

section DenseFormsExt

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {m : ℕ}

/-- **`exists_dense_forms` with Néron over an arbitrary extension `K`**: the good rational points
are those with `SpecKerTorsionK`. -/
theorem exists_dense_forms_ext [Infinite k] [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K]
    (hm : 1 ≤ m) {U T : Scheme.{u}} {j : U ⟶ Pn k m} {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x)
    {V : Type*} [AddCommGroup V] [Module k V] (V₀ : Submodule k V) (σ : Fin (m + 1) → V)
    (hli : LinearIndependent k σ) (hsp : Submodule.span k (Set.range σ) = V₀) :
    ∃ D : Set (Module.Dual k V₀), IsDenseSet (k := k) D ∧
      ∀ φ ∈ D, ∃ (u : RatPt (j ≫ Pn.toSpec k m)) (c₀ : Fin (m + 1) → k),
        KLOS.Descent.SpecKerTorsionK (j ≫ Pn.toSpec k m) π u K ∧
          IsCoordsOf c₀ (ratPtOfOpen j u) ∧
        ∀ s : V₀, φ s = 0 → ∃ l : Fin (m + 1) → k,
          (s : V) = ∑ i, l i • σ i ∧ ∑ i, l i * c₀ i = 0 := by
  classical
  subst hsp
  haveI := hS.isOpenImmersion
  obtain ⟨y₀⟩ := hS.nonempty
  set D₀ : Set (RatPt (Pn.toSpec k m)) :=
    {v | ∃ u : RatPt (j ≫ Pn.toSpec k m),
      KLOS.Descent.SpecKerTorsionK (j ≫ Pn.toSpec k m) π u K ∧ v = ratPtOfOpen j u} with hD₀
  have hdense := dense_cone_of_dense_points D₀ (by
    intro W hW
    have hg := genericPt_mem_of_nonempty W hW
    have hr : (genericPt : Pn k m) ∈ Set.range j.base := by
      have := genericPt_mem_of_nonempty (m := m) (j.opensRange) ⟨⟨j.base y₀, y₀, rfl⟩⟩
      exact this
    obtain ⟨y, hy⟩ := hr
    haveI : Nonempty (j ⁻¹ᵁ W) := ⟨⟨y, by
      show j.base y ∈ W
      rw [hy]; exact hg⟩⟩
    obtain ⟨u, hu, hker⟩ := neron_specialization_Pn_ext' hk K hm hS hPic (j ⁻¹ᵁ W)
    refine ⟨ratPtOfOpen j u, ⟨u, hker, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hu ⟨x, rfl⟩)
  let b := Module.Basis.span hli
  let e : Module.Dual k (Submodule.span k (Set.range σ)) ≃ₗ[k] (Fin (m + 1) → k) :=
    b.dualBasis.equivFun
  refine ⟨e ⁻¹' _, isDenseSet_preimage_equiv e hdense, ?_⟩
  intro φ hφ
  obtain ⟨v, ⟨u, hu, rfl⟩, c₀, hc₀, l₀, hl₀, hφc⟩ := hφ
  refine ⟨u, c₀, hu, hc₀, fun s hs => ⟨fun i => b.repr s i, ?_, ?_⟩⟩
  · have := congrArg Subtype.val (b.sum_repr s)
    simpa [b, Submodule.coe_sum] using this.symm
  · have hφi : ∀ i, φ (b i) = l₀ * c₀ i := by
      intro i
      have := congrFun hφc i
      simpa [e, b] using this
    have h1 : φ s = ∑ i, b.repr s i * (l₀ * c₀ i) := by
      calc φ s = φ (∑ i, b.repr s i • b i) := by rw [b.sum_repr]
        _ = _ := by simp only [map_sum, map_smul, hφi, smul_eq_mul]
    rw [hs] at h1
    have h2 : l₀ * ∑ i, b.repr s i * c₀ i = 0 := by
      rw [Finset.mul_sum, ← h1.symm.trans (by rfl : (0:k) = 0)]
      refine Finset.sum_congr rfl fun i _ => by ring
    exact (mul_eq_zero.1 h2).resolve_left hl₀

end DenseFormsExt

section BertiniExt

variable {X : Scheme.{u}} {k : Type u} [Field k]
variable [IsIntegral X] [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)}
  (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀] {d : ℕ}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]
variable (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))

/-- **Bertini-good sections, geometric form** (the base-change-stable variant of `BertiniGood`):
`Z(s)` is an `NPVar` (so geometrically integral and normal, hence `Z(s)_K` is again integral and
normal for every extension `K`), of dimension `dim X - 1 ≥ 1`, the codimension-one points of `Z(s)`
map to *regular* points of `X` (this implies the Cartier condition of `BertiniGood`, and unlike it
survives field extension), and there is a finitely supported divisor `H` of the class of
`L = L₀^d` missing the generic point of `Z(s)`. -/
def BertiniGoodExt (f : X ⟶ Spec (.of k)) (s : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) : Prop :=
  let Z := (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ)) s)
  ∃ (_ : IsIntegral Z.subscheme) (_ : IsLocallyNoetherian Z.subscheme),
    NPVar Z.subscheme k (Z.subschemeι ≫ f) ∧
    topologicalKrullDim X = topologicalKrullDim Z.subscheme + 1 ∧
    1 ≤ topologicalKrullDim Z.subscheme ∧
    (∀ w : CodimOne Z.subscheme, IsRegPt (Z.subschemeι w.1)) ∧
    ∃ H : Div X, HasDivClass (tensorPowModule X L₀ (d : ℤ)) H ∧ H.IsFin ∧
      Z.subschemeι (genericPoint Z.subscheme) ∉ H.supp

/-- **Codimension-one points of a general `Z(s)` map to regular points of `X`** (the content of
the proof of `hCart_generic`: `Sing X ∩ Z(s)` has coheight `≥ 3` while codimension-one points of
`Z(s)` have coheight `2`).  Verbatim the proof of `hCart_generic`, with its last step
(`isCartierAt_of_isRegPt`) removed. -/
theorem exists_regAlongZ_generic [Infinite k] [CharZero k] [IsProper f] (hX : NPVar X k f)
    (hdim : 3 ≤ topologicalKrullDim X) (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (hV : ContainsVeronese f L₀ d V)
    (B₀ : Set V) (hB₀ : IsGenericSet (k := k) B₀)
    (hint : ∀ s ∈ B₀, IsIntegral (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
      ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subscheme) :
    ∃ B : Set V, IsGenericSet (k := k) B ∧ B ⊆ B₀ ∧ ∀ s ∈ B,
      let Z := (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
        ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)))
      ∀ w : CodimOne Z.subscheme, IsRegPt (Z.subschemeι w.1) := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian X := {}
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  haveI : (tensorPowModule X L₀ (d : ℤ)).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ _
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) := by
    have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f)
      (tensorPowModule X L₀ (d : ℤ))
    exact LinearEquiv.finiteDimensional
      (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm
  haveI : FiniteDimensional k V := inferInstance
  obtain ⟨S, hS, hnreg⟩ := KLOS.exists_singLocus_aux hX
  obtain ⟨T, hTS, hTcov⟩ := exists_finset_generic_cover S hS.1
  let T' : Finset X := insert (genericPoint X) T
  let M := tensorPowModule X L₀ (d : ℤ)
  let W : X → Submodule k V := fun x => (vanAt f M x).comap V.subtype
  have hW : ∀ x : X, IsGenericSet (k := k) ((W x : Set V)ᶜ) := fun x => by
    exact isGenericSet_compl_of_ne_top _ (hV.vanAt_comap_ne_top (show 1 ≤ d by omega) x)
  have hB1 : IsGenericSet (k := k) (⋂ x ∈ T', ((W x : Set V)ᶜ)) :=
    isGenericSet_biInter_finset T' _ fun x _ => hW x
  refine ⟨_, KLOS.Lefschetz.IsGenericSet.inter hB1 hB₀, Set.inter_subset_right, ?_⟩
  rintro s ⟨hs1, hs0⟩
  have hs1' : ∀ x ∈ T', s ∉ W x := fun x hx => by
    have := Set.mem_iInter₂.1 hs1 x hx
    exact this
  intro Z w
  haveI hZint : IsIntegral Z.subscheme := hint s hs0
  by_contra hnr
  have hZ : Z = Stacks.Divisors.zeroScheme X M ((s : V).1 : Γ(M, ⊤)) := rfl
  have hs1'' : ∀ x ∈ T', x ∉ KLOS.Bertini.zeroLocus M ((s : V).1 : Γ(M, ⊤)) := fun x hx =>
    notMem_zeroLocus_of_notMem_vanAt f M x _ (hs1' x hx)
  have hsne : ((s : V).1 : Γ(M, ⊤)) ≠ 0 := fun h0 => by
    apply hs1' (genericPoint X) (Finset.mem_insert_self _ _)
    show (s : V).1 ∈ vanAt f M (genericPoint X)
    have : (s : V).1 = 0 := h0
    rw [this]; exact Submodule.zero_mem _
  obtain ⟨m, hm⟩ := AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast_of_isProper k f ⟨genericPoint X⟩
  have hm3 : 3 ≤ m := by
    have := hdim
    rw [hm] at this
    exact_mod_cast this
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  have hc := coheight_zeroScheme_codimOne (f := f) M ((s : V).1 : Γ(M, ⊤)) hsne Z hZ
    (e := e) (by omega) hm w
  obtain ⟨η, hη, hηsp⟩ := hTcov _ (hnreg _ hnr)
  have h2 : 2 ≤ coheight η := hS.2 η (hTS η hη)
  have hne : η ≠ Z.subschemeι w.1 := by
    intro h
    apply hs1'' η (Finset.mem_insert_of_mem hη)
    rw [h]
    show _ ∈ ((Stacks.Divisors.zeroScheme X M ((s : V).1 : Γ(M, ⊤))).support : Set X)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨w.1, rfl⟩
  have h3 := three_le_coheight_of_specializes hηsp hne h2
  rw [hc] at h3
  exact absurd h3 (by norm_num)

/-- **`NPVar` part of the Bertini-good condition** (`npvar_zeroScheme_generic`, as unfolded in
`bertiniNC_generic_aux`): `Z(s)` is an `NPVar` for `s` in a generic set. -/
theorem exists_npvar_generic [Infinite k] [IsProper f] (hX : NPVar X k f)
    (hdim : 3 ≤ topologicalKrullDim X) (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (hV : ContainsVeronese f L₀ d V) :
    ∃ B : Set V, IsGenericSet (k := k) B ∧ ∀ s ∈ B,
      NPVar (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
        ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subscheme k
        ((Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
        ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subschemeι ≫ f) := by
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) := by
    haveI : (tensorPowModule X L₀ (d : ℤ)).IsCoherent :=
      Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ _
    haveI : IsNoetherian X := {}
    have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f)
      (tensorPowModule X L₀ (d : ℤ))
    exact LinearEquiv.finiteDimensional
      (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm
  haveI : FiniteDimensional k V := inferInstance
  let M := tensorPowModule X L₀ (d : ℤ)
  have hamp : Scheme.Modules.IsAmple X M := isAmple_tpow_of_veryAmple' L₀ hL₀ (by omega)
  have hbpf : IsBasepointFree f M V := hV.isBasepointFree (show 1 ≤ d by omega)
  exact ⟨_, KLOS.Lefschetz.npvar_zeroScheme_generic hX
    ((by norm_num : (2 : WithBot ℕ∞) ≤ 3).trans hdim) M hamp V hbpf, fun s hs => hs⟩

/-- **Bertini-good sections, geometric form, form a generic set.** -/
theorem exists_bertiniGoodExt_generic [Infinite k] [CharZero k] [IsProper f] (hX : NPVar X k f)
    (hdim : 3 ≤ topologicalKrullDim X) (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (hV : ContainsVeronese f L₀ d V) :
    ∃ B : Set V, IsGenericSet (k := k) B ∧
      ∀ s ∈ B, BertiniGoodExt L₀ f ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) := by
  obtain ⟨B₀, hB₀, hNC⟩ := exists_bertiniGoodNC_generic L₀ V hX hdim hL₀ hd hV
  obtain ⟨B₁, hB₁, hNP⟩ := exists_npvar_generic L₀ V hX hdim hL₀ hd hV
  have hB01 := KLOS.Lefschetz.IsGenericSet.inter hB₀ hB₁
  obtain ⟨B, hB, hBB, hReg⟩ := exists_regAlongZ_generic L₀ V hX hdim hL₀ hd hV _ hB01
    (fun s hs => (hNC s hs.1).1)
  refine ⟨B, hB, fun s hs => ?_⟩
  obtain ⟨i1, i2, h1, h2, h3, h4, H⟩ := hNC s (hBB hs).1
  exact ⟨i1, i2, hNP s (hBB hs).2, h2, h3, hReg s hs, H⟩

end BertiniExt

section AdmissibleExt

variable {X : Scheme.{u}} {k : Type u} [Field k]
variable [IsIntegral X] [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)}
  (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀] {d : ℕ}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]
variable (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))

/-- **Irreducibility of preimages of prime divisors of `ℙᵐ_K`, for general tuples** (Ji, Lemma 2.13 /
`irreducible_fibre_over_divisor`, applied to the base change `X_K` over `K` and transferred to a
`k`-generic set of tuples).  `exists_generic_good_tuples` only gives irreducibility of the preimages
of the prime divisors of `ℙᵐ_k`; this is *not* enough over `K` (a divisor over `k` may split into
conjugate divisors over `K`).

Proof sketch: `X_K` is an `NPVar` of dimension `m + 1` with `L₀_K` very ample
(`npvar_bc`, `topologicalKrullDim_bc`); `exists_generic_good_tuples` for it gives a `K`-generic set
`S_K ⊆ (Γ(X_K, L_K))^{m+1}` of tuples whose normalised graph closures (in particular
`(X'_K, p_K, q_K)` of `isGraphClosure_bc`) have irreducible preimages of prime divisors of `ℙᵐ_K`.
Since `Γ(X_K, L_K) = Γ(X, L) ⊗_k K` (flat base change) the set
`{τ | τ_K ∈ S_K}` is `k`-generic (if `P = Σ cᵢ Pᵢ` with `cᵢ ∈ K` `k`-linearly independent and
`Pᵢ ∈ k[x]` vanishes on no point of `S_K^c`, then `P₁ ≠ 0` and `P₁(τ) ≠ 0 ⇒ P(τ) ≠ 0`). -/
theorem exists_generic_irreducible_fibres_bc [CharZero k] (K : Type u) [Field K] [Algebra k K]
    (hX : NPVar X k f) [IsProper f] {m : ℕ} (hm : 2 ≤ m)
    (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞)) (hL₀ : IsVeryAmpleModule f L₀)
    (hd : 2 ≤ d) (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (hV : ContainsVeronese f L₀ d V)
    [FiniteDimensional k V] :
    ∃ S : Set (Fin (m + 1) → V), IsGenericSet (k := k) S ∧ ∀ τ ∈ S,
      ∀ (X' : Scheme.{u}) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
        (hG : IsGraphClosure (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i)) f X' p q),
        ∀ y : projectiveSpaceOver m (Spec (.of K)), coheight y = 1 →
          IsIrreducible (qBC K q hG.over_k ⁻¹' closure {y}) := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨e, VK, ι, hfin, hVK, hspan, hι⟩ := BC.exists_bc_linSys (K := K) L₀ hX V hV
  have hXK := npvar_bc K hX
  haveI := hXK.isIntegral
  haveI := hXK.isLocallyNoetherian
  haveI := hXK.isProper
  haveI : FiniteDimensional K VK := hfin
  obtain ⟨SK, hSK, hSKp⟩ := exists_generic_good_tuples (L₀ := Lefschetz.bcModule f K L₀)
    (d := d) (f := Lefschetz.bcStruct f K) hXK hm
    (by rw [topologicalKrullDim_bc K hX]; exact hdim) hVK.veryAmple hd VK hVK
  let Φ : (Fin (m + 1) → V) →ₛₗ[algebraMap k K] (Fin (m + 1) → VK) :=
    { toFun := fun τ i => ι (τ i)
      map_add' := fun a b => by funext i; simp
      map_smul' := fun c a => by funext i; simp }
  have hsingle : ∀ (i : Fin (m + 1)) (v : VK), Pi.single i v ∈ Submodule.span K (Set.range Φ) := by
    intro i v
    have hv : v ∈ Submodule.span K (Set.range ι) := hspan ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact Submodule.subset_span ⟨Pi.single i s, by
        funext j
        by_cases h : j = i
        · subst h; simp [Φ]
        · simp [Φ, h]⟩
    | zero => simp
    | add x y _ _ hx hy => simpa [Pi.single_add] using Submodule.add_mem _ hx hy
    | smul a x _ hx => simpa [Pi.single_smul] using Submodule.smul_mem _ a hx
  obtain ⟨Sk, hSk, hSkp⟩ := exists_generic_good_tuples (L₀ := L₀) (d := d) hX hm hdim hL₀ hd V hV
  refine ⟨Φ ⁻¹' SK ∩ Sk, KLOS.Lefschetz.IsGenericSet.inter
    (BC.isGenericSet_preimage_of_span Φ ?_ hSK) hSk, ?_⟩
  · refine top_unique fun t _ => ?_
    rw [← Finset.univ_sum_single t]
    exact Submodule.sum_mem _ fun i _ => hsingle i (t i)
  · rintro τ ⟨hτ, hτk⟩ X' p q hG y hy
    haveI := hX.isIntegral
    haveI := hX.isLocallyNoetherian
    have hU : (baseFreeOpen (L := tensorPowModule X L₀ (d : ℤ)) (fun i => KLOS.Bertini.sec (τ i)) :
        Set X).Nonempty :=
      baseFreeOpen_nonempty_of_finite hX (by rw [hdim]; norm_cast; omega) (hSkp τ hτk).2.1
    have hGK := isGraphClosure_bc K hX hG hU
    have hGK' := BC.isGraphClosure_of_iso e _ hGK
    have hfun : (fun i => e.hom.app ⊤ (bcΓ K f _ (KLOS.Bertini.sec (τ i)))) =
        fun i => KLOS.Bertini.sec (Φ τ i) := funext fun i => (hι (τ i)).symm
    rw [hfun] at hGK'
    exact (hSKp (Φ τ) hτ).2.2.2.2 _ _ _ hGK' |>.1 y hy

/-- A subspace `V₀ = ⟨σ₀,…,σ_m⟩ ⊆ V` is **admissible over `K`** for the generic set `B`: as
`Admissible`, but with the base locus finite and the *geometric* irreducibility `hirrK` of the
preimages of prime divisors of `ℙᵐ_K` under `q_K` instead of the irreducibility over `k`. -/
def AdmissibleExt (K : Type u) [Field K] [Algebra k K] (B : Set V) (V₀ : Submodule k V) : Prop :=
  ∃ (m : ℕ) (σ : Fin (m + 1) → V) (X' : Scheme.{u}) (p : X' ⟶ X)
    (q : X' ⟶ projectiveSpaceOver m (Spec (.of k))) (_ : IsIntegral X') (_ : IsLocallyNoetherian X')
    (U T : Scheme.{u}) (j : U ⟶ Pn k m) (π : T ⟶ U) (ιT : T ⟶ X')
    (hG : IsGraphClosure (fun i => (σ i).1) f X' p q),
    1 ≤ m ∧ LinearIndependent k σ ∧ Submodule.span k (Set.range σ) = V₀ ∧
    (baseLocus (fun i => (σ i).1)).Finite ∧
    (∀ x ∈ baseLocus (fun i => (σ i).1), IsRegularLocalRing (X.presheaf.stalk x)) ∧
    SettingPn k m U T j π ∧ IsOpenImmersion ιT ∧ ιT ≫ q = π ≫ j ≫ (pnIso k m).hom ∧
    (∀ x : U.picardGroup, IsOfFinAddOrder x) ∧
    (∀ y : projectiveSpaceOver m (Spec (.of K)), coheight y = 1 →
      IsIrreducible (qBC K q hG.over_k ⁻¹' closure {y})) ∧
    IsGenericSet (k := k) {s : V₀ | (s : V) ∈ B}

/-- **(c1, over `K`) Existence of admissible subspaces**: as `exists_admissible_family`, with
`AdmissibleExt`. -/
theorem exists_admissible_family_ext [Infinite k] [CharZero k] (K : Type u) [Field K] [Algebra k K]
    [IsProper f] (hX : NPVar X k f)
    (hdim : 3 ≤ topologicalKrullDim X) (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (hV : ContainsVeronese f L₀ d V)
    (B : Set V) (hB : IsGenericSet (k := k) B) :
    ∃ G : Set (Submodule k V), (∀ V₀ ∈ G, AdmissibleExt L₀ V K B V₀) ∧
      IsDenseSet (k := k) (⋃ V₀ ∈ G, (V₀ : Set V)) := by
  obtain ⟨m, hm2, hdim'⟩ := exists_dim_succ hX hdim
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) :=
    KLOS.Lefschetz.finiteDimensional_globalSections' _
  haveI : FiniteDimensional k V := inferInstance
  obtain ⟨S, hS, hSg⟩ := exists_generic_good_tuples (L₀ := L₀) (d := d) hX hm2 hdim' hL₀ hd V hV
  obtain ⟨S', hS', hS'g⟩ := exists_generic_span_inter (m := m) B hB
  obtain ⟨S'', hS'', hS''g⟩ := exists_generic_irreducible_fibres_bc (L₀ := L₀) (d := d) K hX hm2 hdim'
    hL₀ hd V hV
  have hSS := KLOS.Lefschetz.IsGenericSet.inter (KLOS.Lefschetz.IsGenericSet.inter hS hS') hS''
  refine ⟨(fun τ => Submodule.span k (Set.range τ)) '' ((S ∩ S') ∩ S''), ?_, ?_⟩
  · rintro V₀ ⟨τ, ⟨⟨hτS, hτS'⟩, hτS''⟩, rfl⟩
    obtain ⟨hli, hfin, hreg, hdom, hcl⟩ := hSg τ hτS
    haveI : IsDominant (graphMap (L := tensorPowModule X L₀ (d : ℤ)) (fun i => (τ i).1) f) := hdom
    obtain ⟨X', p, q, hG, hqd, hfib⟩ := exists_graphClosure (L := tensorPowModule X L₀ (d : ℤ))
      (fun i => (τ i).1) hX (by omega) hdim' hfin hreg
    obtain ⟨hirr, U₀, hU₀, hconn⟩ := hcl X' p q hG
    haveI := hG.isIntegral
    haveI := hG.isProper_p
    haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
    haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (p ≫ f)
    haveI := hG.isProper_q
    obtain ⟨U, T, j, π, ιT, hS0, hιT, hcomm, hPic⟩ :=
      exists_settingPn hX (by omega) p q hG.isNormal hG.over_k hfib U₀ hU₀ hconn
    refine ⟨m, τ, X', p, q, hG.isIntegral, inferInstance, U, T, j, π, ιT, hG, ?_, hli, rfl, hfin,
      hreg, hS0, hιT, hcomm, hPic, hS''g τ hτS'' X' p q hG, hS'g τ hτS' hli⟩
    omega
  · have := isDenseSet_iUnion_span_range (k := k) _ (isDenseSet_of_isGenericSet hSS)
    simpa [Set.biUnion_image] using this

/-- **(c2, over `K`) Density of good sections inside an admissible subspace**: Néron over `ℙᵐ`
for the extension `K` (`neron_specialization_Pn_ext`) gives dense good rational points, hence
(`Coords`, L1) a dense set of sections vanishing on a good fibre, which are geometrically
Lefschetz-good by `lefschetzGood_of_goodFibre_ext`. -/
theorem dense_good_of_admissible_ext [Infinite k] [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K]
    [IsProper f] (hX : NPVar X k f) (hdim : 3 ≤ topologicalKrullDim X)
    (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (B : Set V)
    (hBg : ∀ s ∈ B, BertiniGoodExt L₀ f ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)))
    (V₀ : Submodule k V) (hV₀ : AdmissibleExt L₀ V K B V₀) :
    IsDenseSet (k := k) {s : V₀ |
      ∃ _ : NPVar (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
          ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subscheme k
        ((Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
          ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subschemeι ≫ f),
      GeomGood f K (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
        ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subschemeι} := by
  obtain ⟨m, σ, X', p, q, hI, hLN, U, T, j, π, ιT, hG, hm, hli, hspan, hfin, hBreg, hS, hιT, hcomm,
    hPic, hirrK, hgen⟩ := hV₀
  haveI : FiniteDimensional k V₀ := by
    rw [← hspan]; exact FiniteDimensional.span_of_finite k (Set.finite_range σ)
  have hfinrank : Module.finrank k V₀ = m + 1 := by
    rw [← hspan, finrank_span_eq_card hli]; simp
  obtain ⟨D, hD, hDp⟩ := exists_dense_forms_ext hk K hm hS hPic V₀ σ hli hspan
  have hker := isDenseSet_iUnion_ker (by omega) D hD
  refine (hgen.isDenseSet_inter hker).mono ?_
  rintro s ⟨hsB, hs⟩
  obtain ⟨φ, hφ, hsφ⟩ := Set.mem_iUnion₂.1 hs
  obtain ⟨u, c₀, hu, hc, hex⟩ := hDp φ hφ
  obtain ⟨l, hl1, hl2⟩ := hex s hsφ
  obtain ⟨g, hg⟩ := fibre_subset_zeroScheme_of_mem_ker L₀ V σ hG j hS ιT hιT hcomm u c₀ hc l hl2
  have hs' : ((s : V)) = ∑ i, l i • σ i := hl1
  haveI := hI
  haveI := hLN
  have key : ∀ t : Γ(tensorPowModule X L₀ (d : ℤ), ⊤), t = (∑ i, l i • σ i).1 →
      BertiniGoodExt L₀ f t →
      ∃ _ : NPVar (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ)) t).subscheme k
          ((Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ)) t).subschemeι ≫ f),
        GeomGood f K (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ)) t).subschemeι := by
    intro t ht hBt
    subst ht
    obtain ⟨hZi, hZn, hNP, hdim', hdim1, hReg, H, hH, hHfin, hξH⟩ := hBt
    haveI := hZi
    haveI := hZn
    exact ⟨hNP, lefschetzGood_of_goodFibre_ext K hX hdim hG hfin j hS ιT hιT hcomm hPic u hu _ hNP
      hdim' ⟨g, hg⟩ (isAmple_tpow_of_veryAmple L₀ hL₀ (by omega)) H hH hHfin hξH hdim1 hBreg hReg
      hirrK⟩
  exact key _ (congrArg Subtype.val hs') (hBg _ hsB)

/-- **Good subspaces, over `K`**: there is a family `G` of subspaces of `V` with dense union such
that in each `V₀ ∈ G` the set of sections `s` with `Z(s)` an `NPVar` and geometrically (over `K`)
Lefschetz-good is dense. -/
theorem exists_good_subspaces_ext [Infinite k] [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K]
    [IsProper f] (hX : NPVar X k f) (hdim : 3 ≤ topologicalKrullDim X)
    (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (hV : ContainsVeronese f L₀ d V) :
    ∃ G : Set (Submodule k V),
      IsDenseSet (k := k) (⋃ V₀ ∈ G, (V₀ : Set V)) ∧
      ∀ V₀ ∈ G, IsDenseSet (k := k) {s : V₀ |
        ∃ _ : NPVar (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
            ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subscheme k
          ((Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
            ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subschemeι ≫ f),
        GeomGood f K (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
          ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subschemeι} := by
  obtain ⟨B, hB, hBg⟩ := exists_bertiniGoodExt_generic L₀ V hX hdim hL₀ hd hV
  obtain ⟨G, hGa, hG⟩ := exists_admissible_family_ext L₀ V K hX hdim hL₀ hd hV B hB
  exact ⟨G, hG, fun V₀ hV₀ =>
    dense_good_of_admissible_ext L₀ V hk K hX hdim hL₀ hd B hBg V₀ (hGa V₀ hV₀)⟩

end AdmissibleExt

end Ext

section Final

open Lefschetz
open Ext

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- **Ji's theorem for finitely generated `k`, with goodness over an arbitrary extension `K ⊇ k`**
(the proved leaf `lefschetz_cl_hypersurface_dense_fg_ext` of `DescentNTD.lean`, same statement).
Proof: Ji's §3 assembly (`exists_good_subspaces_ext` + `isDenseSet_of_forall_subspace`). -/
theorem lefschetz_cl_hypersurface_dense_fg_ext' [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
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
        GeomGood f K (zs f (tensorPowModule X L₀ (d : ℤ)) s.1).subschemeι} := by
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  obtain ⟨G, hG, hS⟩ := exists_good_subspaces_ext L₀ V hk K hX hdim hL₀ hd hV
  exact isDenseSet_of_forall_subspace G hG _ hS

end Final

end KLOS.Ji

end
