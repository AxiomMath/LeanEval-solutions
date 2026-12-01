module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Sigma
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.LocalEquation

set_option maxSynthPendingDepth 3

/-!
# Layer A: equal zero schemes force proportional sections

Describes the ideal of the zero scheme of a section on affine opens, shows that multiplying a section by
a unit does not change its zero scheme, and conversely, on a reduced locally Noetherian scheme, two sections
with the same zero scheme (the first avoiding `Σ(Y)`) are proportional locally and then globally by a
global function (a unit).

## Main results
* `KLOS.Lsim.ideal_zeroSchemeOfSection` : the ideal of the zero scheme over an affine open.
* `KLOS.Lsim.zeroScheme_eq_of_unit` : units do not change the zero scheme.
* `KLOS.Lsim.eq_zero_of_smul_res_eq_zero` : cancellation by non-zero-divisors.
* `KLOS.Lsim.exists_local_coeff` : equal zero schemes give local proportionality.
* `KLOS.Lsim.exists_smul_eq` : equal zero schemes give `u • s₁ = s₂` for a global function `u`.
* `KLOS.Lsim.mul_eq_one_of_smul_eq` : the proportionality factors multiply to one.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {Y : Scheme.{u}} (L : Y.Modules)
  [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]

theorem ideal_zeroSchemeOfSection (s : Γ(L, ⊤)) (U : Y.affineOpens) :
    (Stacks.Chow.zeroSchemeOfSection Y L s).ideal U =
      Ideal.span {a : Γ(Y, U.1) | ∃ φ : Γ(L, U.1) →ₗ[Γ(Y, U.1)] Γ(Y, U.1),
        a = φ (L.presheaf.map (homOfLE le_top).op s)} := by
  haveI : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L := ‹_›
  rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme]
  exact Stacks.Divisors.zeroScheme_ideal Y L s U

theorem res_smul (u : Γ(Y, ⊤)) (s : Γ(L, ⊤)) (U : Y.Opens) :
    L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (u • s) =
      (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op u) • L.presheaf.map (homOfLE le_top).op s := by
  exact Stacks.ProjectiveFromSections.resM_smul le_top u s

theorem map_smul_res {U W : Y.Opens} (h : U ≤ W) (r : Γ(Y, W)) (m : Γ(L, W)) :
    L.presheaf.map (homOfLE h).op (r • m) = (Y.presheaf.map (homOfLE h).op r) •
      L.presheaf.map (homOfLE h).op m :=
  Stacks.ProjectiveFromSections.resM_smul h r m

theorem ideal_le_of_unit (s : Γ(L, ⊤)) (u : Γ(Y, ⊤)ˣ) (U : Y.affineOpens) :
    (Stacks.Chow.zeroSchemeOfSection Y L (((u : Γ(Y, ⊤))) • s)).ideal U ≤
      (Stacks.Chow.zeroSchemeOfSection Y L s).ideal U := by
  rw [ideal_zeroSchemeOfSection, ideal_zeroSchemeOfSection]
  refine Ideal.span_le.2 ?_
  rintro _ ⟨φ, rfl⟩
  rw [res_smul, map_smul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨φ, rfl⟩)

theorem zeroScheme_eq_of_unit (s : Γ(L, ⊤)) (u : Γ(Y, ⊤)ˣ) :
    Stacks.Chow.zeroSchemeOfSection Y L (((u : Γ(Y, ⊤))) • s) =
      Stacks.Chow.zeroSchemeOfSection Y L s := by
  have h1 := ideal_le_of_unit L s u
  have h2 := ideal_le_of_unit L ((u : Γ(Y, ⊤)) • s) u⁻¹
  have e : (((u⁻¹ : Γ(Y, ⊤)ˣ) : Γ(Y, ⊤))) • (((u : Γ(Y, ⊤))) • s) = s := by
    rw [smul_smul]; simp
  rw [e] at h2
  exact Scheme.IdealSheafData.ext (funext fun U => le_antisymm (h1 U) (h2 U))

theorem eq_zero_of_mul_eq_zero [IsReduced Y] (V : Y.affineOpens) (f : Γ(Y, V.1))
    (H : ∀ y : Y, IsMinPt Set.univ y → y ∈ V.1 → y ∈ Y.basicOpen f) (r : Γ(Y, V.1))
    (hr : r * f = 0) : r = 0 := by
  by_contra hr0
  have hV : IsAffineOpen V.1 := V.2
  have hred : _root_.IsReduced Γ(Y, V.1) := inferInstance
  have hnil : r ∉ nilradical Γ(Y, V.1) := fun h => hr0 (hred.eq_zero r h)
  obtain ⟨p, hp, hrp⟩ : ∃ p ∈ minimalPrimes Γ(Y, V.1), r ∉ p := by
    by_contra hcon
    push Not at hcon
    have h' : r ∈ Ideal.radical (⊥ : Ideal Γ(Y, V.1)) := by
      rw [← Ideal.sInf_minimalPrimes]; exact Submodule.mem_sInf.2 hcon
    exact hnil h'
  have hpp : p.IsPrime := hp.1.1
  have hfp : f ∈ p := by
    have : r * f ∈ p := hr ▸ p.zero_mem
    exact (hpp.mem_or_mem this).resolve_left hrp
  set P : Spec Γ(Y, V.1) := (⟨p, hpp⟩ : PrimeSpectrum Γ(Y, V.1))
  set y := hV.fromSpec P
  have hyV : y ∈ V.1 := hV.range_fromSpec.subset ⟨P, rfl⟩
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have hmin : IsMinPt Set.univ y := by
    refine ⟨trivial, fun z _ hzy => ?_⟩
    have hzV : z ∈ V.1 := hzy.mem_open V.1.isOpen hyV
    obtain ⟨Q, rfl⟩ : z ∈ Set.range hV.fromSpec := hV.range_fromSpec ▸ hzV
    have hQP : Q ⤳ P := by
      rwa [← hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff]
    have hle : Q.asIdeal ≤ p := (PrimeSpectrum.le_iff_specializes (Q : PrimeSpectrum Γ(Y, V.1)) (P : PrimeSpectrum Γ(Y, V.1))).2 hQP
    have := hp.2 ⟨Q.isPrime, bot_le⟩ hle
    exact congrArg hV.fromSpec (PrimeSpectrum.ext (le_antisymm hle this))
  have h1 := H y hmin hyV
  have h2 := (SetLike.ext_iff.1 (hV.fromSpec_preimage_basicOpen f) P).1 h1
  exact h2 hfp

theorem mem_basicOpen_of_not_mem_zeroSet (s : Γ(L, ⊤)) (V : Y.affineOpens)
    (e : Γ(L, V.1) ≃ₗ[Γ(Y, V.1)] Γ(Y, V.1)) (a : Γ(Y, V.1))
    (he : e (L.presheaf.map (homOfLE le_top).op s) = a) {y : Y} (hyV : y ∈ V.1)
    (hyZ : y ∉ zeroSetOf L s) : y ∈ Y.basicOpen a := by
  haveI : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L := ‹_›
  rw [zeroSetOf_eq_supportSet', Scheme.IdealSheafData.mem_supportSet_iff_of_mem hyV,
    Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme,
    Stacks.Divisors.zeroScheme_ideal_of_trivialization Y L s V e a he,
    Scheme.zeroLocus_span, Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not] at hyZ
  exact hyZ

theorem mem_basicOpen_of_isMinPt [IsLocallyNoetherian Y] (s : Γ(L, ⊤))
    (hs : Disjoint (zeroSetOf L s) (Sigma Y)) (V : Y.affineOpens)
    (e : Γ(L, V.1) ≃ₗ[Γ(Y, V.1)] Γ(Y, V.1)) (a : Γ(Y, V.1))
    (he : e (L.presheaf.map (homOfLE le_top).op s) = a) :
    ∀ y : Y, IsMinPt Set.univ y → y ∈ V.1 → y ∈ Y.basicOpen a := by
  intro y hmin hyV
  exact mem_basicOpen_of_not_mem_zeroSet L s V e a he hyV fun hy =>
    Set.disjoint_left.1 hs hy (Or.inl ((ringKrullDim_stalk_eq_zero_iff y).2 hmin))

theorem eq_zero_of_smul_res_eq_zero [IsReduced Y] [IsLocallyNoetherian Y] (s : Γ(L, ⊤))
    (hs : Disjoint (zeroSetOf L s) (Sigma Y)) (W : Y.Opens) (r : Γ(Y, W))
    (hr : r • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s = 0) : r = 0 := by
  haveI : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L := ‹_›
  have key : ∀ x : W, ∃ V : Y.Opens, ∃ h : V ≤ W, x.1 ∈ V ∧ Y.presheaf.map (homOfLE h).op r = 0 := by
    intro x
    obtain ⟨U, hxU, hUW, ⟨e⟩⟩ := exists_affineOpens_linearEquiv_le Y L x.1 W x.2
    refine ⟨U.1, hUW, hxU, ?_⟩
    set a : Γ(Y, U.1) := e (L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op s) with ha
    have h1 : (Y.presheaf.map (homOfLE hUW).op r) • L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op s = 0 := by
      have := congrArg (L.presheaf.map (homOfLE hUW).op) hr
      rw [map_smul_res L hUW, Scheme.Modules.map_map_le_top L s hUW, map_zero] at this
      exact this
    have h2 : (Y.presheaf.map (homOfLE hUW).op r) * a = 0 := by
      have := congrArg e h1
      rwa [map_smul, ← ha, smul_eq_mul, map_zero] at this
    exact eq_zero_of_mul_eq_zero U a (mem_basicOpen_of_isMinPt L s hs U e a ha.symm) _ h2
  choose V hVW hxV hr0 using key
  refine Y.sheaf.eq_of_locally_eq' V W (fun x => homOfLE (hVW x)) ?_ r 0 (fun x => ?_)
  · intro y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
  · rw [map_zero]; exact hr0 x

theorem exists_local_coeff [IsReduced Y] [IsLocallyNoetherian Y] (s₁ s₂ : Γ(L, ⊤))
    (heq : Stacks.Chow.zeroSchemeOfSection Y L s₁ = Stacks.Chow.zeroSchemeOfSection Y L s₂)
    (x : Y) : ∃ V : Y.Opens, x ∈ V ∧ ∃ c : Γ(Y, V),
      c • L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s₁ =
        L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s₂ := by
  haveI : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L := ‹_›
  obtain ⟨U, hxU, -, ⟨e⟩⟩ := exists_affineOpens_linearEquiv_le Y L x ⊤ trivial
  set a₁ := e (L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op s₁) with ha₁
  set a₂ := e (L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op s₂) with ha₂
  have h1 := Stacks.Divisors.zeroScheme_ideal_of_trivialization Y L s₁ U e a₁ ha₁.symm
  have h2 := Stacks.Divisors.zeroScheme_ideal_of_trivialization Y L s₂ U e a₂ ha₂.symm
  rw [← Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme] at h1 h2
  rw [heq, h2] at h1
  have : a₂ ∈ Ideal.span ({a₁} : Set Γ(Y, U.1)) := by rw [← h1]; exact Ideal.mem_span_singleton_self a₂
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 this
  refine ⟨U.1, hxU, c, e.injective ?_⟩
  rw [map_smul, ← ha₁, ← ha₂, smul_eq_mul, hc]

theorem exists_smul_eq [IsReduced Y] [IsLocallyNoetherian Y] (s₁ s₂ : Γ(L, ⊤))
    (h₁ : Disjoint (zeroSetOf L s₁) (Sigma Y))
    (heq : Stacks.Chow.zeroSchemeOfSection Y L s₁ = Stacks.Chow.zeroSchemeOfSection Y L s₂) :
    ∃ u : Γ(Y, ⊤), u • s₁ = s₂ := by
  choose V hxV c hc using exists_local_coeff L s₁ s₂ heq
  have hcov : (⊤ : Y.Opens) ≤ iSup V := fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hxV y⟩
  have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf V c := by
    intro i j
    refine sub_eq_zero.1 (eq_zero_of_smul_res_eq_zero L s₁ h₁ (V i ⊓ V j) _ ?_)
    rw [sub_smul]
    have hi := congrArg (L.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op) (hc i)
    have hj := congrArg (L.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op) (hc j)
    rw [map_smul_res, Scheme.Modules.map_map_le_top, Scheme.Modules.map_map_le_top] at hi hj
    exact sub_eq_zero.2 (hi.trans hj.symm)
  obtain ⟨u, hu, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf V ⊤ (fun i => homOfLE le_top) hcov c hcompat
  let u' : Γ(Y, ⊤) := u
  have hu' : ∀ i, Y.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op u' = c i := hu
  refine ⟨u', ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf L.isSheaf V (fun i => le_top) hcov fun i => ?_
  change L.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op (u' • s₁) =
    L.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op s₂
  rw [map_smul_res L le_top u' s₁, hu' i]
  exact hc i

theorem glue_coeff [IsReduced Y] [IsLocallyNoetherian Y] (s₁ s₂ : Γ(L, ⊤))
    (h₁ : Disjoint (zeroSetOf L s₁) (Sigma Y)) (W : Y.Opens)
    (hloc : ∀ x ∈ W, ∃ V : Y.Opens, ∃ _ : V ≤ W, x ∈ V ∧ ∃ c : Γ(Y, V),
      c • L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s₁ =
        L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s₂) :
    ∃ r : Γ(Y, W), r • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s₁ =
      L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s₂ := by
  choose V hVW hxV c hc using fun x : W => hloc x.1 x.2
  have hcov : W ≤ iSup V := fun y hy => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
  have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf V c := by
    intro i j
    refine sub_eq_zero.1 (eq_zero_of_smul_res_eq_zero L s₁ h₁ (V i ⊓ V j) _ ?_)
    rw [sub_smul]
    have hi := congrArg (L.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op) (hc i)
    have hj := congrArg (L.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op) (hc j)
    rw [map_smul_res, Scheme.Modules.map_map_le_top, Scheme.Modules.map_map_le_top] at hi hj
    exact sub_eq_zero.2 (hi.trans hj.symm)
  obtain ⟨u, hu, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf V W (fun i => homOfLE (hVW i))
    hcov c hcompat
  let u' : Γ(Y, W) := u
  have hu' : ∀ i, Y.presheaf.map (homOfLE (hVW i)).op u' = c i := hu
  refine ⟨u', ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf L.isSheaf V (fun i => hVW i) hcov
    fun i => ?_
  change L.presheaf.map (homOfLE (hVW i)).op (u' • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s₁) =
    L.presheaf.map (homOfLE (hVW i)).op (L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s₂)
  rw [map_smul_res L (hVW i) u', hu' i, Scheme.Modules.map_map_le_top, Scheme.Modules.map_map_le_top]
  exact hc i

theorem mul_eq_one_of_smul_eq [IsReduced Y] [IsLocallyNoetherian Y] (s₁ s₂ : Γ(L, ⊤))
    (h₁ : Disjoint (zeroSetOf L s₁) (Sigma Y)) (u v : Γ(Y, ⊤)) (hu : u • s₁ = s₂)
    (hv : v • s₂ = s₁) : v * u = 1 := by
  have h : (v * u - 1) • L.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op s₁ = 0 := by
    have : L.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op s₁ = s₁ := by
      rw [show homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤) = 𝟙 _ from rfl, op_id, CategoryTheory.Functor.map_id]
      rfl
    rw [this, sub_smul, mul_smul, hu, hv, one_smul, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_smul_res_eq_zero L s₁ h₁ ⊤ _ h)

end KLOS.Lsim

end
