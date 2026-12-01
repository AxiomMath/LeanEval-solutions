module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.WeilAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.SingLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.Geometry
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniCutStep
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.ProductFamilyTwist.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality
public import StacksFrontier.AlgebraicGeometry.ClosurePointDimension.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes.CMDim

set_option maxSynthPendingDepth 3

/-!
# Kernel, (c4) Cartier part: finitely supported divisors are Cartier along codimension-one points
of a general section's zero scheme
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Ji

section Generic

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The complement of a proper subspace of a finite-dimensional space is generic. -/
theorem isGenericSet_compl_of_ne_top [FiniteDimensional k V] (W : Submodule k V) (hW : W ≠ ⊤) :
    IsGenericSet (k := k) ((W : Set V)ᶜ) := by
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 hW)
  set b := Module.finBasis k V
  have hrep : ∀ v : V, φ v = ∑ i, b.repr v i * φ (b i) := fun v => by
    calc φ v = φ (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
      _ = ∑ i, b.repr v i * φ (b i) := by simp only [map_sum, map_smul, smul_eq_mul]
  have hev : ∀ v : V, MvPolynomial.eval (fun i => b.repr v i)
      (∑ i, MvPolynomial.C (φ (b i)) * MvPolynomial.X i) = φ v := fun v => by
    rw [hrep v]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨_, b, ∑ i, MvPolynomial.C (φ (b i)) * MvPolynomial.X i, ?_, ?_⟩
  · intro h0
    apply hφ
    ext v
    have := hev v
    rw [h0] at this
    simpa using this.symm
  · intro v hv hvW
    apply hv
    rw [hev]
    exact hker hvW

/-- The whole space is generic. -/
theorem isGenericSet_univ [FiniteDimensional k V] : IsGenericSet (k := k) (Set.univ : Set V) :=
  ⟨_, Module.finBasis k V, 1, one_ne_zero, fun _ _ => trivial⟩

/-- A finite intersection of generic sets is generic. -/
theorem isGenericSet_biInter_finset [Infinite k] [FiniteDimensional k V] {ι : Type*}
    (T : Finset ι) (U : ι → Set V) (hU : ∀ i ∈ T, IsGenericSet (k := k) (U i)) :
    IsGenericSet (k := k) (⋂ i ∈ T, U i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isGenericSet_univ
  | insert a T ha ih =>
    rw [Finset.set_biInter_insert]
    exact KLOS.Lefschetz.IsGenericSet.inter (hU a (Finset.mem_insert_self _ _))
      (ih fun i hi => hU i (Finset.mem_insert_of_mem hi))

end Generic

section Cartier

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem isCartierAt_zero (z : X) : IsCartierAt (0 : Div X) z :=
  ⟨1, one_ne_zero, fun y _ => by simpa using ord_one y.1⟩

theorem isCartierAt_add {D D' : Div X} {z : X} (h : IsCartierAt D z) (h' : IsCartierAt D' z) :
    IsCartierAt (D + D') z := by
  obtain ⟨f, hf, hfD⟩ := h
  obtain ⟨g, hg, hgD⟩ := h'
  refine ⟨f * g, mul_ne_zero hf hg, fun y hy => ?_⟩
  rw [Scheme.ord_mul hf hg, hfD y hy, hgD y hy]
  rfl

theorem isCartierAt_neg {D : Div X} {z : X} (h : IsCartierAt D z) : IsCartierAt (-D) z := by
  obtain ⟨f, hf, hfD⟩ := h
  refine ⟨f⁻¹, inv_ne_zero hf, fun y hy => ?_⟩
  rw [ord_inv hf, hfD y hy]
  rfl

theorem isCartierAt_zsmul {D : Div X} {z : X} (h : IsCartierAt D z) (n : ℤ) :
    IsCartierAt (n • D) z := by
  induction n using Int.induction_on with
  | zero => simpa using isCartierAt_zero z
  | succ n ih =>
    rw [add_smul, one_smul]
    exact isCartierAt_add ih h
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg]
    exact isCartierAt_add ih (isCartierAt_neg h)

theorem isCartierAt_congr {D D' : Div X} {z : X} (h : IsCartierAt D z)
    (hDD : ∀ y : CodimOne X, z ∈ closure {y.1} → D y = D' y) : IsCartierAt D' z := by
  obtain ⟨f, hf, hfD⟩ := h
  exact ⟨f, hf, fun y hy => (hfD y hy).trans (hDD y hy)⟩

variable [IsNormal X]

theorem isCartierAt_primeDiv_of_isRegPt {z : X} (hz : IsRegPt z) (G : CodimOne X) :
    IsCartierAt (primeDiv G) z := by
  by_cases hG : z ∈ closure {G.1}
  · haveI : IsRegularLocalRing (X.presheaf.stalk z) := hz
    haveI : UniqueFactorizationMonoid (X.presheaf.stalk z) :=
      IsRegularLocalRing.uniqueFactorizationMonoid _
    obtain ⟨π, hπ0, hπ⟩ := ODB.exists_stalk_eq_span_integralComponentAt z inferInstance G hG
    refine ⟨algebraMap (X.presheaf.stalk z) X.functionField π, ?_, fun y hy => ?_⟩
    · exact (map_ne_zero_iff _ (IsFractionRing.injective (X.presheaf.stalk z) X.functionField)).2 hπ0
    · rw [ODB.ord_generator_integralComponentAt z G π hπ y hy]
      by_cases hyG : y = G
      · subst hyG; simp [primeDiv]
      · simp [primeDiv, Pi.single_eq_of_ne hyG, hyG]
  · refine ⟨1, one_ne_zero, fun y hy => ?_⟩
    have hyG : y ≠ G := by rintro rfl; exact hG hy
    rw [ord_one]
    simp [primeDiv, Pi.single_eq_of_ne hyG]

/-- A finitely supported Weil divisor is Cartier at a regular point (the local ring is a UFD). -/
theorem isCartierAt_of_isRegPt {D : Div X} (hD : D.IsFin) {z : X} (hz : IsRegPt z) :
    IsCartierAt D z := by
  have hfin : (Function.support D).Finite := hD
  have hsum : D = ∑ y ∈ hfin.toFinset, D y • primeDiv y := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, primeDiv, Pi.single_apply, smul_eq_mul]
    by_cases hy : y ∈ hfin.toFinset
    · simp [Finset.sum_ite_eq', hy]
    · have : D y = 0 := by
        rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hy
        exact hy
      simp [Finset.sum_ite_eq', hy, this]
  have : IsCartierAt (∑ y ∈ hfin.toFinset, D y • primeDiv y) z := by
    classical
    induction hfin.toFinset using Finset.induction_on with
    | empty => simpa using isCartierAt_zero z
    | insert a T ha ih =>
      rw [Finset.sum_insert ha]
      exact isCartierAt_add (isCartierAt_zsmul (isCartierAt_primeDiv_of_isRegPt hz a) _) ih
  rwa [← hsum] at this

end Cartier

section Topology

open TopologicalSpace in
/-- A closed embedding preserves the dimension of the closure of a point. -/
theorem dim_closure_closedEmbedding {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {ι : Y → X} (hι : Topology.IsClosedEmbedding ι) (w : Y) :
    topologicalKrullDim (closure {ι w} : Set X) = topologicalKrullDim (closure {w} : Set Y) := by
  have hcl : closure ({ι w} : Set X) = ι '' closure {w} := by
    rw [← hι.closure_image_eq, Set.image_singleton]
  let g : (closure {w} : Set Y) → (closure {ι w} : Set X) := fun y =>
    ⟨ι y.1, by rw [hcl]; exact ⟨y.1, y.2, rfl⟩⟩
  have hgc : Continuous g := by fun_prop
  have hind : Topology.IsInducing g := by
    refine Topology.IsInducing.of_comp (g := Subtype.val) hgc continuous_subtype_val ?_
    exact hι.isInducing.comp Topology.IsInducing.subtypeVal
  have hinj : Function.Injective g := fun a b h => by
    apply Subtype.ext
    exact hι.injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective g := fun z => by
    have h2 : z.1 ∈ ι '' closure {w} := hcl ▸ z.2
    obtain ⟨y, hy, hyz⟩ := h2
    exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩
  have hh : IsHomeomorph g := isHomeomorph_iff_isEmbedding_surjective.2 ⟨⟨hind, hinj⟩, hsurj⟩
  exact (hh.topologicalKrullDim_eq g).symm

/-- A strict generalization of a point of coheight `≥ 2` has coheight `≥ 3`. -/
theorem three_le_coheight_of_specializes {X : Scheme.{u}} {η x : X} (h : η ⤳ x) (hne : η ≠ x)
    (hη : 2 ≤ coheight η) : 3 ≤ coheight x := by
  have hle : x ≤ η := h
  have hlt : x < η := lt_of_le_not_ge hle
    (fun h' => hne (Specializes.antisymm h (h' : x ⤳ η)).eq)
  have := Order.coheight_add_one_le hlt
  calc (3 : ℕ∞) = 2 + 1 := by norm_num
    _ ≤ coheight η + 1 := by gcongr
    _ ≤ coheight x := this

/-- A closed subset of a Noetherian quasi-sober space is covered by the closures of finitely
many of its points. -/
theorem exists_finset_generic_cover {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    [QuasiSober X] (S : Set X) (hS : IsClosed S) :
    ∃ T : Finset X, (∀ η ∈ T, η ∈ S) ∧ ∀ x ∈ S, ∃ η ∈ T, η ⤳ x := by
  classical
  obtain ⟨Fam, hirr, hsup⟩ := TopologicalSpace.NoetherianSpace.exists_finset_irreducible
    (⟨S, hS⟩ : TopologicalSpace.Closeds X)
  choose g hg using fun C : Fam => QuasiSober.sober (hirr C) (C.1.isClosed)
  have hle : ∀ C ∈ Fam, (C : Set X) ⊆ S := fun C hC => by
    have : C ≤ Fam.sup id := Finset.le_sup (f := id) hC
    rw [← hsup] at this
    exact this
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · intro η hη
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hη
    exact hle C.1 C.2 ((hg C).mem)
  · intro x hx
    have hx' : x ∈ ((Fam.sup id : TopologicalSpace.Closeds X) : Set X) := by
      rw [← hsup]; exact hx
    rw [TopologicalSpace.Closeds.coe_finset_sup] at hx'
    rw [Finset.sup_set_eq_biUnion] at hx'
    simp only [Set.mem_iUnion, Function.comp, id] at hx'
    obtain ⟨C, hC, hxC⟩ := hx'
    refine ⟨g ⟨C, hC⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [specializes_iff_mem_closure, (hg ⟨C, hC⟩).def]
    exact hxC

section Dimension

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem withBot_arith (a : WithBot ℕ∞) (c : ℕ∞) (e : ℕ)
    (h1 : a + ((1 : ℕ∞) : WithBot ℕ∞) = (e : WithBot ℕ∞))
    (h2 : a + (c : WithBot ℕ∞) = ((e + 1 : ℕ) : WithBot ℕ∞)) : c = 2 := by
  induction a with
  | bot => simp at h1
  | coe a =>
    norm_cast at h1 h2
    induction a using ENat.recTopCoe with
    | top => simp at h1
    | coe a =>
      induction c using ENat.recTopCoe with
      | top => exact absurd h2 (by norm_cast)
      | coe c =>
        norm_cast at h1 h2 ⊢
        omega

/-- A codimension-one point of the zero scheme of a nonzero section of an invertible module on a
variety of dimension `e + 1 ≥ 2` has coheight exactly `2` in `X`. -/
theorem coheight_zeroScheme_codimOne [IsIntegral X] [LocallyOfFiniteType f]
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (hs : s ≠ 0) (Z : X.IdealSheafData) (hZ : Z = Stacks.Divisors.zeroScheme X L s)
    [IsIntegral Z.subscheme] {e : ℕ} (he : 1 ≤ e)
    (hdim : topologicalKrullDim X = ((e + 1 : ℕ) : WithBot ℕ∞))
    (w : KLOS.CodimOne Z.subscheme) :
    coheight (Z.subschemeι w.1) = 2 := by
  have hZdim : topologicalKrullDim Z.subscheme = (e : WithBot ℕ∞) := by
    subst hZ
    exact Stacks.Chow.topologicalKrullDim_zeroScheme_eq_of_ne_zero (f := f) L s hs hdim
  have hg : LocallyOfFiniteType (Z.subschemeι ≫ f) := inferInstance
  have h1 := KLOS.Bertini.CM.dim_closure_add_coheight (Z.subschemeι ≫ f) w.1
  rw [w.2, hZdim] at h1
  have h2 := KLOS.Bertini.CM.dim_closure_add_coheight f (Z.subschemeι w.1)
  rw [hdim, dim_closure_closedEmbedding Z.subschemeι.isClosedEmbedding w.1] at h2
  exact withBot_arith _ _ _ h1 h2

end Dimension

end Topology

section Vanishing

open Stacks.Ample Stacks.StalkwiseGeneration

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (M : X.Modules)

/-- The `k`-subspace of global sections whose germ at `x` lies in `𝔪ₓ · Mₓ`. -/
def vanAt (x : X) : Submodule k (Stacks.Bertini.globalSections k f M) where
  carrier := {t | (M.presheaf.Γgerm x).hom (t : Γ(M, ⊤)) ∈ maximalSmulRing M x}
  add_mem' {a c} ha hc :=
    (fun (u v : Γ(M, ⊤))
        (hu : (M.presheaf.Γgerm x).hom u ∈ maximalSmulRing M x)
        (hv : (M.presheaf.Γgerm x).hom v ∈ maximalSmulRing M x) =>
      Eq.mpr (congrArg (· ∈ maximalSmulRing M x) (map_add (M.presheaf.Γgerm x).hom u v))
        ((maximalSmulRing M x).add_mem hu hv))
      (a : Stacks.Bertini.globalSections k f M) (c : Stacks.Bertini.globalSections k f M) ha hc
  zero_mem' :=
    Eq.mpr (congrArg (· ∈ maximalSmulRing M x) (map_zero (M.presheaf.Γgerm x).hom))
      (maximalSmulRing M x).zero_mem
  smul_mem' c t ht :=
    (fun (a : Γ(X, ⊤)) (u : Γ(M, ⊤))
        (hu : (M.presheaf.Γgerm x).hom u ∈ maximalSmulRing M x) =>
      mem_of_Γgerm_smul M x a u (maximalSmulRing M x) hu)
      (Stacks.Bertini.baseRingHom k f c) (t : Stacks.Bertini.globalSections k f M) ht

theorem notMem_zeroLocus_of_notMem_vanAt [IsInvertibleModule X M] (x : X)
    (t : Stacks.Bertini.globalSections k f M) (ht : t ∉ vanAt f M x) :
    x ∉ KLOS.Bertini.zeroLocus M (t : Γ(M, ⊤)) := by
  have hnv : x ∈ Stacks.ProjectiveFromSections.nvOpen M (t : Γ(M, ⊤)) := by
    by_contra h
    exact ht ((Stacks.Chow.BertiniChain.notMem_nvOpen_iff M _ x).1 h)
  have := AlgebraicGeometry.notMem_supportSet_zeroScheme_of_mem_nonvanishingOpen M (t : Γ(M, ⊤)) hnv
  intro hx
  exact this (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.2 hx)

end Vanishing

section BaseFree

open Stacks.Ample Stacks.ProjectiveFromSections Stacks.ProductFamilyTwist

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  (L₀ : X.Modules) [IsInvertibleModule X L₀]

/-- A very ample `L₀` has all its positive tensor powers generated by finitely many sections. -/
theorem exists_generatesStalks_tpow (hL₀ : IsVeryAmpleModule f L₀) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (N : ℕ) (t : Fin (N + 1) → Γ(tensorPowModule X L₀ (n : ℤ), ⊤)), GeneratesStalks t := by
  obtain ⟨N, s, hs, -⟩ := hL₀
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨N, _, generatesStalks_congr (tensorPowModuleOneIso X L₀).symm hs⟩
  | succ n hn ih =>
    obtain ⟨M, t, ht⟩ := ih
    have h1 := generatesStalks_congr (tensorPowModuleOneIso X L₀).symm hs
    refine ⟨_, prodPowFamily L₀ (a := (n : ℤ)) (b := 1) (c := ((n + 1 : ℕ) : ℤ))
      (by push_cast; rfl) t _, generatesStalks_prodPowFamily L₀ _ ht h1⟩

theorem vanAt_ne_top (hL₀ : IsVeryAmpleModule f L₀) {d : ℕ} (hd : 1 ≤ d) (x : X) :
    vanAt f (tensorPowModule X L₀ (d : ℤ)) x ≠ ⊤ := by
  obtain ⟨N, t, ht⟩ := exists_generatesStalks_tpow (f := f) L₀ hL₀ d hd
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks t ht x
  intro htop
  have : (show Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ)) from t i) ∈
      vanAt f (tensorPowModule X L₀ (d : ℤ)) x := htop ▸ Submodule.mem_top
  exact ((Stacks.Chow.BertiniChain.notMem_nvOpen_iff _ _ x).2 this) hi

open CategoryTheory.MonoidalCategory in
open scoped Stacks.TensorSectionNonvanishing in
attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory in
/-- Every point lies in the nonvanishing locus of some degree-`n` monomial in a generating family
of sections of `L₀`. -/
theorem exists_isMonomial_mem_nv {N : ℕ} {s : Fin (N + 1) → Γ(L₀, ⊤)} (hs : GeneratesStalks s)
    (n : ℕ) (hn : 1 ≤ n) (x : X) :
    ∃ u, IsMonomial s n u ∧ x ∈ nvOpen (tensorPowModule X L₀ (n : ℤ)) u := by
  have hs1 := generatesStalks_congr (tensorPowModuleOneIso X L₀).symm hs
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks s hs x
  have hi' : x ∈ nvOpen (tensorPowModule X L₀ (1 : ℕ)) ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s i)) := by
    have h : x ∈ nonvanishingLocus (tensorPowModule X L₀ 1)
        ((tensorPowModuleOneIso X L₀).symm.hom.app ⊤ (s i)) := by
      rw [nonvanishingLocus_congr (tensorPowModuleOneIso X L₀).symm (s i)]
      exact hi
    exact h
  induction n, hn using Nat.le_induction with
  | base => exact ⟨_, IsMonomial.base i, hi'⟩
  | succ n hn ih =>
    obtain ⟨u, hu, hxu⟩ := ih
    refine ⟨_, IsMonomial.mul hu i, ?_⟩
    have := nvOpen_prodSection u ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s i))
    have h2 : x ∈ nvOpen _ (prodSection u ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s i))) := by
      rw [this]; exact ⟨hxu, hi'⟩
    have h3 : x ∈ nonvanishingLocus (tensorPowModule X L₀ ((n + 1 : ℕ) : ℤ))
        ((Stacks.AmpleEventualGeneration.tensorPowAdd (L := L₀) (a := (n : ℤ)) (b := 1)
          (c := ((n + 1 : ℕ) : ℤ)) (by push_cast; rfl)).hom.app ⊤
          (prodSection u ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s i)))) := by
      rw [nonvanishingLocus_congr]
      exact h2
    exact h3

section
variable {L₀}

/-- A system containing a Veronese system has a member not vanishing at any given point. -/
theorem ContainsVeronese.exists_not_vanAt {d : ℕ} (hd : 1 ≤ d)
    {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))}
    (hV : ContainsVeronese f L₀ d V) (x : X) :
    ∃ t ∈ V, t ∉ vanAt f (tensorPowModule X L₀ (d : ℤ)) x := by
  obtain ⟨N, s, hs, -, hle⟩ := hV
  obtain ⟨u, hu, hxu⟩ := exists_isMonomial_mem_nv (L₀ := L₀) hs d hd x
  refine ⟨_, hle (Submodule.subset_span ⟨u, hu, rfl⟩), fun hv => ?_⟩
  exact ((Stacks.Chow.BertiniChain.notMem_nvOpen_iff _ _ x).2 hv) hxu

theorem ContainsVeronese.isBasepointFree {d : ℕ} (hd : 1 ≤ d)
    [IsInvertibleModule X (tensorPowModule X L₀ (d : ℤ))]
    {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))}
    (hV : ContainsVeronese f L₀ d V) : IsBasepointFree f (tensorPowModule X L₀ (d : ℤ)) V := fun x => by
  obtain ⟨t, ht, ht'⟩ := hV.exists_not_vanAt hd x
  exact ⟨t, ht, notMem_zeroLocus_of_notMem_vanAt f _ x t ht'⟩

theorem ContainsVeronese.vanAt_comap_ne_top {d : ℕ} (hd : 1 ≤ d)
    {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))}
    (hV : ContainsVeronese f L₀ d V) (x : X) :
    (vanAt f (tensorPowModule X L₀ (d : ℤ)) x).comap V.subtype ≠ ⊤ := by
  obtain ⟨t, ht, ht'⟩ := hV.exists_not_vanAt hd x
  intro htop
  have : (⟨t, ht⟩ : V) ∈ (vanAt f (tensorPowModule X L₀ (d : ℤ)) x).comap V.subtype := htop ▸ Submodule.mem_top
  exact ht' this

end

end BaseFree

section Main

open Stacks.Ample

variable {X : Scheme.{u}} {k : Type u} [Field k]
variable [IsIntegral X] [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)}
  (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀] {d : ℕ}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]

variable (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))

/-- **(c4) Cartier part of the Bertini-good condition.**  Assume `Z(s)` is integral for the
sections `s` of a generic set `B₀`.  Then for the sections `s` of a (smaller) generic set `B` the
zero scheme `Z(s)` is integral and every finitely supported Weil divisor of `X` is Cartier at the
image in `X` of every codimension-one point of `Z(s)`.  (The proof: `Sing X` has codimension `≥ 2`;
a general section vanishes at none of the generic points of the components of `Sing X`, so
`Sing X ∩ Z(s)` consists of points of coheight `≥ 3`, while codimension-one points of `Z(s)` have
coheight `2` in `X`; hence they are regular points, where the local ring is a UFD.) -/
theorem hCart_generic [Infinite k] [CharZero k] [IsProper f] (hX : NPVar X k f)
    (hdim : 3 ≤ topologicalKrullDim X) (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d)
    (hV : ContainsVeronese f L₀ d V)
    (B₀ : Set V) (hB₀ : IsGenericSet (k := k) B₀)
    (hint : ∀ s ∈ B₀, IsIntegral (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
      ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subscheme) :
    ∃ B : Set V, IsGenericSet (k := k) B ∧ B ⊆ B₀ ∧ ∀ s ∈ B,
      let Z := (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
        ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)))
      ∃ (_ : IsIntegral Z.subscheme),
        ∀ D : Div X, D.IsFin → Z.subschemeι (genericPoint Z.subscheme) ∉ D.supp →
          ∀ w : CodimOne Z.subscheme, IsCartierAt D (Z.subschemeι w.1) := by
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
  intro Z
  haveI hZint : IsIntegral Z.subscheme := hint s hs0
  refine ⟨hZint, fun D hD _ w => ?_⟩
  apply isCartierAt_of_isRegPt hD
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

end Main

end KLOS.Ji

end
