module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs

set_option maxSynthPendingDepth 3

/-!
# Affine opens of `X` and their rings of sections inside `K(X)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Irred

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

/-- The `k`-algebra structure on `Γ(X, U)` induced by `f`. -/
@[instance_reducible]
def secAlgebra (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra

theorem appLE_germ (U : X.Opens) [Nonempty U] :
    f.appLE ⊤ U (by simp) ≫ X.germToFunctionField U =
      f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) (by simp) := by
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, Category.assoc]
  congr 1
  exact X.presheaf.germ_res (homOfLE le_top) _ _

theorem germ_algebraMap (U : X.Opens) [Nonempty U] (c : k) :
    (X.germToFunctionField U).hom (@algebraMap k Γ(X, U) _ _ (secAlgebra f U) c) =
      @algebraMap k X.functionField _ _ (functionFieldAlgebra f) c := by
  simp only [secAlgebra, functionFieldAlgebra, RingHom.algebraMap_toAlgebra]
  have := congrArg (fun g => g.hom c)
    (congrArg (fun g => (Scheme.ΓSpecIso (.of k)).inv ≫ g) (appLE_germ f U))
  simpa using this

/-- The germ map `Γ(X, U) → K(X)` as a `k`-algebra homomorphism. -/
def secHom (U : X.Opens) [Nonempty U] :
    letI := secAlgebra f U
    letI := functionFieldAlgebra f
    Γ(X, U) →ₐ[k] X.functionField :=
  letI := secAlgebra f U
  letI := functionFieldAlgebra f
  { (X.germToFunctionField U).hom with commutes' := germ_algebraMap f U }

/-- The image of `Γ(X, U)` in `K(X)`, as a `k`-subalgebra. -/
def secSub (U : X.Opens) [Nonempty U] :
    letI := functionFieldAlgebra f
    Subalgebra k X.functionField :=
  letI := secAlgebra f U
  letI := functionFieldAlgebra f
  (secHom f U).range

theorem mem_secSub (U : X.Opens) [Nonempty U] (x : X.functionField) :
    letI := functionFieldAlgebra f
    x ∈ secSub f U ↔ x ∈ (X.germToFunctionField U).hom.range :=
  Iff.rfl

theorem secSub_fg (hf : LocallyOfFiniteType f) (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := functionFieldAlgebra f
    (secSub f U).FG := by
  letI := secAlgebra f U
  letI := functionFieldAlgebra f
  have hft : Algebra.FiniteType k Γ(X, U) := by
    have h := HasRingHomProperty.appLE @LocallyOfFiniteType f hf ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
    rw [← RingHom.finiteType_algebraMap]
    change RingHom.FiniteType (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom)
    rw [CommRingCat.hom_comp]
    exact RingHom.FiniteType.comp h
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2)
  have h2 := hft.out.map (secHom f U)
  rwa [Algebra.map_top] at h2

theorem secSub_frac (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (x : X.functionField) :
    letI := functionFieldAlgebra f
    ∃ b ∈ secSub f U, ∃ c ∈ secSub f U, c ≠ 0 ∧ x = b / c := by
  letI := functionFieldAlgebra f
  haveI := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) x
  refine ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, ?_, hab.symm⟩
  have : algebraMap Γ(X, U) X.functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Γ(X, U) X.functionField)).mpr
      (nonZeroDivisors.ne_zero hb)
  exact this

/-- `Γ(X, U) ≃ secSub f U`. -/
def secEquiv (U : X.Opens) [Nonempty U] :
    letI := secAlgebra f U
    letI := functionFieldAlgebra f
    Γ(X, U) ≃ₐ[k] secSub f U :=
  letI := secAlgebra f U
  letI := functionFieldAlgebra f
  AlgEquiv.ofInjective (secHom f U) (X.germToFunctionField_injective U)

/-- The prime of `secSub f U` corresponding to the point `y ∈ U`. -/
def secQ (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (y : X) (hy : y ∈ U) :
    letI := functionFieldAlgebra f
    Ideal (secSub f U) :=
  letI := secAlgebra f U
  letI := functionFieldAlgebra f
  Ideal.comap (secEquiv f U).symm.toRingEquiv.toRingHom (hU.primeIdealOf ⟨y, hy⟩).asIdeal

theorem secQ_isPrime (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (y : X) (hy : y ∈ U) :
    letI := functionFieldAlgebra f
    (secQ f U hU y hy).IsPrime := by
  letI := secAlgebra f U
  letI := functionFieldAlgebra f
  haveI := (hU.primeIdealOf ⟨y, hy⟩).isPrime
  exact Ideal.comap_isPrime _ _

theorem secQ_injOn (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (y y' : X) (hy : y ∈ U)
    (hy' : y' ∈ U) (h : secQ f U hU y hy = secQ f U hU y' hy') : y = y' := by
  letI := secAlgebra f U
  letI := functionFieldAlgebra f
  have h1 : (hU.primeIdealOf ⟨y, hy⟩).asIdeal = (hU.primeIdealOf ⟨y', hy'⟩).asIdeal := by
    ext z
    simpa [secQ, Ideal.mem_comap] using Ideal.ext_iff.mp h (secEquiv f U z)
  have h2 : hU.primeIdealOf ⟨y, hy⟩ = hU.primeIdealOf ⟨y', hy'⟩ := PrimeSpectrum.ext h1
  calc y = hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) := (hU.fromSpec_primeIdealOf ⟨y, hy⟩).symm
    _ = hU.fromSpec (hU.primeIdealOf ⟨y', hy'⟩) := by rw [h2]
    _ = y' := hU.fromSpec_primeIdealOf ⟨y', hy'⟩

theorem secQ_height (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (y : X) (hy : y ∈ U)
    (h1 : coheight y = 1) : (secQ f U hU y hy).height = 1 := by
  letI := secAlgebra f U
  letI := functionFieldAlgebra f
  haveI := (hU.primeIdealOf ⟨y, hy⟩).isPrime
  letI := X.presheaf.algebra_section_stalk (⟨y, hy⟩ : U)
  have hloc := hU.isLocalization_stalk ⟨y, hy⟩
  have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf ⟨y, hy⟩).asIdeal
    (X.presheaf.stalk y)
  rw [ringKrullDim_stalk_eq_coheight, h1] at h2
  have h3 : (hU.primeIdealOf ⟨y, hy⟩).asIdeal.height = 1 := by
    have : ((1 : ℕ∞) : WithBot ℕ∞) = ((hU.primeIdealOf ⟨y, hy⟩).asIdeal.height : WithBot ℕ∞) := h2
    exact (WithBot.coe_injective this).symm
  rw [← h3]
  exact RingEquiv.height_comap (secEquiv f U).symm.toRingEquiv _

theorem secQ_stalk (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (y : X) (hy : y ∈ U)
    (x : X.functionField) :
    letI := functionFieldAlgebra f
    x ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range ↔
      ∃ b c : secSub f U, c ∉ secQ f U hU y hy ∧ x * (c : X.functionField) = b := by
  letI := secAlgebra f U
  letI := functionFieldAlgebra f
  letI := X.presheaf.algebra_section_stalk (⟨y, hy⟩ : U)
  haveI := (hU.primeIdealOf ⟨y, hy⟩).isPrime
  haveI hloc := hU.isLocalization_stalk ⟨y, hy⟩
  have hφ : ∀ g : Γ(X, U), algebraMap (X.presheaf.stalk y) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk y) g) = ((secEquiv f U g : secSub f U) : X.functionField) :=
    fun g => Scheme.algebraMap_germ_eq_germToFunctionField X hy g
  have hmem : ∀ c : Γ(X, U), secEquiv f U c ∈ secQ f U hU y hy ↔
      c ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
    intro c
    simp [secQ, Ideal.mem_comap]
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨⟨g, c⟩, rfl⟩ := IsLocalization.mk'_surjective (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl s
    refine ⟨secEquiv f U g, secEquiv f U c, (hmem c).not.mpr c.2, ?_⟩
    rw [← hφ, ← hφ, ← map_mul, IsLocalization.mk'_spec]
  · rintro ⟨b, c, hc, hbc⟩
    obtain ⟨g, rfl⟩ := (secEquiv f U).surjective b
    obtain ⟨c, rfl⟩ := (secEquiv f U).surjective c
    have hc' : c ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl := (hmem c).not.mp hc
    refine ⟨IsLocalization.mk' (X.presheaf.stalk y) g (⟨c, hc'⟩ : (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl), ?_⟩
    have hc0 : ((secEquiv f U c : secSub f U) : X.functionField) ≠ 0 := by
      intro h0
      have : secEquiv f U c = 0 := Subtype.ext h0
      rw [map_eq_zero_iff _ (secEquiv f U).injective] at this
      exact hc' (this ▸ Submodule.zero_mem _)
    refine mul_right_cancel₀ hc0 ?_
    rw [hbc, ← hφ, ← hφ, ← map_mul, IsLocalization.mk'_spec]

/-- Any rational function is a section on some affine neighbourhood of the generic point inside a
given open neighbourhood. -/
theorem exists_affine_germ (V : X.Opens) (hV : genericPoint X ∈ V) (s : X.functionField) :
    ∃ W ≤ V, IsAffineOpen W ∧ ∃ hW : genericPoint X ∈ W,
      s ∈ (X.presheaf.germ W (genericPoint X) hW).hom.range := by
  obtain ⟨U, hUV, hηU, g, hg⟩ := X.presheaf.exists_le_germ_eq s hV
  obtain ⟨_, ⟨W, hW, rfl⟩, hηW, hWU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hηU U.isOpen
  have hWU' : W ≤ U := hWU
  refine ⟨W, hWU'.trans hUV, hW, hηW, X.presheaf.map (homOfLE hWU').op g, ?_⟩
  exact (X.presheaf.germ_res_apply (homOfLE hWU') _ hηW g).trans hg

/-- A finite set of rational functions are simultaneously sections on an affine neighbourhood of
the generic point inside a given open neighbourhood. -/
theorem exists_affine_germ_finite (S : Finset X.functionField) :
    ∀ V : X.Opens, genericPoint X ∈ V → ∃ W ≤ V, IsAffineOpen W ∧ ∃ hW : genericPoint X ∈ W,
      ∀ s ∈ S, s ∈ (X.presheaf.germ W (genericPoint X) hW).hom.range := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro V hV
    obtain ⟨W, hWV, hW, hηW, -⟩ := exists_affine_germ V hV 0
    exact ⟨W, hWV, hW, hηW, by simp⟩
  | insert a S haS ih =>
    intro V hV
    obtain ⟨W1, hW1V, hW1, hηW1, ha⟩ := exists_affine_germ V hV a
    obtain ⟨W, hWW1, hW, hηW, hSW⟩ := ih W1 hηW1
    refine ⟨W, hWW1.trans hW1V, hW, hηW, ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · obtain ⟨g, hg⟩ := ha
      exact ⟨X.presheaf.map (homOfLE hWW1).op g,
        (X.presheaf.germ_res_apply (homOfLE hWW1) _ hηW g).trans hg⟩
    · exact hSW t ht

/-- A codimension-one point which specializes a point outside `U` (and `U` contains the generic
point) is that point itself. -/
theorem eq_of_coheight_one (U : X.Opens) (hU : genericPoint X ∈ U) {z y : X} (hz : z ∉ U)
    (hy : coheight y = 1) (hzy : z ⤳ y) : z = y := by
  by_contra hne
  have hle1 : y ≤ z := hzy
  have h1 : y < z := lt_of_le_not_ge hle1 (fun h => hne (Specializes.antisymm hzy (h : y ⤳ z)).eq)
  have hle2 : z ≤ genericPoint X := (genericPoint_spec X).specializes (Set.mem_univ z)
  have hne2 : z ≠ genericPoint X := fun h => hz (h ▸ hU)
  have h2 : z < genericPoint X :=
    lt_of_le_not_ge hle2 (fun h => hne2 (Specializes.antisymm (h : z ⤳ genericPoint X) hle2).eq)
  have h3 := Order.coheight_add_one_le h1
  have h4 : coheight (genericPoint X) + 1 ≤ coheight z := Order.coheight_add_one_le h2
  rw [hy] at h3
  have : (2 : ℕ∞) ≤ 1 := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ coheight (genericPoint X) + 1 + 1 := by gcongr; exact zero_le
      _ ≤ coheight z + 1 := by gcongr
      _ ≤ 1 := h3
  exact absurd this (by norm_num)

theorem finite_codimOne_compl [TopologicalSpace.NoetherianSpace X] (U : X.Opens) (hU : genericPoint X ∈ U) :
    {y : X | coheight y = 1 ∧ y ∉ U}.Finite := by
  set C : Set X := (U : Set X)ᶜ with hCdef
  have hC : IsClosed C := U.isOpen.isClosed_compl
  haveI : TopologicalSpace.NoetherianSpace C := TopologicalSpace.NoetherianSpace.set C
  have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := C)
  let g : X → Set C := fun y => Subtype.val ⁻¹' closure {y}
  refine Set.Finite.of_injOn (f := g) (t := irreducibleComponents C) ?_ ?_ hfin
  · rintro y ⟨hy1, hyU⟩
    have hyC : y ∈ C := hyU
    have hgy : g y = closure {(⟨y, hyC⟩ : C)} := by
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      simp [g]
    refine ⟨hgy ▸ isIrreducible_singleton.closure, fun t ht hgt => ?_⟩
    have ht' : IsIrreducible (Subtype.val '' t) := ht.image _ continuous_subtype_val.continuousOn
    obtain ⟨z, hz⟩ := QuasiSober.sober ht'.closure isClosed_closure
    have hzC : z ∈ C := by
      have : z ∈ closure (Subtype.val '' t) := hz.mem
      exact closure_minimal (by rintro _ ⟨w, -, rfl⟩; exact w.2) hC this
    have hyt : y ∈ Subtype.val '' t := ⟨⟨y, hyC⟩, hgt (subset_closure rfl), rfl⟩
    have hzy : z ⤳ y := by
      rw [specializes_iff_mem_closure, hz.def]
      exact subset_closure hyt
    have hzy' : z = y := eq_of_coheight_one U hU hzC hy1 hzy
    intro w hw
    have h5 : (w : X) ∈ closure {z} := by
      rw [hz.def]
      exact subset_closure ⟨w, hw, rfl⟩
    rw [hzy'] at h5
    exact h5
  · rintro y ⟨-, hyU⟩ y' ⟨-, hyU'⟩ h
    have hyC : y ∈ C := hyU
    have hyC' : y' ∈ C := hyU'
    have h1 : y ∈ closure {y'} := by
      have : (⟨y, hyC⟩ : C) ∈ g y := subset_closure rfl
      rw [h] at this
      exact this
    have h2 : y' ∈ closure {y} := by
      have : (⟨y', hyC'⟩ : C) ∈ g y' := subset_closure rfl
      rw [← h] at this
      exact this
    exact ((specializes_iff_mem_closure.mpr h1).antisymm (specializes_iff_mem_closure.mpr h2)).eq.symm

theorem isFractionRing_subalgebra {k K : Type u} [Field k] [Field K] [Algebra k K]
    (B : Subalgebra k K) (h : ∀ x : K, ∃ b ∈ B, ∃ c ∈ B, c ≠ 0 ∧ x = b / c) :
    IsFractionRing B K := by
  have hinj : Function.Injective (algebraMap B K) := Subtype.val_injective
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, by rw [hinj hxy]⟩⟩
  · refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    exact nonZeroDivisors.coe_ne_zero y (hinj (h0.trans (map_zero _).symm))
  · obtain ⟨b, hb, c, hc, hc0, hz⟩ := h z
    have hc' : (⟨c, hc⟩ : B) ∈ nonZeroDivisors B :=
      mem_nonZeroDivisors_of_ne_zero (fun h => hc0 (congrArg Subtype.val h))
    refine ⟨(⟨b, hb⟩, ⟨⟨c, hc⟩, hc'⟩), ?_⟩
    show z * c = b
    rw [hz]
    exact div_mul_cancel₀ _ hc0

theorem essFiniteType_functionField (hf : LocallyOfFiniteType f) (U : X.Opens)
    (hU : IsAffineOpen U) [Nonempty U] :
    letI := functionFieldAlgebra f
    Algebra.EssFiniteType k X.functionField := by
  letI := functionFieldAlgebra f
  haveI : IsFractionRing (secSub f U) X.functionField :=
    isFractionRing_subalgebra _ (secSub_frac f U hU)
  haveI : Algebra.FiniteType k (secSub f U) :=
    ⟨(Subalgebra.fg_top _).mpr (secSub_fg f hf U hU)⟩
  haveI : Algebra.EssFiniteType (secSub f U) X.functionField :=
    Algebra.EssFiniteType.of_isLocalization (R := secSub f U) (S := X.functionField)
      (nonZeroDivisors _)
  exact Algebra.EssFiniteType.comp k (secSub f U) X.functionField

end KLOS.Irred

end
