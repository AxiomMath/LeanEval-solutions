module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Split
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Count
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDC_Alg
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree

set_option maxSynthPendingDepth 3

/-!
# Leaf C: infinitely many closed points of bounded residue degree
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.RDG

/-- (C) -/
theorem exists_bounded_closed_points {k : Type u} [Field k] [CharZero k] {Γ : Scheme.{u}}
    [IsIntegral Γ] (gΓ : Γ ⟶ Spec (.of k)) [LocallyOfFiniteType gΓ]
    [IsLocallyNoetherian Γ] [QuasiCompact gΓ]
    (hΓ : topologicalKrullDim Γ = 1) :
    ∃ E : ℕ, {t : Γ | IsClosed ({t} : Set Γ) ∧
      Stacks.EtaleCohomology.residueDegree gΓ t ≤ E}.Infinite := by
  -- two points `z1 ⤳ z0`, `z1 ≠ z0`
  obtain ⟨z0, z1, hspec, hne⟩ : ∃ z0 z1 : Γ, z1 ⤳ z0 ∧ z0 ≠ z1 := by
    have hpos : 0 < Order.krullDim (TopologicalSpace.IrreducibleCloseds Γ) := by
      have : topologicalKrullDim Γ = 1 := hΓ
      unfold topologicalKrullDim at this
      rw [this]; norm_num
    obtain ⟨Z0, Z1, h01⟩ := Order.krullDim_pos_iff.mp hpos
    obtain ⟨z0, hz0⟩ := QuasiSober.sober Z0.isIrreducible' Z0.isClosed'
    obtain ⟨z1, hz1⟩ := QuasiSober.sober Z1.isIrreducible' Z1.isClosed'
    refine ⟨z0, z1, ?_, ?_⟩
    · have h1 : z0 ∈ Z0.carrier := hz0.mem
      have h2 : Z0.carrier ⊆ Z1.carrier := h01.le
      have h3 : z0 ∈ closure {z1} := hz1.def ▸ h2 h1
      exact specializes_iff_mem_closure.mpr h3
    · rintro rfl
      have : Z0.carrier = Z1.carrier := hz0.def.symm.trans hz1.def
      exact h01.ne (TopologicalSpace.IrreducibleCloseds.ext this)
  obtain ⟨U, hU, hz0U, -⟩ := exists_isAffineOpen_mem_and_subset (X := Γ) (x := z0) (U := ⊤) trivial
  have hz1U : z1 ∈ U := hspec.mem_open U.isOpen hz0U
  have hle : U ≤ gΓ ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of k)).Opens) := by simp
  haveI : Nonempty U := ⟨⟨z0, hz0U⟩⟩
  let _ : Algebra k Γ(Γ, U) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ gΓ.appLE ⊤ U hle).hom.toAlgebra
  have hft : Algebra.FiniteType k Γ(Γ, U) := by
    have := (LocallyOfFiniteType.finiteType_appLE gΓ (isAffineOpen_top _) hU hle)
    have h2 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ gΓ.appLE ⊤ U hle).hom.FiniteType := by
      rw [CommRingCat.hom_comp]
      exact this.comp (.of_surjective _ (ConcreteCategory.bijective_of_isIso _).surjective)
    exact h2
  have hnf : ¬ IsField Γ(Γ, U) := by
    intro hf
    letI := hf.toField
    have h0 : (hU.primeIdealOf ⟨z0, hz0U⟩).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    have h1 : (hU.primeIdealOf ⟨z1, hz1U⟩).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    have : hU.primeIdealOf ⟨z0, hz0U⟩ = hU.primeIdealOf ⟨z1, hz1U⟩ := PrimeSpectrum.ext (h0.trans h1.symm)
    have h2 := congrArg hU.fromSpec this
    rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at h2
    exact hne h2
  haveI : Infinite k := CharZero.infinite k
  obtain ⟨E, hE⟩ := exists_bounded_maximal_ideals k Γ(Γ, U) hnf
  have hcomp : ∀ (x : Γ) (hxU : x ∈ U), (Γ.evaluation U x hxU).hom.comp (algebraMap k Γ(Γ, U))
      = (fieldToResidue gΓ x).hom := by
    intro x hxU
    rw [Stacks.EtaleCohomology.fieldToResidue_eq_appLE_comp_evaluation gΓ hle x hxU,
      CommRingCat.hom_comp]
    rfl
  haveI : JacobsonSpace Γ := LocallyOfFiniteType.jacobsonSpace gΓ
  let F : Ideal Γ(Γ, U) → Γ := fun m =>
    if h : m.IsPrime then hU.fromSpec ⟨m, h⟩ else z0
  have hF : ∀ (m : Ideal Γ(Γ, U)) (h : m.IsPrime), F m = hU.fromSpec ⟨m, h⟩ :=
    fun m h => dif_pos h
  have hinj : Set.InjOn F {m : Ideal Γ(Γ, U) | m.IsMaximal ∧ Module.finrank k (Γ(Γ, U) ⧸ m) ≤ E} := by
    intro m1 h1 m2 h2 h12
    rw [hF m1 h1.1.isPrime, hF m2 h2.1.isPrime] at h12
    have := hU.fromSpec.injective h12
    exact congrArg PrimeSpectrum.asIdeal this
  refine ⟨E, (hE.image hinj).mono ?_⟩
  rintro t ⟨m, ⟨hm, hdeg⟩, rfl⟩
  have hp : m.IsPrime := hm.isPrime
  rw [hF m hp]
  set t := hU.fromSpec ⟨m, hp⟩ with ht
  have hxU : t ∈ U := by
    have : t ∈ Set.range hU.fromSpec := Set.mem_range_self _
    rwa [hU.range_fromSpec] at this
  have hpid : hU.primeIdealOf ⟨t, hxU⟩ = ⟨m, hp⟩ :=
    hU.fromSpec.injective (by rw [hU.fromSpec_primeIdealOf])
  have hclosed : IsClosed ({t} : Set Γ) := by
    apply isClosed_singleton_of_isLocallyClosed_singleton
    have h1 : IsClosed ({(⟨m, hp⟩ : PrimeSpectrum Γ(Γ, U))} : Set (PrimeSpectrum Γ(Γ, U))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hm
    have h2 := (h1.isLocallyClosed).image hU.fromSpec.isOpenEmbedding.isInducing
      hU.fromSpec.isOpenEmbedding.isOpen_range.isLocallyClosed
    convert h2 using 1
    ext y
    constructor
    · rintro rfl
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨p, hp', rfl⟩
      rw [Set.mem_singleton_iff] at hp'
      subst hp'
      rfl
  refine ⟨hclosed, ?_⟩
  have := Stacks.EtaleCohomology.finrank_quotient_primeIdealOf gΓ hU t hxU hclosed (hcomp t hxU)
  rw [hpid] at this
  exact this ▸ hdeg
