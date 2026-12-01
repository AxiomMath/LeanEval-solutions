module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDA_Sch
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.SplitScheme
public import StacksFrontier.AlgebraicGeometry.Curves.NodalUnramifiedArbitraryField

set_option maxSynthPendingDepth 3

/-!
# The fibre over a closed point of the finite étale locus
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Classical

universe u

namespace KLOS.Lift6410.RDG

theorem fromSpec_comp {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {U : X.Opens}
    (hU : IsAffineOpen U) (hle : U ≤ f ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of k)).Opens)) :
    hU.fromSpec ≫ f = Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U hle) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU hle, Spec.map_comp]
  congr 1
  simp [IsAffineOpen.fromSpec_top]

variable {k : Type u} [Field k] {C Γ : Scheme.{u}} (pC : C ⟶ Spec (.of k))
  (pΓ : Γ ⟶ Spec (.of k)) (g : C ⟶ Γ) (hg : g ≫ pΓ = pC)
  {U : Γ.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (g ⁻¹ᵁ U))

theorem comap_eq_of_le (t : Γ) (ht : t ∈ U) (hmax : (hU.primeIdealOf ⟨t, ht⟩).asIdeal.IsMaximal)
    (q : PrimeSpectrum Γ(C, g ⁻¹ᵁ U))
    (hq : (hU.primeIdealOf ⟨t, ht⟩).asIdeal.map (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom ≤ q.asIdeal) :
    PrimeSpectrum.comap (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom q = hU.primeIdealOf ⟨t, ht⟩ := by
  apply PrimeSpectrum.ext
  exact (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) (Ideal.map_le_iff_le_comap.1 hq)).symm

/-- The set of points of `C` over a point `t ∈ U` corresponds to the primes of `B` over `m`. -/
theorem range_fibre_spec (t : Γ) (ht : t ∈ U) (hmax : (hU.primeIdealOf ⟨t, ht⟩).asIdeal.IsMaximal) :
    Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        ((hU.primeIdealOf ⟨t, ht⟩).asIdeal.map (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom))) ≫ hV.fromSpec) =
      g ⁻¹' {t} := by
  ext c
  simp only [Scheme.Hom.comp_apply, Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, rfl⟩
    have hle : (hU.primeIdealOf ⟨t, ht⟩).asIdeal.map (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom ≤
        (PrimeSpectrum.comap (Ideal.Quotient.mk _) p).asIdeal := by
      intro x hx
      show Ideal.Quotient.mk _ x ∈ p.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
      exact p.asIdeal.zero_mem
    have h1 := Split.Glue.fromSpec_map g hU hV (PrimeSpectrum.comap (Ideal.Quotient.mk _) p)
    erw [h1, comap_eq_of_le g hU t ht hmax _ hle]
    exact hU.fromSpec_primeIdealOf ⟨t, ht⟩
  · intro hc
    have hx : g c ∈ U := hc ▸ ht
    have hcV : c ∈ g ⁻¹ᵁ U := hx
    set q := hV.primeIdealOf ⟨c, hcV⟩ with hq
    have hcomap : PrimeSpectrum.comap (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom q =
        hU.primeIdealOf ⟨t, ht⟩ := by
      rw [Split.Glue.comap_primeIdealOf g hU hV c hx]
      congr 1
      exact Subtype.ext hc
    have hle : (hU.primeIdealOf ⟨t, ht⟩).asIdeal.map (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom ≤
        q.asIdeal := by
      rw [Ideal.map_le_iff_le_comap, ← hcomap]
      exact le_rfl
    have hmem : q ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk
        ((hU.primeIdealOf ⟨t, ht⟩).asIdeal.map (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom))) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective]
      simpa [Ideal.mk_ker] using hle
    obtain ⟨p, hp⟩ := hmem
    refine ⟨p, ?_⟩
    show hV.fromSpec (PrimeSpectrum.comap (Ideal.Quotient.mk _) p) = c
    rw [hp]
    exact hV.fromSpec_primeIdealOf ⟨c, hcV⟩

include hg in
theorem structure_eq (hleU : U ≤ pΓ ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of k)).Opens))
    (hleV : g ⁻¹ᵁ U ≤ pC ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of k)).Opens)) :
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ pC.appLE ⊤ (g ⁻¹ᵁ U) hleV) =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ pΓ.appLE ⊤ U hleU) ≫
        g.appLE U (g ⁻¹ᵁ U) le_rfl := by
  subst hg
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]

include hg hU hV in
theorem fibre_main [LocallyOfFiniteType pΓ]
    (hfin : (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom.Finite)
    (het : (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom.Etale) [IsDomain Γ(Γ, U)]
    (t : Γ) (ht : t ∈ U) (hcl : IsClosed ({t} : Set Γ)) :
    (g ⁻¹' {t}).Finite ∧ (∀ z ∈ g ⁻¹' {t}, IsClosed ({z} : Set C)) ∧
      letI := (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom.toAlgebra
      ∑ᶠ z ∈ g ⁻¹' {t}, Stacks.EtaleCohomology.residueDegree pC z =
        Stacks.EtaleCohomology.residueDegree pΓ t * Module.finrank Γ(Γ, U) Γ(C, g ⁻¹ᵁ U) := by
  letI : Algebra Γ(Γ, U) Γ(C, g ⁻¹ᵁ U) := (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  haveI : Module.Finite Γ(Γ, U) Γ(C, g ⁻¹ᵁ U) := hfin
  haveI : Algebra.Etale Γ(Γ, U) Γ(C, g ⁻¹ᵁ U) := het
  have hmax : (hU.primeIdealOf ⟨t, ht⟩).asIdeal.IsMaximal :=
    hU.primeIdealOf_isMaximal_of_isClosed ⟨t, ht⟩ hcl
  set m := (hU.primeIdealOf ⟨t, ht⟩).asIdeal with hm
  have hleU : U ≤ pΓ ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of k)).Opens) := by simp
  have hleV : g ⁻¹ᵁ U ≤ pC ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of k)).Opens) := by simp
  letI : Algebra k Γ(Γ, U) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ pΓ.appLE ⊤ U hleU).hom.toAlgebra
  letI : Algebra k Γ(C, g ⁻¹ᵁ U) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ pC.appLE ⊤ (g ⁻¹ᵁ U) hleV).hom.toAlgebra
  haveI : IsScalarTower k Γ(Γ, U) Γ(C, g ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq fun x => by
    have := congrArg (fun f => f.hom x) (structure_eq pC pΓ g hg hleU hleV)
    exact this
  have hcomp : (Γ.evaluation U t ht).hom.comp (algebraMap k Γ(Γ, U)) =
      (fieldToResidue pΓ t).hom := by
    rw [Stacks.EtaleCohomology.fieldToResidue_eq_appLE_comp_evaluation pΓ hleU t ht]
    rfl
  have hdeg1 := Stacks.EtaleCohomology.finrank_quotient_primeIdealOf pΓ hU t ht hcl hcomp
  have hfin1 : Module.Finite k (Γ(Γ, U) ⧸ m) := by
    letI : Algebra k (Γ.residueField t) := (fieldToResidue pΓ t).hom.toAlgebra
    haveI := Stacks.Curves.module_finite_fieldToResidue pΓ t hcl
    let ψ : Γ(Γ, U) →ₐ[k] Γ.residueField t :=
      { (Γ.evaluation U t ht).hom with commutes' := fun c => congr($hcomp c) }
    have hker : RingHom.ker ψ = m := Stacks.EtaleCohomology.ker_evaluation hU t ht
    have hsurj : Function.Surjective ψ := Stacks.EtaleCohomology.evaluation_surjective hU t ht hcl
    exact Module.Finite.equiv ((Ideal.quotientEquivAlgOfEq k hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj)).symm.toLinearEquiv
  haveI := fibre_finite (A := Γ(Γ, U)) (B := Γ(C, g ⁻¹ᵁ U)) m
  haveI : IsScalarTower k (Γ(Γ, U) ⧸ m)
      (Γ(C, g ⁻¹ᵁ U) ⧸ m.map (algebraMap Γ(Γ, U) Γ(C, g ⁻¹ᵁ U))) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      show Ideal.Quotient.mk _ (algebraMap k Γ(C, g ⁻¹ᵁ U) x) =
        Ideal.Quotient.mk _ (algebraMap Γ(Γ, U) Γ(C, g ⁻¹ᵁ U) (algebraMap k Γ(Γ, U) x))
      rw [← IsScalarTower.algebraMap_apply]
  have hfin2 : Module.Finite k (Γ(C, g ⁻¹ᵁ U) ⧸ m.map (algebraMap Γ(Γ, U) Γ(C, g ⁻¹ᵁ U))) :=
    Module.Finite.trans (Γ(Γ, U) ⧸ m) _
  haveI hred : IsReduced (CommRingCat.of
      (Γ(C, g ⁻¹ᵁ U) ⧸ m.map (algebraMap Γ(Γ, U) Γ(C, g ⁻¹ᵁ U)))) :=
    fibre_isReduced (A := Γ(Γ, U)) (B := Γ(C, g ⁻¹ᵁ U)) m
  let ψ2 : Spec (CommRingCat.of (Γ(C, g ⁻¹ᵁ U) ⧸ m.map (algebraMap Γ(Γ, U) Γ(C, g ⁻¹ᵁ U)))) ⟶ C :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (m.map (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom))) ≫ hV.fromSpec
  haveI : IsPreimmersion ψ2 := by
    haveI := IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (Ideal.Quotient.mk (m.map (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom)))
      Ideal.Quotient.mk_surjective
    infer_instance
  have h2 : ψ2 ≫ pC = Spec.map (CommRingCat.ofHom (algebraMap k
      (Γ(C, g ⁻¹ᵁ U) ⧸ m.map (algebraMap Γ(Γ, U) Γ(C, g ⁻¹ᵁ U))))) := by
    show Spec.map _ ≫ hV.fromSpec ≫ pC = _
    rw [fromSpec_comp pC hV hleV, ← Spec.map_comp]
    congr 1
  have hG := finrank_eq_finsum_residueDegree pC (CommRingCat.of
      (Γ(C, g ⁻¹ᵁ U) ⧸ m.map (algebraMap Γ(Γ, U) Γ(C, g ⁻¹ᵁ U)))) ψ2 h2
  have hrange : Set.range ψ2 = g ⁻¹' {t} := range_fibre_spec g hU hV t ht hmax
  rw [hrange] at hG
  haveI : IsArtinianRing (Γ(C, g ⁻¹ᵁ U) ⧸ m.map (algebraMap Γ(Γ, U) Γ(C, g ⁻¹ᵁ U))) := by
    letI : Field (Γ(Γ, U) ⧸ m) := Ideal.Quotient.field m
    exact IsArtinianRing.of_finite (Γ(Γ, U) ⧸ m) _
  have hfinset : (g ⁻¹' {t}).Finite := by
    rw [← hrange]
    haveI : Finite (PrimeSpectrum
        (Γ(C, g ⁻¹ᵁ U) ⧸ m.map (algebraMap Γ(Γ, U) Γ(C, g ⁻¹ᵁ U)))) := inferInstance
    exact Set.finite_range ψ2
  refine ⟨hfinset, ?_, ?_⟩
  · intro z hz
    rw [← hrange] at hz
    obtain ⟨p, rfl⟩ := hz
    have hpc : IsClosed ({p} : Set (PrimeSpectrum
        (Γ(C, g ⁻¹ᵁ U) ⧸ m.map (algebraMap Γ(Γ, U) Γ(C, g ⁻¹ᵁ U))))) := by
      exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).2
        ((IsArtinianRing.isPrime_iff_isMaximal _).1 p.isPrime)
    have hemb : Topology.IsEmbedding ψ2 :=
      (inferInstance : IsPreimmersion ψ2).isEmbedding
    apply isClosed_of_closure_subset
    intro y hy
    have hyF : y ∈ g ⁻¹' {t} :=
      closure_minimal (Set.singleton_subset_iff.2 (by rw [← hrange]; exact ⟨p, rfl⟩))
        (hcl.preimage g.continuous) hy
    rw [← hrange] at hyF
    exact Split.Glue.closure_aux ψ2 hemb p hpc y hy hyF
  · letI : Field (Γ(Γ, U) ⧸ m) := Ideal.Quotient.field m
    haveI : Module.Free (Γ(Γ, U) ⧸ m)
        (Γ(C, g ⁻¹ᵁ U) ⧸ m.map (algebraMap Γ(Γ, U) Γ(C, g ⁻¹ᵁ U))) :=
      Module.Free.of_divisionRing _ _
    haveI : Module.Free k (Γ(Γ, U) ⧸ m) := Module.Free.of_divisionRing _ _
    rw [← hG, ← Module.finrank_mul_finrank k (Γ(Γ, U) ⧸ m), hdeg1,
      fibre_finrank (A := Γ(Γ, U)) (B := Γ(C, g ⁻¹ᵁ U)) m]

end KLOS.Lift6410.RDG

end
