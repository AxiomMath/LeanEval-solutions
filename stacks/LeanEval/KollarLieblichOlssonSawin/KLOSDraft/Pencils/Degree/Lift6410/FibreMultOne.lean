module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RestrictionLeaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.FibreMultOneGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.FibreMultOneLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Irred.Assembly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk
public import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.Hartogs

set_option maxSynthPendingDepth 3

/-!
# `finite_multiple_fibres` (G1): all but finitely many fibres of a non-composite pencil in
characteristic zero have multiplicity one

Method of `finite_reducible`: an affine model `A ≤ B ≤ K(X)`; the generic fibre of `Spec B → Spec A`
is geometrically reduced (it is a domain over the perfect field `F`), so by Stacks 0578 the fibres
over a basic open `D(a)` are geometrically reduced; for a vertical `y` over such a point, the
reduced fibre forces `pB_{Q y} = 𝔪`, i.e. an element of `F` of order exactly one at `y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
open scoped TensorProduct

universe u

namespace KLOS.Lift6410.FM1

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem finite_multiple_fibres_proof (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) (hFc : F.IsRelClosed f) :
    letI := functionFieldAlgebra f
    {y : CodimOne X | pVertical f F y ∧ 2 ≤ fibreMult F y}.Finite := by
  letI := functionFieldAlgebra f
  haveI := hX.charZero
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  obtain ⟨A, B, hAB, hA, hB, hAF, hFr, hBK, Z, hZ, Q, hQinj, hQ⟩ :=
    Irred.exists_affine_model hX F hF
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI : Algebra.FiniteType A B := Irred.finiteType_of_le A B hAB hB
  haveI : Algebra.FiniteType k A := ⟨(Subalgebra.fg_top A).mpr hA⟩
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨a, ha, hsub⟩ := Algebra.exists_basicOpen_subset_geometricallyReducedFibreLocus A B
    (generic_mem_reduced A B hAB F hAF hFr)
  have hcomap : ∀ y ∉ Z, ∀ a : A, a ∈ (Q y).comap (Subalgebra.inclusion hAB) ↔
      ((a : X.functionField) = 0 ∨ (a : X.functionField)⁻¹ ∉ pRing f F y.1) := by
    intro y hy a
    obtain ⟨hp, -, hloc⟩ := hQ y hy
    rw [Ideal.mem_comap, Irred.mem_iff_inv_notMem B.val.toRingHom Subtype.val_injective (Q y) hp
      (↑(algebraMap (X.presheaf.stalk y.1) X.functionField).range) hloc]
    have haF : (a : X.functionField)⁻¹ ∈ F := F.inv_mem (hAF a.2)
    have : (a : X.functionField)⁻¹ ∈ pRing f F y.1 ↔
        (a : X.functionField)⁻¹ ∈ (algebraMap (X.presheaf.stalk y.1) X.functionField).range := by
      simp [pRing, pencilRing, Subring.mem_inf, haF]
    have e : B.val.toRingHom (Subalgebra.inclusion hAB a) = (a : X.functionField) := rfl
    rw [e, SetLike.mem_coe, ← this]
  have hne : ∀ y ∉ Z, pVertical f F y → (Q y).comap (Subalgebra.inclusion hAB) ≠ ⊥ := by
    intro y hy hv hbot
    apply hv
    refine le_antisymm inf_le_left fun x hx => ?_
    obtain ⟨a, haA, c, hcA, hc0, rfl⟩ := hFr x hx
    obtain ⟨hp, -, hloc⟩ := hQ y hy
    have hcinv : (c : X.functionField)⁻¹ ∈ pRing f F y.1 := by
      have hn : (⟨c, hcA⟩ : A) ∉ (Q y).comap (Subalgebra.inclusion hAB) := by
        rw [hbot]
        intro h
        exact hc0 (congrArg Subtype.val (Ideal.mem_bot.mp h))
      rw [hcomap y hy] at hn
      push Not at hn
      exact hn.2
    have haO : a ∈ pRing f F y.1 := by
      refine Subring.mem_inf.mpr ⟨hAF haA, ?_⟩
      exact (hloc a).mpr ⟨⟨a, hAB haA⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
    rw [div_eq_mul_inv]
    exact Subring.mul_mem _ haO hcinv
  have htr : Algebra.trdeg k F = 1 := hF
  set S : Set (Ideal B) := ⋃ p ∈ {p : Ideal A | p.IsPrime ∧ p ≠ ⊥ ∧ a ∈ p},
    {q : Ideal B | q.IsPrime ∧ Ideal.height q = 1 ∧ q.comap (Subalgebra.inclusion hAB) = p} with hS
  have hSfin : S.Finite :=
    (Irred.finite_primes_containing A hA F hAF hFr htr a ha).biUnion fun p hp =>
      Irred.finite_heightOne_over A B hAB hB p hp.2.1
  set S3 : Set (CodimOne X) := {y | y ∉ Z ∧ Q y ∈ S} with hS3
  have hS3fin : S3.Finite :=
    Set.Finite.of_finite_image (f := Q) (hSfin.subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.2))
      (hQinj.mono fun y hy => hy.1)
  refine (hZ.union hS3fin).subset ?_
  rintro y ⟨hv, h2⟩
  by_cases hyZ : y ∈ Z
  · exact Or.inl hyZ
  refine Or.inr ⟨hyZ, ?_⟩
  by_contra hyS
  obtain ⟨hp, h1, hloc⟩ := hQ y hyZ
  have hbot := hne y hyZ hv
  have haq : a ∉ (Q y).comap (Subalgebra.inclusion hAB) := fun haq =>
    hyS (Set.mem_biUnion (x := (Q y).comap (Subalgebra.inclusion hAB))
      ⟨(Ideal.comap_isPrime _ _), hbot, haq⟩ ⟨hp, h1, rfl⟩)
  have hmem := hsub (show (⟨_, Ideal.comap_isPrime (Subalgebra.inclusion hAB) (Q y)⟩ :
    PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a from haq)
  haveI := hp
  have hred : IsReduced (B ⊗[A] ((Q y).comap (algebraMap A B)).ResidueField) :=
    hmem _ (Ideal.ker_algebraMap_residueField _)
  haveI := Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk y.2
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk y.1)
  obtain ⟨a', ha', u, hu⟩ := exists_mem_unif (algebraMap (X.presheaf.stalk y.1) X.functionField)
    (IsFractionRing.injective _ _) ϖ hϖ A B (fun _ => rfl) (Q y)
    (fun x => by simpa using hloc x) hbot hred
  have hu0 : algebraMap (X.presheaf.stalk y.1) X.functionField (u : X.presheaf.stalk y.1) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 u.ne_zero
  have hϖ0 : algebraMap (X.presheaf.stalk y.1) X.functionField ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hϖ.ne_zero
  have hord : X.ord (a' : X.functionField) y.1 = 1 := by
    rw [← hu, Scheme.ord_mul hu0 hϖ0, Scheme.ord_algebraMap_of_isUnit y.2 u.isUnit,
      Stacks.BombieriStepanov.ord_algebraMap_irreducible y.2 hϖ, zero_add]
  have ha'0 : (a' : X.functionField) ≠ 0 := by
    rw [← hu]; exact mul_ne_zero hu0 hϖ0
  have haF : (a' : X.functionField) ∈ F := hAF a'.2
  have := Pdeg.fibreMult_le F haF ha'0 (by rw [hord]; norm_num)
  rw [hord] at this
  omega

end KLOS.Lift6410.FM1

end
