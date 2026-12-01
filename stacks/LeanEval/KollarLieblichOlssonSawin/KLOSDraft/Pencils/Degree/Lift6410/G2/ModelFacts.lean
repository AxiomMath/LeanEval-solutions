module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.FibreMultOne
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.Model

set_option maxSynthPendingDepth 3

/-!
# G2: model-level facts at a prime divisor `y ∈ U`, extracted from the proof of
`FM1.finite_multiple_fibres_proof` (these are the steps `hcomap`, `hne`, and the existence of an
element of `p = Q_y ∩ A` of order one at `y`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
open scoped TensorProduct

universe u

namespace KLOS.Lift6410.G2

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem mem_comap_iff (F : PencilField f) (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (y : CodimOne X) (hyU : y.1 ∈ U) :
    letI := functionFieldAlgebra f
    ∀ (A : Subalgebra k X.functionField) (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
      (hAB : A ≤ KLOS.Irred.secSub f U) (a : A),
      a ∈ (KLOS.Irred.secQ f U hU y.1 hyU).comap (Subalgebra.inclusion hAB) ↔
        ((a : X.functionField) = 0 ∨ (a : X.functionField)⁻¹ ∉ pRing f F y.1) := by
  letI := functionFieldAlgebra f
  intro A hAF hAB a
  have hp := KLOS.Irred.secQ_isPrime f U hU y.1 hyU
  have hloc := KLOS.Irred.secQ_stalk f U hU y.1 hyU
  rw [Ideal.mem_comap, Irred.mem_iff_inv_notMem (KLOS.Irred.secSub f U).val.toRingHom Subtype.val_injective
    (KLOS.Irred.secQ f U hU y.1 hyU) hp
    (↑(algebraMap (X.presheaf.stalk y.1) X.functionField).range) (fun x => by simpa using hloc x)]
  have haF : (a : X.functionField)⁻¹ ∈ F := F.inv_mem (hAF a.2)
  have : (a : X.functionField)⁻¹ ∈ pRing f F y.1 ↔
      (a : X.functionField)⁻¹ ∈ (algebraMap (X.presheaf.stalk y.1) X.functionField).range := by
    simp [pRing, pencilRing, Subring.mem_inf, haF]
  have e : (KLOS.Irred.secSub f U).val.toRingHom (Subalgebra.inclusion hAB a) = (a : X.functionField) := rfl
  rw [e, SetLike.mem_coe, ← this]

theorem comap_ne_bot (F : PencilField f) (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (y : CodimOne X) (hyU : y.1 ∈ U) (hyv : pVertical f F y) :
    letI := functionFieldAlgebra f
    ∀ (A : Subalgebra k X.functionField) (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
      (hFr : ∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c)
      (hAB : A ≤ KLOS.Irred.secSub f U),
      (KLOS.Irred.secQ f U hU y.1 hyU).comap (Subalgebra.inclusion hAB) ≠ ⊥ := by
  letI := functionFieldAlgebra f
  intro A hAF hFr hAB hbot
  apply hyv
  refine le_antisymm inf_le_left fun x hx => ?_
  obtain ⟨a, haA, c, hcA, hc0, rfl⟩ := hFr x hx
  have hp := KLOS.Irred.secQ_isPrime f U hU y.1 hyU
  have hloc := KLOS.Irred.secQ_stalk f U hU y.1 hyU
  have hcinv : (c : X.functionField)⁻¹ ∈ pRing f F y.1 := by
    have hn : (⟨c, hcA⟩ : A) ∉ (KLOS.Irred.secQ f U hU y.1 hyU).comap (Subalgebra.inclusion hAB) := by
      rw [hbot]
      intro h
      exact hc0 (congrArg Subtype.val (Ideal.mem_bot.mp h))
    rw [mem_comap_iff F U hU y hyU A hAF hAB] at hn
    push Not at hn
    exact hn.2
  have haO : a ∈ pRing f F y.1 := by
    refine Subring.mem_inf.mpr ⟨hAF haA, ?_⟩
    exact (hloc a).mpr ⟨⟨a, hAB haA⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  rw [div_eq_mul_inv]
  exact Subring.mul_mem _ haO hcinv

/-- If the fibre `B ⊗_A κ(p)` over `p = Q_y ∩ A ≠ 0` is reduced, `p` contains an element of `A`
of order exactly one at `y` (`FM1.exists_mem_unif`). -/
theorem exists_mem_ord_one [IsNormal X] (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (y : CodimOne X) (hyU : y.1 ∈ U) :
    letI := functionFieldAlgebra f
    ∀ (A : Subalgebra k X.functionField) (hAB : A ≤ KLOS.Irred.secSub f U)
      (hbot : (KLOS.Irred.secQ f U hU y.1 hyU).comap (Subalgebra.inclusion hAB) ≠ ⊥)
      (hred : letI : Algebra A (KLOS.Irred.secSub f U) :=
          (Subalgebra.inclusion hAB).toRingHom.toAlgebra
        haveI := KLOS.Irred.secQ_isPrime f U hU y.1 hyU
        IsReduced (KLOS.Irred.secSub f U ⊗[A]
          ((KLOS.Irred.secQ f U hU y.1 hyU).comap (algebraMap A (KLOS.Irred.secSub f U))).ResidueField)),
      ∃ a' : A, a' ∈ (KLOS.Irred.secQ f U hU y.1 hyU).comap (Subalgebra.inclusion hAB) ∧
        X.ord (a' : X.functionField) y.1 = 1 := by
  letI := functionFieldAlgebra f
  intro A hAB hbot hred
  letI : Algebra A (KLOS.Irred.secSub f U) := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI := KLOS.Irred.secQ_isPrime f U hU y.1 hyU
  have hloc := KLOS.Irred.secQ_stalk f U hU y.1 hyU
  haveI := Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk y.2
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk y.1)
  obtain ⟨a', ha', u, hu⟩ := FM1.exists_mem_unif (algebraMap (X.presheaf.stalk y.1) X.functionField)
    (IsFractionRing.injective _ _) ϖ hϖ A (KLOS.Irred.secSub f U) (fun _ => rfl)
    (KLOS.Irred.secQ f U hU y.1 hyU) (fun x => by simpa using hloc x) hbot hred
  refine ⟨a', ha', ?_⟩
  have hu0 : algebraMap (X.presheaf.stalk y.1) X.functionField (u : X.presheaf.stalk y.1) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 u.ne_zero
  have hϖ0 : algebraMap (X.presheaf.stalk y.1) X.functionField ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hϖ.ne_zero
  rw [← hu, Scheme.ord_mul hu0 hϖ0, Scheme.ord_algebraMap_of_isUnit y.2 u.isUnit,
    Stacks.BombieriStepanov.ord_algebraMap_irreducible y.2 hϖ, zero_add]

/-- Elements of `p = Q_y ∩ A` vanish along `y`. -/
theorem one_le_ord_of_mem_comap [IsNormal X] (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (y : CodimOne X) (hyU : y.1 ∈ U) :
    letI := functionFieldAlgebra f
    ∀ (A : Subalgebra k X.functionField) (hAB : A ≤ KLOS.Irred.secSub f U) (a : A)
      (_ : a ∈ (KLOS.Irred.secQ f U hU y.1 hyU).comap (Subalgebra.inclusion hAB))
      (_ : (a : X.functionField) ≠ 0), 1 ≤ X.ord (a : X.functionField) y.1 := by
  letI := functionFieldAlgebra f
  intro A hAB a ha ha0
  by_contra hlt
  push Not at hlt
  have hp := KLOS.Irred.secQ_isPrime f U hU y.1 hyU
  have hloc := KLOS.Irred.secQ_stalk f U hU y.1 hyU
  have hmemB : (⟨(a : X.functionField), hAB a.2⟩ : KLOS.Irred.secSub f U) ∈
      KLOS.Irred.secQ f U hU y.1 hyU := ha
  have hnn : 0 ≤ X.ord (a : X.functionField) y.1 := by
    have : (a : X.functionField) ∈ (algebraMap (X.presheaf.stalk y.1) X.functionField).range :=
      (hloc _).mpr ⟨⟨a, hAB a.2⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
    exact (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 ha0).1 this
  have hinv0 : (a : X.functionField)⁻¹ ≠ 0 := inv_ne_zero ha0
  have hinv : 0 ≤ X.ord (a : X.functionField)⁻¹ y.1 := by
    rw [KLOS.ord_inv ha0]; omega
  obtain ⟨b, c, hc, hbc⟩ := (hloc _).mp ((Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 hinv0).2 hinv)
  apply hc
  have : (c : X.functionField) = (a : X.functionField) * (b : X.functionField) := by
    rw [← hbc]; field_simp
  have hcb : c = ⟨(a : X.functionField), hAB a.2⟩ * b := Subtype.ext this
  rw [hcb]
  exact Ideal.mul_mem_right _ _ hmemB

end KLOS.Lift6410.G2

end
