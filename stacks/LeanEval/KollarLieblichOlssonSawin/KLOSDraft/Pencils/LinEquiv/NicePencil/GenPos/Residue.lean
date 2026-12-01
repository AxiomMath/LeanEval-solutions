module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.LocalAlgebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Residue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.HyperplaneVal
public import StacksCore.FieldTheory.AlgebraicClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.ResidueAbs

set_option maxSynthPendingDepth 3

/-!
# The residue field model of `NonVertAt`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.GenPos

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem finiteDim_algClosure_residue [IsProper f] (hX : NPVar X k f) (y : CodimOne X) :
    letI := functionFieldAlgebra f
    letI := Rat.stalkAlgebra f y.1
    FiniteDimensional k (algebraicClosure k (IsLocalRing.ResidueField (X.presheaf.stalk y.1))) := by
  letI := functionFieldAlgebra f
  letI := Rat.stalkAlgebra f y.1
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI := Rat.essFiniteType_stalk f y.1
  haveI : IsScalarTower k (X.presheaf.stalk y.1) (IsLocalRing.ResidueField (X.presheaf.stalk y.1)) := inferInstance
  haveI : Algebra.EssFiniteType k (IsLocalRing.ResidueField (X.presheaf.stalk y.1)) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom k (X.presheaf.stalk y.1)
      (IsLocalRing.ResidueField (X.presheaf.stalk y.1))) IsLocalRing.residue_surjective
  exact finiteDimensional_algebraicClosure_of_essFiniteType _ _

theorem ord_zpow_aux {π : X.functionField} (hπ : π ≠ 0) (x : X) (e : ℤ) :
    X.ord (π ^ e) x = e * X.ord π x := by
  have hpow : ∀ n : ℕ, X.ord (π ^ n) x = n * X.ord π x := by
    intro n
    induction n with
    | zero => simp [KLOS.ord_one]
    | succ n ih =>
      rw [pow_succ, Scheme.ord_mul (pow_ne_zero n hπ) hπ, ih]; push_cast; ring
  cases e with
  | ofNat n => simpa using hpow n
  | negSucc n =>
    rw [zpow_negSucc, KLOS.ord_inv (pow_ne_zero _ hπ), hpow]
    rw [Int.negSucc_eq]; push_cast; ring

/-- **Residue model of `NonVertAt`.** -/
theorem nonVert_residue [IsProper f] (hX : NPVar X k f) (E : Div X) (y : CodimOne X) :
    letI := functionFieldAlgebra f
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ) (_ : FiniteDimensional k (algebraicClosure k κ))
      (ev : L k E →ₗ[k] κ), ∀ s t : L k E,
        NonVertAt (k := k) E y (s : X.functionField) (t : X.functionField) ↔
          ev s ≠ 0 ∧ Transcendental k (ev t / ev s) := by
  letI := functionFieldAlgebra f
  letI := Rat.stalkAlgebra f y.1
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI := Rat.essFiniteType_stalk f y.1
  haveI : IsScalarTower k (X.presheaf.stalk y.1) X.functionField := Rat.isScalarTower_stalk f y.1
  have hκ : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one y
  have hinj : Function.Injective (algebraMap (X.presheaf.stalk y.1) X.functionField) :=
    IsFractionRing.injective _ _
  let ι : (X.presheaf.stalk y.1) →ₗ[k] X.functionField :=
    (IsScalarTower.toAlgHom k (X.presheaf.stalk y.1) X.functionField).toLinearMap
  haveI : IsScalarTower k (X.presheaf.stalk y.1) (IsLocalRing.ResidueField (X.presheaf.stalk y.1)) :=
    inferInstance
  haveI : Algebra.EssFiniteType k (IsLocalRing.ResidueField (X.presheaf.stalk y.1)) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom k (X.presheaf.stalk y.1)
      (IsLocalRing.ResidueField (X.presheaf.stalk y.1))) IsLocalRing.residue_surjective
  haveI : IsDomain (X.presheaf.stalk y.1) := inferInstance
  obtain ⟨ev, hev⟩ := residue_model (k := k) (R := X.presheaf.stalk y.1) (K := X.functionField)
    hinj (fun z => X.ord z y.1)
    (fun a b ha hb => Scheme.ord_mul ha hb)
    (fun a ha => by
      have hx0 : algebraMap (X.presheaf.stalk y.1) X.functionField a ≠ 0 :=
        fun h => ha (hinj (by simpa using h))
      rw [Plin.mem_maximalIdeal_iff_ord y.2]
      simp [hx0])
    (fun z hz => Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 hz)
    π hπ0 hπ (fun e => by rw [ord_zpow_aux hπ0, hπ]; simp)
    (E y) (L k E)
    (fun s hs => by
      rcases (mem_L k hκ).1 hs with h | h
      · exact Or.inl h
      · exact Or.inr (h y))
  exact ⟨_, inferInstance, inferInstance, finiteDim_algClosure_residue hX y, ev, fun s t => hev s t⟩

end KLOS.NicePencil.GenPos

end
