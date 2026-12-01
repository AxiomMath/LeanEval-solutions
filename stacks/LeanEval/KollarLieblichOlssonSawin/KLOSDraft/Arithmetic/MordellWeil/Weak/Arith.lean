module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.ArithDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.SUnits.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Cl2.Final

set_option maxSynthPendingDepth 3

/-!
# Arithmetic finiteness (nodes `U`, `Cl2`, `ARITH`)

For a normal finitely generated `ℤ`-algebra `R` with `2 ∈ Rˣ` and fraction field `K`, the group
`Gsq R / (Kˣ)²` of square classes with even valuation at every height-one prime is finite.
This is `H¹_et(Spec R, μ₂)` (Kummer: `0 → Rˣ/2 → H¹(R, μ₂) → Pic(R)[2] → 0`).

* `units_fg` (`U`): `Rˣ` is finitely generated (Samuel 1966 / Roquette 1957; for number rings:
  Dirichlet, Mathlib `NumberField.Units`);
* `finite_Gsq_div_Usq` (`Cl2`): `Gsq/Usq ↪ Cl(R)[2]` is finite.  **Deep**: equivalent to finiteness
  of `H¹_et(Spec R[1/g], ℤ/2)` for regular `R[1/g]` (Deligne, SGA 4½ *Th. finitude*; Katz–Lang 1981),
  or by induction on `trdeg_ℚ K` using Mordell–Weil (finite generation of `Pic` of curves) in lower
  transcendence degree, base case number fields (Mathlib: class group finite).
* `finite_Gsq` (`ARITH`): the combination (easy group theory).
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak

variable {K : Type*} [Field K] (R : Subalgebra ℤ K)

/-- **(U)** The unit group of a finitely generated `ℤ`-algebra that is a domain is finitely
generated (number field case: S-unit theorem, Dirichlet). -/
theorem units_fg [NumberField K] [Algebra.FiniteType ℤ R] : Group.FG Rˣ :=
  SUnits.units_fg_numberField R

/-- **(Cl2)** `Gsq/Usq` is finite: it injects into `Cl(R)[2]`, finite for normal finitely generated
`ℤ`-algebras (Deligne finitude; Katz–Lang; or induction on transcendence degree). -/
theorem finite_Gsq_div_Usq [NumberField K] [IsModel R] :
    Finite (↥(Gsq R) ⧸ (Usq R).subgroupOf (Gsq R)) :=
  Cl2.finite_Gsq_div_Usq_of_integrallyClosed

theorem squares_le_Usq : squares K ≤ Usq R := le_sup_right

/-- `Usq/squares` is finite, from `U`. -/
theorem finite_Usq_div_squares [NumberField K] [Algebra.FiniteType ℤ R] [IsFractionRing R K] :
    Finite (↥(Usq R) ⧸ (squares K).subgroupOf (Usq R)) := by
  haveI : Group.FG Rˣ := units_fg R
  let U := Units.map (R.val.toMonoidHom : R →* K)
  have hU : ∀ u : Rˣ, U u ∈ Usq R := fun u => Subgroup.mem_sup_left ⟨u, rfl⟩
  let φ : Rˣ →* ↥(Usq R) ⧸ (squares K).subgroupOf (Usq R) :=
    (QuotientGroup.mk' _).comp (U.codRestrict (Usq R) hU)
  have hφ : Function.Surjective φ := by
    intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, ⟨u, rfl⟩, b, hb, rfl⟩ := Subgroup.mem_sup.1 hy
    refine ⟨u, ?_⟩
    refine (QuotientGroup.eq).2 ?_
    rw [Subgroup.mem_subgroupOf]
    convert hb using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact inv_mul_cancel_left _ _
  haveI : Group.FG (↥(Usq R) ⧸ (squares K).subgroupOf (Usq R)) := Group.fg_of_surjective hφ
  refine CommGroup.finite_of_fg_torsion _ fun q => ?_
  obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective q
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩
  refine (QuotientGroup.eq_one_iff _).2 ?_
  exact ⟨y, rfl⟩


theorem squares_le_Gsq [IsFractionRing R K] : squares K ≤ Gsq R := by
  rintro _ ⟨b, rfl⟩ p _ _
  exact ⟨1, b, by simp⟩

theorem Usq_le_Gsq [IsFractionRing R K] : Usq R ≤ Gsq R := by
  refine sup_le ?_ (squares_le_Gsq R)
  rintro _ ⟨r, rfl⟩ p hp _
  haveI := hp
  refine ⟨Units.map (algebraMap R (localRing R p) : R →* localRing R p) r, 1, ?_⟩
  ext
  simp [localRing]
  rfl

/-- **(ARITH)** The group of square classes unramified in codimension one over `R` is finite. -/
theorem finite_Gsq [NumberField K] [IsModel R] :
    Finite (↥(Gsq R) ⧸ (squares K).subgroupOf (Gsq R)) := by
  have h1 := finite_Gsq_div_Usq R
  have h2 := finite_Usq_div_squares R
  have hH : squares K ≤ Usq R := squares_le_Usq R
  have hU : Usq R ≤ Gsq R := Usq_le_Gsq R
  have hmul := Subgroup.relIndex_mul_relIndex (squares K) (Usq R) (Gsq R) hH hU
  have e1 : (Usq R).relIndex (Gsq R) ≠ 0 := by
    rw [Subgroup.relIndex]
    exact (Subgroup.finiteIndex_iff_finite_quotient.2 h1).index_ne_zero
  have e2 : (squares K).relIndex (Usq R) ≠ 0 := by
    rw [Subgroup.relIndex]
    exact (Subgroup.finiteIndex_iff_finite_quotient.2 h2).index_ne_zero
  have e3 : (squares K).relIndex (Gsq R) ≠ 0 := by
    rw [← hmul]; exact mul_ne_zero e2 e1
  have : ((squares K).subgroupOf (Gsq R)).FiniteIndex := ⟨e3⟩
  exact Subgroup.finiteIndex_iff_finite_quotient.1 this

end KLOS.MordellWeil.Weak

end
