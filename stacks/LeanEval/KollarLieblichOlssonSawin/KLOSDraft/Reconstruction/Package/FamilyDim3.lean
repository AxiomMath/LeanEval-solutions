module

public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality

set_option maxSynthPendingDepth 3

/-!
# Finite type schemes over a field have finite dimension

A quasi-compact scheme locally of finite type over a field has finitely many irreducible
components, each of finite delta-dimension; [Stacks, Tag 02QO] read as a bound
(`Stacks.Chow.topologicalKrullDim_le_of_schemeDeltaDimension_le`) turns a bound on the
delta-dimension into a bound on the topological dimension.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

/-- (B4) A quasi-compact finite type scheme over a field has finite dimension. -/
theorem topologicalKrullDim_lt_top {X : Scheme.{u}} {κ : Type u} [Field κ] (g : X ⟶ Spec (.of κ))
    [LocallyOfFiniteType g] [QuasiCompact g] : topologicalKrullDim X < ⊤ := by
  set C := Stacks.Chow.fieldChowSituation κ
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian X := ⟨⟩
  have hfin : Finite (irreducibleComponents X) :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  have := Fintype.ofFinite (irreducibleComponents X)
  let δ : irreducibleComponents X → ℤ := fun Z => Stacks.Chow.deltaDimension C g
    ⟨Z, Z.2.1, isClosed_of_mem_irreducibleComponents (Z : Set X) Z.2⟩
  set n : ℕ := Finset.univ.sup fun Z => (δ Z).toNat
  have hle : Stacks.Chow.schemeDeltaDimension C g ≤ ((n : ℤ) : EInt) := by
    rw [Stacks.Chow.schemeDeltaDimension_eq_iSup]
    refine iSup_le fun Z => ?_
    have h1 : δ Z ≤ (n : ℤ) := by
      have : (δ Z).toNat ≤ n := Finset.le_sup (f := fun Z => (δ Z).toNat) (Finset.mem_univ Z)
      omega
    exact WithBotTop.coe_le_coe.mpr h1
  have := Stacks.Chow.topologicalKrullDim_le_of_schemeDeltaDimension_le C (fun _ _ => rfl) g n hle
  exact this.trans_lt (WithBot.coe_lt_coe.mpr (ENat.coe_lt_top n))

end KLOS.Family

end
