module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
public import Mathlib.Topology.KrullDimension

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# PV: cohomological dimension of curves and finite sets (leaf)

The three "dimension" fields of `PVVanishing` (`B_neg`, `B_high`, `Z_pos`) follow from degree part of the
trace formula `LAdicSheaf.traceFormula`: `H^i_c(X_k̄, F) ≠ 0 → 0 ≤ i ≤ 2 dim X`.

* `subsingleton_geometricCohomology_of_neg` : `H^i_c = 0` for `i < 0` (`B_neg`);
* `subsingleton_geometricCohomology_of_dim_le_one` : `dim X ≤ 1 → H^i_c = 0` for `i ≥ 3` (`B_high`);
* `subsingleton_geometricCohomology_of_dim_le_zero` : `dim X ≤ 0 → H^i_c = 0` for `i ≥ 1` (`Z_pos`,
  `Z` a finite set of closed points, of Krull dimension `0`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.PV

universe u

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)
variable [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
  ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
    (SmallEtale.topology B S.1 S.property)
    (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
variable [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
  HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [∀ n : ℕ, HasWeakSheafify
  (SmallEtale.topology B X.1 X.property)
  (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [IsNoetherian X.1] [Fact ℓ.Prime]
variable {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  (hℓp : ℓ ≠ p) (F : LAdicSheaf.{u, u + 1} B X ℓ)

include hcard hℓp

/-- `H^i_c(X_k̄, F) = 0` for `i < 0`. -/
theorem subsingleton_geometricCohomology_of_neg (i : ℤ) (hi : i < 0) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) := by
  by_contra h
  rw [not_subsingleton_iff_nontrivial] at h
  have := (LAdicSheaf.traceFormula B X ℓ f j kbar p q hcard hℓp F).2.1 i h
  omega

/-- `H^i_c(X_k̄, F) = 0` for `i > 2 n` when `dim X ≤ n`. -/
theorem subsingleton_geometricCohomology_of_dim_le (n : ℕ)
    (hX : topologicalKrullDim X.1 ≤ n) (i : ℤ) (hi : 2 * (n : ℤ) < i) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) := by
  by_contra h
  rw [not_subsingleton_iff_nontrivial] at h
  obtain ⟨_, d, hd, hid⟩ := (LAdicSheaf.traceFormula B X ℓ f j kbar p q hcard hℓp F).2.1 i h
  have hdn : d ≤ n := by
    have : ((d : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := hd ▸ hX
    exact_mod_cast this
  omega

/-- Curves: `H^i_c(X_k̄, F) = 0` for `i ≥ 3` when `dim X ≤ 1` (`PVVanishing.B_high`). -/
theorem subsingleton_geometricCohomology_of_dim_le_one
    (hX : topologicalKrullDim X.1 ≤ 1) (i : ℤ) (hi : 3 ≤ i) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) :=
  subsingleton_geometricCohomology_of_dim_le B X ℓ f j kbar p q hcard hℓp F 1
    (by exact_mod_cast hX) i (by omega)

/-- Finite sets of closed points: `H^i_c(X_k̄, F) = 0` for `i ≥ 1` when `dim X ≤ 0`
(`PVVanishing.Z_pos`). -/
theorem subsingleton_geometricCohomology_of_dim_le_zero
    (hX : topologicalKrullDim X.1 ≤ 0) (i : ℤ) (hi : 1 ≤ i) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) :=
  subsingleton_geometricCohomology_of_dim_le B X ℓ f j kbar p q hcard hℓp F 0
    (by exact_mod_cast hX) i (by omega)

end DirichletWeylBound.CharSum.PV
