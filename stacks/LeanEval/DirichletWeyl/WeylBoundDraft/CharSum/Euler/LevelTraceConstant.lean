module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.LevelTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantLevelExtComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.TraceFormulaDctfFinal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilComparisonConstantCoefficients
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoverDeckPerfect
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicLevelTraceFormula

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-E L0': the hypotheses of L0 for the constant ℓ-adic sheaf

For `ℓ ≠ p`, the level sheaves `ℤ/ℓⁿ⁺¹` of `LAdicSheaf.constantSystem` are pow-exact
(`powExact_etaleLevel_constantSystem`) and the complexes `RΓ_c(X_k̄, ℤ/ℓⁿ⁺¹)` are perfect
(`isPerfect_levelComplex_constantSystem`), so L0 holds unconditionally
(`eulerChar_constantSystem_cast_eq_traceAtLevel_of_ne`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale
open Stacks.Frobenius Stacks.InverseSystem CategoryTheory.FilteredDerived Stacks.Trace

universe u v

namespace DirichletWeylBound.CharSum

open Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-- Pow-exactness transports along isomorphisms. -/
theorem powExact_of_iso {C : Type*} [Category* C] [Abelian C] {p m : ℕ} {A A' : C}
    (e : A ≅ A') (h : PowExact p m A) : PowExact p m A' := by
  intro a ha T x hx
  have hx' : (x ≫ e.inv) ≫ ((p ^ a) • 𝟙 A) = 0 := by
    rw [Category.assoc, ← Abelian.nsmul_id_comp, ← Category.assoc, hx, zero_comp]
  obtain ⟨T', π, hπ, y, hy⟩ := h a ha (x ≫ e.inv) hx'
  refine ⟨T', π, hπ, y ≫ e.hom, ?_⟩
  have := congrArg (· ≫ e.hom) hy
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at this
  rw [this, Category.assoc, Abelian.nsmul_id_comp e.hom]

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
variable [AlgebraicGeometry.IsNoetherian X.1] [Fact ℓ.Prime]

variable {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- The levels of the constant ℓ-adic sheaf are pow-exact. -/
theorem powExact_etaleLevel_constantSystem (n : ℕ) :
    PowExact ℓ (n + 1) (LAdicSheaf.etaleLevel B X ℓ (LAdicSheaf.constantSystem B X ℓ) n) :=
  powExact_of_iso (LAdicSheaf.etaleLevelConstantSystemIso B X ℓ n).symm
    (powExact_constantSheaf_zmod ℓ (n + 1) X.1)

/-- The level complexes of the constant ℓ-adic sheaf lie in `D_ctf`. -/
theorem isCtf_levelComplex_constantSystem (n : ℕ) :
    IsCtf B X (ZMod (ℓ ^ (n + 1)))
      (DerivedCategory.Q.obj (LAdicSheaf.levelComplex B X ℓ
        (LAdicSheaf.constantSystem B X ℓ) n).obj) :=
  IsCtf.of_iso B X _ (DerivedCategory.Q.mapIso
    (((HomologicalComplex.singleMapHomologicalComplex
      (constantSheaf X.obj.smallEtaleTopology (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))))
        (ComplexShape.up ℤ) 0).app (ModuleCat.of _ (ULift.{u + 1} (ZMod (ℓ ^ (n + 1)))))) ≪≫
      (CochainComplex.singleFunctor _ 0).mapIso
        (LAdicSheaf.etaleLevelConstantSystemIso B X ℓ n).symm))
    (isCtf_constantCoefficients B (ZMod (ℓ ^ (n + 1))) X)

variable [IsAlgClosed kbar] [CharP kbar p] [Algebra.IsAlgebraic k kbar]

include hcard in
/-- The complexes `RΓ_c(X_k̄, ℤ/ℓⁿ⁺¹)` are perfect for `ℓ ≠ p`. -/
theorem isPerfect_levelComplex_constantSystem (hℓp : ℓ ≠ p) (n : ℕ) :
    StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ (LAdicSheaf.constantSystem B X ℓ) n))) := by
  let : Fintype (rationalPoints f) := @Fintype.ofFinite _ (finite_rationalPoints f)
  exact (perfectDerivedTrace_compactSupportFrobenius_eq_sum_of_isCtf_of_properDirectImageCtfInput
    (kbar := kbar) (p := p) (q := q) (hcard := hcard)
    (natCard_zmod_pow_ne_zero_of_ne_char ℓ p hℓp n) (properDirectImageCtfInput B _) f j _
    X.property (isCtf_levelComplex_constantSystem B X ℓ n)).choose_spec.choose

include hcard in
/-- **L0 for the constant sheaf, unconditional**: for `ℓ ≠ p`, the Euler characteristic of
`ℚ_ℓ` on `X` reduced mod `ℓⁿ⁺¹` is the trace of the identity on `RΓ_c(X_k̄, ℤ/ℓⁿ⁺¹)`. -/
theorem eulerChar_constantSystem_cast_eq_traceAtLevel_of_ne (hℓp : ℓ ≠ p) (n : ℕ) :
    ((eulerChar B X ℓ f j kbar (LAdicSheaf.constantSystem B X ℓ) : ℤ) : ZMod (ℓ ^ (n + 1))) =
      traceAtLevel ((LAdicSheaf.geometricPerfectTower B X ℓ f j kbar p q hcard
        (LAdicSheaf.constantSystem B X ℓ) (powExact_etaleLevel_constantSystem B X ℓ)
        (isPerfect_levelComplex_constantSystem B X ℓ f j kbar p q hcard hℓp)).pow 0) n :=
  eulerChar_constantSystem_cast_eq_traceAtLevel B X ℓ f j kbar p q hcard _ _ n

end DirichletWeylBound.CharSum
