module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFrequency
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPrincipalInvariant
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPrincipalDomain
public import Mathlib.GroupTheory.GroupAction.Quotient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaEffectiveOrbits
open UpperHalfPlane Matrix CongruenceSubgroup
open TernaryTraceZero TernaryThetaDiscriminant TernaryThetaCosetArithmetic
open TernaryThetaCosetKernel TernaryThetaPrincipalInvariant TernaryThetaDualAction
open TernaryThetaFrequency TernaryThetaPrincipalDomain HyperbolicQuotient
open scoped MatrixGroups

lemma point_injective (N : ℕ) [NeZero N] (r : Residues N) : Function.Injective (point N r) := by
  intro w v h
  apply (fiberEquiv N r).injective
  apply Subtype.ext
  exact realParameter_injective N h

lemma reindex_one (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3 → ℤ) :
    reindex (1:Gamma N) r w = w := by
  apply (fiberEquiv N r).injective
  apply Subtype.ext
  change representative N r+scale N (reindex (1:Gamma N) r w)=representative N r+scale N w
  rw [reindex_coordinates]
  exact action_one N _

lemma reindex_mul (N : ℕ) [NeZero N] (r : Residues N) (g h : Gamma N) (w : Fin 3 → ℤ) :
    reindex (g*h) r w = reindex g r (reindex h r w) := by
  apply (fiberEquiv N r).injective
  apply Subtype.ext
  change representative N r+scale N (reindex (g*h) r w)=representative N r+scale N (reindex g r (reindex h r w))
  rw [reindex_coordinates,reindex_coordinates,reindex_coordinates]
  exact action_mul (principal g) (principal h) _

def reindexHom (N : ℕ) [NeZero N] (r : Residues N) : Gamma N →* Equiv.Perm (Fin 3 → ℤ) where
  toFun g := reindex g r
  map_one' := Equiv.ext (reindex_one N r)
  map_mul' g h := Equiv.ext (reindex_mul N r g h)

/-- Projection onto the actual effective principal group, with central kernel removed. -/
def projection (N : ℕ) : Gamma N →* group N where
  toFun g := ⟨effectiveProjection g.val,⟨g.val,g.property,rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

lemma projection_surjective (N : ℕ) : Function.Surjective (projection N) := by
  rintro ⟨g,hg⟩
  obtain ⟨a,ha,rfl⟩ := hg
  exact ⟨⟨a,ha⟩,rfl⟩

lemma projection_kernel (N : ℕ) [NeZero N] (r : Residues N) :
    (projection N).ker ≤ (reindexHom N r).ker := by
  intro g hg
  have hh : effectiveProjection g.val=1 := congrArg Subtype.val hg
  obtain h|h := (effectiveProjection_eq_one_iff g.val).mp hh
  all_goals
    apply Equiv.ext
    intro w
    apply point_injective N r
    change point N r (reindex g r w)=point N r w
    rw [point_action]
    funext i
    fin_cases i <;> simp [TernaryThetaInvariant.realMatrix,h,conjugate]

def effectiveReindex (N : ℕ) [NeZero N] (r : Residues N) : group N →* Equiv.Perm (Fin 3 → ℤ) :=
  (projection N).liftOfSurjective (projection_surjective N) ⟨reindexHom N r,projection_kernel N r⟩

lemma effectiveReindex_projection (N : ℕ) [NeZero N] (r : Residues N) (g : Gamma N) :
    effectiveReindex N r (projection N g) = reindex g r := by
  simp [effectiveReindex,MonoidHom.liftOfSurjective,reindexHom]

lemma index_reindex (N : ℕ) [NeZero N] (r : Residues N) (g : Gamma N) (w : Fin 3 → ℤ) :
    index N r (reindex g r w)=index N r w := by
  apply frequency_injective N r
  rw [←quadratic_point,←quadratic_point,point_action,quadratic_conjugate]

lemma index_effectiveReindex (N : ℕ) [NeZero N] (r : Residues N) (g : group N) (w : Fin 3 → ℤ) :
    index N r (effectiveReindex N r g w)=index N r w := by
  obtain ⟨a,rfl⟩ := projection_surjective N g
  rw [effectiveReindex_projection]
  exact index_reindex N r a w

/-- Genuine quadratic fiber, including every zero and nonzero isotropic point. -/
abbrev Fiber (N : ℕ) (r : Residues N) (n : ℤ) := {w : Fin 3 → ℤ // index N r w=n}

instance fiberAction (N : ℕ) [NeZero N] (r : Residues N) (n : ℤ) : MulAction (group N) (Fiber N r n) where
  smul g w := ⟨effectiveReindex N r g w,index_effectiveReindex N r g w |>.trans w.property⟩
  one_smul w := Subtype.ext (by change effectiveReindex N r 1 w=w.val;rw [map_one];rfl)
  mul_smul g h w := Subtype.ext (by change effectiveReindex N r (g*h) w=effectiveReindex N r g (effectiveReindex N r h w);rw [map_mul];rfl)

/-- Orbits are taken by the effective group, so there is no hidden ±1 multiplicity. -/
abbrev Orbits (N : ℕ) [NeZero N] (r : Residues N) (n : ℤ) :=
  Quotient (MulAction.orbitRel (group N) (Fiber N r n))

end DirichletWeylBound.TernaryThetaEffectiveOrbits
