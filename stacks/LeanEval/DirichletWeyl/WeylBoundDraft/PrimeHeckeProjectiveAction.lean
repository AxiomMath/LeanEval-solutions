module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeDistinct
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus
public import Mathlib.GroupTheory.GroupAction.Quotient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeProjectiveAction
open Matrix Matrix.SpecialLinearGroup OnePoint PrimeHeckeRepresentatives PrimeHeckeDistinct
open CongruenceSubgroup HyperbolicQuotient
open scoped MatrixGroups
variable (p : ℕ) [Fact p.Prime] (q : ℕ)

lemma reindex_one (i : Index p) : reindex p (1 : PrimeHeckeRepresentatives.SL2) i=i := by
  induction i using OnePoint.rec <;> simp [reindex_infty,reindex_coe]

lemma reindex_neg_one (i : Index p) : reindex p (-1 : PrimeHeckeRepresentatives.SL2) i=i := by
  induction i using OnePoint.rec <;> simp [reindex_infty,reindex_coe]

/-- Inversion turns the actual right-coset permutation into a left action. -/
def integralPerm : Gamma0 q →* Equiv.Perm (Index p) where
  toFun g := reindex p g.val⁻¹
  map_one' := by ext i; exact reindex_one p i
  map_mul' g h := by
    ext i
    change reindex p (g.val*h.val)⁻¹ i=reindex p g.val⁻¹ (reindex p h.val⁻¹ i)
    rw [_root_.mul_inv_rev,reindex_mul]

lemma integralPerm_kernel : (gamma0Projection q).ker ≤ (integralPerm p q).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  ext i
  change reindex p g.val⁻¹ i=i
  rcases (gamma0Projection_eq_one_iff g).mp (MonoidHom.mem_ker.mp hg) with hg | hg
  · rw [hg,inv_one,reindex_one]
  · rw [hg]
    simpa using reindex_neg_one p i

/-- The projective action genuinely descends to the effective original congruence group. -/
def perm : effectiveGamma0 q →* Equiv.Perm (Index p) :=
  (gamma0Projection q).liftOfSurjective (gamma0Projection_surjective q)
    ⟨integralPerm p q,integralPerm_kernel p q⟩

lemma perm_projection (g : Gamma0 q) : perm p q (gamma0Projection q g)=integralPerm p q g := by
  simp [perm]

instance indexAction : MulAction (effectiveGamma0 q) (Index p) :=
  MulAction.compHom (Index p) (perm p q)

lemma projection_smul (g : Gamma0 q) (i : Index p) :
    gamma0Projection q g • i=reindex p g.val⁻¹ i := by
  change perm p q (gamma0Projection q g) i=_
  rw [perm_projection]
  rfl

end DirichletWeylBound.PrimeHeckeProjectiveAction
