module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaPrincipalDomain
open HyperbolicQuotient MeasureTheory CongruenceSubgroup
open scoped MatrixGroups

/-- Effective principal congruence group: the action kernel {±1} is already removed. -/
def group (N : ℕ) : Subgroup EffectiveModular := (Gamma N).map effectiveProjection

instance finiteIndex (N : ℕ) [NeZero N] : (group N).FiniteIndex :=
  ⟨ne_zero_of_dvd_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := Gamma N))
    (Subgroup.index_map_dvd (Gamma N) effectiveProjection_surjective)⟩

lemma group_le (N : ℕ) : group N ≤ effectiveGamma0 N := by
  apply Subgroup.map_mono
  intro g hg
  exact (Gamma_mem.mp hg).2.2.1

/-- Actual measurable finite union of modular tiles for the principal group. -/
def domain (N : ℕ) : Set UpperHalfPlane := subgroupDomain (group N)

lemma measurableSet_domain (N : ℕ) : MeasurableSet (domain N) :=
  measurableSet_subgroupDomain _

lemma fundamental (N : ℕ) : IsFundamentalDomain (group N) (domain N) volume :=
  subgroupDomain_fundamental _

lemma volume_pos (N : ℕ) : 0<volume (domain N) := subgroupDomain_volume_pos _

lemma volume_lt_top (N : ℕ) [NeZero N] : volume (domain N)<⊤ :=
  subgroupDomain_volume_lt_top _

/-- The exact effective-domain covering degree relative to Γ₀(N), kept in lift normalization. -/
def coveringDegree (N : ℕ) : ℕ := (group N).relIndex (effectiveGamma0 N)

lemma coveringDegree_pos (N : ℕ) [NeZero N] : 0<coveringDegree N := by
  exact Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=(group N).subgroupOf (effectiveGamma0 N)))

lemma coveringDegree_mul_index (N : ℕ) :
    coveringDegree N*(effectiveGamma0 N).index=(group N).index :=
  Subgroup.relIndex_mul_index (group_le N)

end DirichletWeylBound.TernaryThetaPrincipalDomain
