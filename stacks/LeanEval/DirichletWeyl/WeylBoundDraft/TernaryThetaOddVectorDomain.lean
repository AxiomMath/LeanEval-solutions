module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPrincipalDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorSourceAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorDomain
open HyperbolicQuotient MeasureTheory CongruenceSubgroup
open TernaryThetaOddSourceLevel

/-- The literal principal source cover used by every actual odd vector component. -/
abbrev group (N : ℕ) := TernaryThetaPrincipalDomain.group (18*N)
abbrev domain (N : ℕ) := TernaryThetaPrincipalDomain.domain (18*N)

lemma group_le (N : ℕ) : group N≤effectiveGamma0 N := by
  apply Subgroup.map_mono
  intro g hg
  have hn := gamma_reduce (dvd_mul_left N 18) hg
  exact (Gamma_mem.mp hn).2.2.1

/-- Exact effective index of Γ(18N) in the original Γ₀(N), without dropping ±1 or local3. -/
def coveringDegree (N : ℕ) : ℕ := (group N).relIndex (effectiveGamma0 N)

lemma coveringDegree_pos (N : ℕ) [NeZero N] : 0<coveringDegree N := by
  exact Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero
    (H:=(group N).subgroupOf (effectiveGamma0 N)))

lemma coveringDegree_mul_index (N : ℕ) :
    coveringDegree N*(effectiveGamma0 N).index=(group N).index :=
  Subgroup.relIndex_mul_index (group_le N)

lemma measurableSet_domain (N : ℕ) : MeasurableSet (domain N) :=
  TernaryThetaPrincipalDomain.measurableSet_domain (18*N)

lemma fundamental (N : ℕ) : IsFundamentalDomain (group N) (domain N) volume :=
  TernaryThetaPrincipalDomain.fundamental (18*N)

lemma volume_pos (N : ℕ) : 0<volume (domain N) :=
  TernaryThetaPrincipalDomain.volume_pos (18*N)

lemma volume_lt_top (N : ℕ) [NeZero N] : volume (domain N)<⊤ :=
  TernaryThetaPrincipalDomain.volume_lt_top (18*N)

end DirichletWeylBound.TernaryThetaOddVectorDomain
