module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeProjectiveAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeOrbit
open Matrix Matrix.SpecialLinearGroup OnePoint PrimeHeckeRepresentatives PrimeHeckeProjectiveAction
open CongruenceSubgroup HyperbolicQuotient
open scoped MatrixGroups
variable (p : ℕ) [Fact p.Prime] (q : ℕ)

/-- An actual Gamma0(q) matrix realizing each finite projective branch. -/
def orbitMatrix (b : ZMod p) : Gamma0 q :=
  let k : ℤ := ((b-(q : ZMod p)⁻¹).val : ℤ)
  ⟨⟨!![1,k;(q:ℤ),1+(q:ℤ)*k],by simp [Matrix.det_fin_two_of,mul_comm]⟩,
    Gamma0_mem.mpr (by simp)⟩

lemma orbitMatrix_infty (hpq : p.Coprime q) (b : ZMod p) :
    reindex p (orbitMatrix p q b).val ∞=(b : Index p) := by
  have hq : (q : ZMod p)≠0 := ((ZMod.isUnit_iff_coprime q p).mpr hpq.symm).ne_zero
  rw [reindex_infty]
  simp [orbitMatrix,hq]
  field_simp
  ring

/-- The genuine effective projective orbit of infinity is the whole p+1-element index set. -/
lemma orbit_infty_surjective (hpq : p.Coprime q) (i : Index p) :
    ∃ g : effectiveGamma0 q, g • (∞ : Index p)=i := by
  induction i using OnePoint.rec with
  | infty => exact ⟨1,one_smul _ _⟩
  | coe b =>
    refine ⟨gamma0Projection q (orbitMatrix p q b)⁻¹,?_⟩
    rw [projection_smul]
    simpa only [Subgroup.coe_inv,inv_inv] using orbitMatrix_infty p q hpq b

/-- Every base branch has the genuine full projective orbit. -/
lemma orbit_surjective (hpq : p.Coprime q) (i j : Index p) :
    ∃ g : effectiveGamma0 q, g • i=j := by
  obtain ⟨a,ha⟩ := orbit_infty_surjective p q hpq i
  obtain ⟨b,hb⟩ := orbit_infty_surjective p q hpq j
  refine ⟨b*a⁻¹,?_⟩
  rw [mul_smul,← ha,inv_smul_smul,hb]

/-- A genuine quotient-to-index equivalence, not assumed coset completeness. -/
def cosetEquiv (hpq : p.Coprime q) (i : Index p) :
    (effectiveGamma0 q ⧸ MulAction.stabilizer (effectiveGamma0 q) i) ≃ Index p :=
  Equiv.ofBijective (MulAction.ofQuotientStabilizer (effectiveGamma0 q) i)
    ⟨MulAction.injective_ofQuotientStabilizer _ _,by
      intro j
      obtain ⟨g,hg⟩ := orbit_surjective p q hpq i j
      exact ⟨QuotientGroup.mk g,hg⟩⟩

lemma cosetEquiv_mk (hpq : p.Coprime q) (i : Index p) (g : effectiveGamma0 q) :
    cosetEquiv p q hpq i (QuotientGroup.mk g)=g • i := rfl

lemma cosetEquiv_out (hpq : p.Coprime q) (i : Index p)
    (x : effectiveGamma0 q ⧸ MulAction.stabilizer (effectiveGamma0 q) i) :
    cosetEquiv p q hpq i x=Quotient.out x • i := by
  have h := cosetEquiv_mk p q hpq i (Quotient.out x)
  simpa only [QuotientGroup.out_eq'] using h

end DirichletWeylBound.PrimeHeckeOrbit
