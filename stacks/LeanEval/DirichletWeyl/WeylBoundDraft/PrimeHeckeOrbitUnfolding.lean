module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeOrbit
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPrimeHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUnfolding

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeOrbitUnfolding
open Matrix Matrix.SpecialLinearGroup OnePoint PrimeHeckeRepresentatives PrimeHeckeCovariance
open PrimeHeckeAction PrimeHeckeSection PrimeHeckeL2 PrimeHeckeProjectiveAction PrimeHeckeOrbit
open CongruenceSubgroup MeasureTheory HyperbolicQuotient CompactQuotientL2 CuspidalZeroMode
open scoped MatrixGroups Pointwise
variable (p : ℕ) [Fact p.Prime] {q : ℕ} (hpq : p.Coprime q)

/-- The actual base-branch stabilizer inside the effective congruence group. -/
abbrev stabilizer (i : Index p) : Subgroup (effectiveGamma0 q) := MulAction.stabilizer (effectiveGamma0 q) i

/-- Genuine weighted branch pairing of original quotient representatives. -/
def weightedPair (χ : DirichletCharacter ℂ q) (F G : DomainL2 q) (i : Index p) (z : UpperHalfPlane) : ℂ :=
  weight p χ i*representative χ F (real p i • z)*star (representative χ G z)

lemma representative_gamma0 (χ : DirichletCharacter ℂ q) (F : DomainL2 q) (g : Gamma0 q) (z : UpperHalfPlane) :
    representative χ F (g.val • z)=KloostermanCosets.nebentypus χ g*representative χ F z := by
  simpa only [gamma0Projection_smul,EffectiveNebentypus.character_projection] using!
    representative_automorphic χ F (gamma0Projection q g) z

include hpq in
lemma weightedPair_gamma0 (χ : DirichletCharacter ℂ q) (F G : DomainL2 q)
    (i : Index p) (g : Gamma0 q) (z : UpperHalfPlane) :
    weightedPair p χ F G i (g.val • z)=weightedPair p χ F G (reindex p g.val i) z := by
  have hn : KloostermanCosets.nebentypus χ g*star (KloostermanCosets.nebentypus χ g)=1 := by
    simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      KloostermanCosets.norm_nebentypus,one_pow,Complex.ofReal_one]
  simp only [weightedPair,point_factorization p hpq,representative_gamma0,star_mul]
  rw [← mul_assoc (weight p χ i),weight_covariance p hpq]
  calc
    _ = (weight p χ (reindex p g.val i)*representative χ F (real p (reindex p g.val i) • z)*
        star (representative χ G z))*(KloostermanCosets.nebentypus χ g*star (KloostermanCosets.nebentypus χ g)) := by ring
    _ = _ := by rw [hn,mul_one]

include hpq in
lemma weightedPair_smul (χ : DirichletCharacter ℂ q) (F G : DomainL2 q)
    (i : Index p) (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    weightedPair p χ F G i (g • z)=weightedPair p χ F G (g⁻¹ • i) z := by
  obtain ⟨a,rfl⟩ := gamma0Projection_surjective q g
  rw [← map_inv,projection_smul]
  simpa only [Subgroup.coe_inv,inv_inv,gamma0Projection_smul] using!
    weightedPair_gamma0 p hpq χ F G i a z

include hpq in
lemma weightedPair_invariant (χ : DirichletCharacter ℂ q) (F G : DomainL2 q)
    (i : Index p) (h : stabilizer p (q := q) i) (z : UpperHalfPlane) :
    weightedPair p χ F G i (h • z)=weightedPair p χ F G i z := by
  have hh : h.val⁻¹ • i=i := MulAction.mem_stabilizer_iff.mp ((stabilizer p i).inv_mem h.property)
  change weightedPair p χ F G i (h.val • z)=_
  rw [weightedPair_smul p hpq,hh]

variable [NeZero q]

lemma weightedPair_integrable (χ : DirichletCharacter ℂ q) (F G : DomainL2 q) (i : Index p) :
    IntegrableOn (weightedPair p χ F G i) (gamma0Domain q) := by
  have h := (OriginalRationalPairing.integrable_pair χ (rational p i) F G).const_mul (weight p χ i)
  change IntegrableOn (fun z => weight p χ i*(representative χ F (real p i • z)*star (representative χ G z))) (gamma0Domain q) at h
  change IntegrableOn (fun z => weight p χ i*representative χ F (real p i • z)*star (representative χ G z)) (gamma0Domain q)
  simpa only [mul_assoc] using h

include hpq in
lemma weightedPair_coset_integrable (χ : DirichletCharacter ℂ q) (F G : DomainL2 q) (i : Index p) :
    IntegrableOn (weightedPair p χ F G i) (PoincareUnfolding.cosetDomain (stabilizer p (q := q) i) (gamma0Domain q)) := by
  let : Fintype (effectiveGamma0 q ⧸ stabilizer p (q := q) i) :=
    Fintype.ofEquiv (Index p) (cosetEquiv p q hpq i).symm
  apply integrableOn_finite_iUnion.mpr
  intro x
  apply ((measurePreserving_smul (Quotient.out x)⁻¹ volume).integrableOn_image
    (measurableEmbedding_const_smul _)).mpr
  simpa only [Function.comp_def,weightedPair_smul p hpq,inv_inv] using
    weightedPair_integrable p χ F G (Quotient.out x • i)

omit [NeZero q] in
lemma coset_fundamental (i : Index p) :
    IsFundamentalDomain (stabilizer p (q := q) i)
      (PoincareUnfolding.cosetDomain (stabilizer p (q := q) i) (gamma0Domain q)) volume :=
  PoincareUnfolding.cosetDomain_fundamental _ (measurableSet_gamma0Domain q)
    (gamma0Domain_fundamental q) (fun g hg => gamma0Domain_disjoint g hg)

include hpq in
lemma sum_integral_unfold (χ : DirichletCharacter ℂ q) (F G : DomainL2 q) (i : Index p) :
    (∑ j : Index p, ∫ z in gamma0Domain q, weightedPair p χ F G j z) =
      ∫ z in PoincareUnfolding.cosetDomain (stabilizer p (q := q) i) (gamma0Domain q),
        weightedPair p χ F G i z := by
  let : Fintype (effectiveGamma0 q ⧸ stabilizer p (q := q) i) :=
    Fintype.ofEquiv (Index p) (cosetEquiv p q hpq i).symm
  have h := PoincareUnfolding.integral_coset_unfold (stabilizer p (q := q) i)
    (measurableSet_gamma0Domain q) (gamma0Domain_fundamental q)
    (fun g hg => gamma0Domain_disjoint g hg) (coset_fundamental p i)
    (weightedPair_invariant p hpq χ F G i) (weightedPair_coset_integrable p hpq χ F G i)
  simp only [weightedPair_smul p hpq,inv_inv] at h
  have hsum (z : UpperHalfPlane) :
      (∑' x : effectiveGamma0 q ⧸ stabilizer p (q := q) i,
        weightedPair p χ F G (Quotient.out x • i) z) = ∑ j : Index p, weightedPair p χ F G j z := by
    calc
      _ = ∑' x : effectiveGamma0 q ⧸ stabilizer p (q := q) i,
          weightedPair p χ F G (cosetEquiv p q hpq i x) z := by
        apply tsum_congr
        intro x
        rw [cosetEquiv_out]
      _ = _ := ((cosetEquiv p q hpq i).tsum_eq (fun j => weightedPair p χ F G j z)).trans (tsum_fintype _)
  simp_rw [hsum] at h
  rw [integral_finsetSum _ (fun j _ => weightedPair_integrable p χ F G j)] at h
  exact h

include hpq in
lemma inner_unfold (χ : DirichletCharacter ℂ q) (F G : DomainL2 q) (i : Index p) :
    inner ℂ G (operator p hpq χ F)=(Real.sqrt p : ℂ)⁻¹*
      ∫ z in PoincareUnfolding.cosetDomain (stabilizer p (q := q) i) (gamma0Domain q),
        weightedPair p χ F G i z := by
  rw [← sum_integral_unfold p hpq χ F G i]
  change inner ℂ G (value p χ F)=_
  rw [value,inner_smul_right,inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right,branch,OriginalRationalPairing.inner_change_domain]
  rw [← OriginalRationalPairing.change_domain]
  rw [← integral_const_mul]
  congr 1
  funext z
  simp only [weightedPair,OriginalRationalPullbackL2.pullback,mul_assoc,Complex.star_def]
  rfl

end DirichletWeylBound.PrimeHeckeOrbitUnfolding
