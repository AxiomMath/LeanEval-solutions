module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.BasisPoleGenusBound
public import LeanEval.Chowla.ChowlaDraft.KloostermanCover

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Pole divisors of Artin–Schreier differences

Pole divisors of functions in a function field: `polarDivisor (y^p - y) = p • polarDivisor y` in the relevant range, behaviour under inversion, and degree comparisons used to control genus of Artin–Schreier covers.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc WithZero Classical
open WithZero
noncomputable section
variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

omit [Algebra k K] [IsScalarTower k k[X] K] in
/-- Every function belongs to its actual pole space, including the zero function. -/
theorem memRRspace_polarDivisor_all (x : K) : memRRspace k K (polarDivisor k K x) x := by
  by_cases hx : x=0
  · subst x
    exact memRRspace.zero_mem _ _ _
  · exact memRRspace_polarDivisor_of_ne_zero k K hx

omit [Algebra k K] [IsScalarTower k k[X] K] in
/-- A pole of y is multiplied by p in y^p−y; an effective bound on the latter
therefore bounds p copies of the actual pole divisor of y. -/
theorem nsmul_polarDivisor_le_of_pow_sub_memRRspace
    (p : ℕ) (hp : 1< p) {y : K} {D : DivisorA k K} (hD : 0≤ D)
    (hmem : memRRspace k K D (y^p-y)) : p • polarDivisor k K y≤ D := by
  by_cases hy : y=0
  · subst y
    simpa only [polarDivisor_zero,nsmul_zero] using hD
  intro P
  let d : ℤ := -(principalDivisorA k K (Additive.ofMul (Units.mk0 y hy)) P)
  have hval : placeValuation k K P y=exp d :=
    placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul (Units.mk0 y hy)) P
  have hpol : polarDivisor k K y P=max d 0 := by
    simp only [polarDivisor,dite_eq_right hy,Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply,d]
  change (p : ℤ)*(polarDivisor k K y P)≤ D P
  rw [hpol]
  by_cases hd : d≤0
  · simpa only [max_eq_right hd,mul_zero,Finsupp.zero_apply] using hD P
  have hdpos : 0< d := lt_of_not_ge hd
  have hpow : placeValuation k K P y< placeValuation k K P (y^p) := by
    rw [map_pow,hval,←exp_nsmul]
    apply exp_lt_exp.mpr
    simp only [nsmul_eq_mul]
    have hpZ : (1 : ℤ)< p := by exact_mod_cast hp
    nlinarith
  have hs := (placeValuation k K P).map_sub_eq_of_lt_left hpow
  have hm := hmem P
  rw [hs,map_pow,hval,←exp_nsmul] at hm
  rw [max_eq_left (le_of_lt hdpos)]
  exact exp_le_exp.mp hm

/-- The actual pole divisor of an Artin–Schreier difference is exactly p times
the pole divisor of its argument; this valuation identity needs no characteristic assumption. -/
theorem polarDivisor_pow_sub (p : ℕ) (hp : 1< p) (y : K) :
    polarDivisor k K (y^p-y)=p • polarDivisor k K y := by
  have hD : 0≤ p • polarDivisor k K y := nsmul_nonneg (polarDivisor_nonneg k K y) p
  apply le_antisymm
  · apply polarDivisor_le_of_memRRspace k K hD
    have hy := memRRspace_polarDivisor_all k K y
    have hpw := memRRspace.pow_mem (k := k) (K := K) hy p
    have hle := nsmul_le_nsmul_polar (k := k) (K := K) (j := 1) (r := p)
      (polarDivisor_nonneg k K y) (Nat.le_of_lt hp)
    rw [one_nsmul] at hle
    have hy' := memRRspace.memRRspace_mono (k := k) (K := K) hle hy
    exact (RRspace k K (p • polarDivisor k K y)).sub_mem hpw hy'
  · exact nsmul_polarDivisor_le_of_pow_sub_memRRspace k K p hp
      (polarDivisor_nonneg k K _) (memRRspace_polarDivisor_all k K _)

omit [Algebra k K] [IsScalarTower k k[X] K] in
/-- Inversion exchanges the positive and negative parts of the principal divisor. -/
theorem polarDivisor_inv_eq (x : K) (hx : x≠0) :
    polarDivisor k K x⁻¹=polarDivisor k K x+
      principalDivisorA k K (Additive.ofMul (Units.mk0 x hx)) := by
  have hu : Units.mk0 x⁻¹ (inv_ne_zero hx)=(Units.mk0 x hx)⁻¹ := by ext; rfl
  have hpr : principalDivisorA k K (Additive.ofMul ((Units.mk0 x hx)⁻¹))=
      -principalDivisorA k K (Additive.ofMul (Units.mk0 x hx)) := by
    exact map_neg (principalDivisorA k K) (Additive.ofMul (Units.mk0 x hx))
  ext P
  simp only [polarDivisor,dite_eq_right (inv_ne_zero hx),dite_eq_right hx,hu,hpr,
    Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply,Finsupp.add_apply]
  omega

omit [Algebra k K] [IsScalarTower k k[X] K] in
/-- A function and its inverse have pole divisors of the same degree. -/
theorem deg_polarDivisor_inv (x : K) :
    deg k K (polarDivisor k K x⁻¹)=deg k K (polarDivisor k K x) := by
  by_cases hx : x=0
  · simp [hx]
  rw [polarDivisor_inv_eq k K x hx,deg_add,deg_principalDivisorA_eq_zero,add_zero]

/-- Scalar linear combinations of x, its inverse, and one have poles bounded by
both actual coordinate pole divisors. -/
theorem memRRspace_scalar_coordinate_inverse (a b c : k) (x : K) :
    memRRspace k K (polarDivisor k K x+polarDivisor k K x⁻¹)
      (algebraMap k K a*x+algebraMap k K b*x⁻¹+algebraMap k K c) := by
  have ha := memRRspace.smul_mem (k := k) (K := K) a (memRRspace_polarDivisor_all k K x)
  have hb := memRRspace.smul_mem (k := k) (K := K) b (memRRspace_polarDivisor_all k K x⁻¹)
  have ha' := memRRspace.memRRspace_mono (k := k) (K := K)
    (le_add_of_nonneg_right (polarDivisor_nonneg k K x⁻¹)) ha
  have hb' := memRRspace.memRRspace_mono (k := k) (K := K)
    (le_add_of_nonneg_left (polarDivisor_nonneg k K x)) hb
  have hc : memRRspace k K 0 (algebraMap k K c) := by
    simpa only [Algebra.smul_def,mul_one] using
      memRRspace.smul_mem (k := k) (K := K) c (memRRspace.one_mem (k := k) (K := K))
  have hc' := memRRspace.memRRspace_mono (k := k) (K := K)
    (add_nonneg (polarDivisor_nonneg k K x) (polarDivisor_nonneg k K x⁻¹)) hc
  simpa only [Algebra.smul_def] using
    memRRspace.add_mem (k := k) (K := K) (memRRspace.add_mem (k := k) (K := K) ha' hb') hc'

end

noncomputable section
variable {k : Type*} [Field k]

/-- The actual defining right-hand side of every constant twist has only the
coordinate and inverse-coordinate pole allowance. -/
theorem kloostermanCoverRoot_pow_sub_mem (p : ℕ) [Fact p.Prime] [CharP k p]
    (a b c : k) [NeZero a] :
    memRRspace k (KloostermanCover p a b c)
      (polarDivisor k (KloostermanCover p a b c) (XK k (KloostermanCover p a b c))+
       polarDivisor k (KloostermanCover p a b c) (XK k (KloostermanCover p a b c))⁻¹)
      ((kloostermanCoverRoot p a b c)^p-kloostermanCoverRoot p a b c) := by
  let L := KloostermanCover p a b c
  have hC (t : k) : algebraMap k⟮X⟯ L (RatFunc.C t)=algebraMap k L t := by
    exact (IsScalarTower.algebraMap_apply k k⟮X⟯ L t).symm
  rw [kloostermanCoverRoot_equation]
  change memRRspace k L (polarDivisor k L (XK k L)+polarDivisor k L (XK k L)⁻¹)
    (algebraMap k⟮X⟯ L (kloostermanTwistRatFunc a b c))
  simpa only [kloostermanTwistRatFunc,kloostermanRatFunc,map_add,map_mul,map_div₀,
    map_inv₀,hC,div_eq_mul_inv,XK] using memRRspace_scalar_coordinate_inverse k L a b c (XK k L)

/-- The coordinate y of every actual constant-twisted Kloosterman cover has pole degree at most two. -/
theorem kloostermanCoverRoot_polar_degree_le_two (p : ℕ) [Fact p.Prime] [CharP k p]
    (a b c : k) [NeZero a] [IsFullConstantField k (KloostermanCover p a b c)] :
    deg k (KloostermanCover p a b c)
      (polarDivisor k (KloostermanCover p a b c) (kloostermanCoverRoot p a b c))≤2 := by
  let L := KloostermanCover p a b c
  have h := nsmul_polarDivisor_le_of_pow_sub_memRRspace k L p (Fact.out : p.Prime).one_lt
    (add_nonneg (polarDivisor_nonneg k L (XK k L)) (polarDivisor_nonneg k L (XK k L)⁻¹))
    (kloostermanCoverRoot_pow_sub_mem p a b c)
  have hd := deg_mono k L h
  rw [deg_nsmul,deg_add,deg_polarDivisor_inv,deg_polarX_eq_finrank,kloostermanCover_finrank] at hd
  have hpZ : (0 : ℤ)< p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith

/-- A uniform coarse genus estimate follows from the actual power basis and root pole bound. -/
theorem kloostermanCover_genus_le (p : ℕ) [Fact p.Prime] [CharP k p]
    (a b c : k) [NeZero a] [IsFullConstantField k (KloostermanCover p a b c)] :
    (genus k (KloostermanCover p a b c) : ℤ)≤2*(p : ℤ)^2+1-p := by
  let L := KloostermanCover p a b c
  let pb := AdjoinRoot.powerBasis
    (artinSchreierPolynomial_ne_zero (Fact.out : p.Prime).one_lt (kloostermanTwistRatFunc a b c))
  have hdim : pb.dim=p := by
    dsimp [pb]
    rw [AdjoinRoot.powerBasis_dim,artinSchreierPolynomial_natDegree (Fact.out : p.Prime).one_lt]
  have hg := genus_le_power_basis_pole_bound k L pb
    (polarDivisor k L (kloostermanCoverRoot p a b c))
    (polarDivisor_nonneg k L _) (memRRspace_polarDivisor_all k L _)
  rw [hdim] at hg
  have hd := kloostermanCoverRoot_polar_degree_le_two p a b c
  nlinarith [sq_nonneg (p : ℤ)]

end
end ChowlaAndTwinPrimeOverFqT
