module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Subtype
public import Mathlib.Algebra.BigOperators.Field

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.HeckeSquare

open Complex

/-- The permitted common divisors in the twisted Hecke relation. -/
def commonDivisors (q a b : ℕ) : Finset ℕ := (Nat.gcd a b).divisors.filter (fun d => d.Coprime q)

/-- This is a conditional algebraic input, not an assertion about any spectral objects. -/
def HeckeRelation (q : ℕ) (A : ℕ → ℂ) : Prop :=
  A 0 = 0 ∧ ∀ a b : ℕ, 0 < a → 0 < b →
    A a * A b = ∑ d ∈ commonDivisors q a b, A (a*b/d^2)

theorem mem_commonDivisors {q a b d : ℕ} (ha : 0 < a) :
    d ∈ commonDivisors q a b ↔ d ∣ a ∧ d ∣ b ∧ d.Coprime q := by
  simp only [commonDivisors, Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  have hg : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b ha).ne'
  tauto

theorem commonDivisors_pos {q a b d : ℕ} (hd : d ∈ commonDivisors q a b) : 0 < d :=
  Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1

theorem reduced_product {a b d : ℕ} (hd : 0 < d) (ha : d ∣ a) (hb : d ∣ b) :
    (a/d)*(b/d) = a*b/d^2 := by
  rcases ha with ⟨u,rfl⟩
  rcases hb with ⟨v,rfl⟩
  rw [Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd,
    show d*u*(d*v) = d^2*(u*v) by ring, Nat.mul_div_cancel_left _ (pow_pos hd _)]

theorem square_dvd_product {a b d : ℕ} (ha : d ∣ a) (hb : d ∣ b) : d^2 ∣ a*b := by
  simpa only [pow_two] using Nat.mul_dvd_mul ha hb

/-- Positive square divisors compatible with the conductor. -/
def squareDivisors (q N : ℕ) : Finset ℕ := N.divisors.filter (fun d => d^2 ∣ N ∧ d.Coprime q)

theorem mem_squareDivisors {q N d : ℕ} (hN : N ≠ 0) :
    d ∈ squareDivisors q N ↔ d^2 ∣ N ∧ d.Coprime q := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(dvd_pow_self d (by norm_num : 2 ≠ 0)).trans h.1,hN⟩,h⟩

/-- The complete finite Hecke expansion over ordered factorizations of N. -/
abbrev HeckeFiber (q N : ℕ) := Σ p : N.divisorsAntidiagonal, commonDivisors q p.val.1 p.val.2

/-- The square-divisor decomposition, with its ordered residual factor pairs. -/
abbrev SquareFiber (q N : ℕ) := Σ d : squareDivisors q N, (N/d.val^2).divisorsAntidiagonal

instance heckeFiber_fintype (q N : ℕ) : Fintype (HeckeFiber q N) := by unfold HeckeFiber; infer_instance
instance squareFiber_fintype (q N : ℕ) : Fintype (SquareFiber q N) := by unfold SquareFiber; infer_instance

def fiberForward {q N : ℕ} (x : HeckeFiber q N) : SquareFiber q N := by
  have hp := Nat.mem_divisorsAntidiagonal.mp x.1.property
  have ha : 0 < x.1.val.1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal x.1.property)
  have hd := (mem_commonDivisors ha).mp x.2.property
  have hd0 := commonDivisors_pos x.2.property
  have hdN : x.2.val^2 ∣ N := by
    simpa only [hp.1] using square_dvd_product hd.1 hd.2.1
  have hNdiv : N/x.2.val^2 ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hp.2.bot_lt hdN) (pow_pos hd0 _))
  refine ⟨⟨x.2.val,(mem_squareDivisors hp.2).mpr ⟨hdN,hd.2.2⟩⟩,
    ⟨(x.1.val.1/x.2.val,x.1.val.2/x.2.val),Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hNdiv⟩⟩⟩
  change (x.1.val.1/x.2.val)*(x.1.val.2/x.2.val) = N/x.2.val^2
  exact (reduced_product hd0 hd.1 hd.2.1).trans (congrArg (fun k => k/x.2.val^2) hp.1)

def fiberBackward {q N : ℕ} (x : SquareFiber q N) : HeckeFiber q N := by
  have hd := Finset.mem_filter.mp x.1.property
  have hd0 := Nat.pos_of_mem_divisors hd.1
  have hN := Nat.ne_zero_of_mem_divisors hd.1
  have hp := Nat.mem_divisorsAntidiagonal.mp x.2.property
  have hu := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal x.2.property)
  have hpN : (x.1.val*x.2.val.1)*(x.1.val*x.2.val.2) = N := by
    rw [show (x.1.val*x.2.val.1)*(x.1.val*x.2.val.2) = x.1.val^2*(x.2.val.1*x.2.val.2) by ring,
      hp.1,Nat.mul_div_cancel' hd.2.1]
  refine ⟨⟨(x.1.val*x.2.val.1,x.1.val*x.2.val.2),Nat.mem_divisorsAntidiagonal.mpr ⟨hpN,hN⟩⟩,
    ⟨x.1.val,(mem_commonDivisors (mul_pos hd0 hu)).mpr ?_⟩⟩
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,hd.2.2⟩

/-- Exact finite change of indices d|gcd(a,b) ↔ a=du,b=dv. -/
def fiberEquiv (q N : ℕ) : HeckeFiber q N ≃ SquareFiber q N where
  toFun := fiberForward
  invFun := fiberBackward
  left_inv x := by
    have ha : 0 < x.1.val.1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal x.1.property)
    have hd := (mem_commonDivisors ha).mp x.2.property
    have hp : (fiberBackward (fiberForward x)).1 = x.1 := by
      apply Subtype.ext
      change (x.2.val*(x.1.val.1/x.2.val),x.2.val*(x.1.val.2/x.2.val)) = x.1.val
      exact Prod.ext (Nat.mul_div_cancel' hd.1) (Nat.mul_div_cancel' hd.2.1)
    apply Sigma.ext hp
    apply (Subtype.heq_iff_coe_eq (by intro d; rw [hp])).mpr
    rfl
  right_inv x := by
    have hd0 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp x.1.property).1
    have hp : (fiberForward (fiberBackward x)).1 = x.1 := by
      apply Subtype.ext
      rfl
    apply Sigma.ext hp
    apply (Subtype.heq_iff_coe_eq (by intro p; rw [hp])).mpr
    change ((x.1.val*x.2.val.1)/x.1.val,(x.1.val*x.2.val.2)/x.1.val) = x.2.val
    exact Prod.ext (Nat.mul_div_cancel_left _ hd0) (Nat.mul_div_cancel_left _ hd0)

/-- The cardinality of ordered factor pairs is the divisor count. -/
theorem card_factorPairs (N : ℕ) : N.divisorsAntidiagonal.card = N.divisors.card := by
  have h := Nat.sum_divisorsAntidiagonal (n := N) (fun _ _ => (1 : ℕ))
  simpa using h

/-- The finite Hecke expansion is the sum on its exact sigma index. -/
theorem coefficient_eq_fiber {q : ℕ} {A : ℕ → ℂ} (hA : HeckeRelation q A) (N : ℕ) :
    (∑ p ∈ N.divisorsAntidiagonal, A p.1 * A p.2) =
      ∑ x : HeckeFiber q N, A (x.1.val.1*x.1.val.2/x.2.val^2) := by
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort N.divisorsAntidiagonal (fun p => A p.1*A p.2)]
  apply Finset.sum_congr rfl
  intro p _
  have h := hA.2 p.val.1 p.val.2
    (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal p.property))
    (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal p.property))
  exact h.trans (Finset.sum_coe_sort (commonDivisors q p.val.1 p.val.2)
    (fun d => A (p.val.1*p.val.2/d^2))).symm

/-- The normalized residual product is exactly uv under the finite index equivalence. -/
theorem fiber_sum_eq (q N : ℕ) (A : ℕ → ℂ) :
    (∑ x : HeckeFiber q N, A (x.1.val.1*x.1.val.2/x.2.val^2)) =
      ∑ x : SquareFiber q N, A (x.2.val.1*x.2.val.2) := by
  apply Fintype.sum_equiv (fiberEquiv q N)
  intro x
  have ha : 0 < x.1.val.1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal x.1.property)
  have hd := (mem_commonDivisors ha).mp x.2.property
  change A (x.1.val.1*x.1.val.2/x.2.val^2) = A ((x.1.val.1/x.2.val)*(x.1.val.2/x.2.val))
  rw [reduced_product (commonDivisors_pos x.2.property) hd.1 hd.2.1]

/-- Exact Dirichlet-square coefficients: sum_ab=N A(a)A(b)=sum_d²k=N,coprime(d,q) τ(k)A(k). -/
theorem coefficient_identity {q : ℕ} {A : ℕ → ℂ} (hA : HeckeRelation q A) (N : ℕ) :
    (∑ p ∈ N.divisorsAntidiagonal, A p.1 * A p.2) =
      ∑ d ∈ squareDivisors q N, ((N/d^2).divisors.card : ℂ) * A (N/d^2) := by
  rw [coefficient_eq_fiber hA, fiber_sum_eq, Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort (squareDivisors q N) (fun d => ((N/d^2).divisors.card : ℂ)*A (N/d^2))]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_coe_sort (N/d.val^2).divisorsAntidiagonal (fun p => A (p.1*p.2))]
  calc
    _ = ∑ _p ∈ (N/d.val^2).divisorsAntidiagonal, A (N/d.val^2) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, card_factorPairs]

/-- Every square-divisor term really has d²k=N, with positive residual k. -/
theorem squareDivisors_decomposition {q N d : ℕ} (hd : d ∈ squareDivisors q N) :
    0 < d ∧ 0 < N/d^2 ∧ d^2*(N/d^2) = N := by
  have h := Finset.mem_filter.mp hd
  have hN := Nat.ne_zero_of_mem_divisors h.1
  have hd0 := Nat.pos_of_mem_divisors h.1
  exact ⟨hd0, Nat.div_pos (Nat.le_of_dvd hN.bot_lt h.2.1) (pow_pos hd0 _),
    Nat.mul_div_cancel' h.2.1⟩

/-- The infinite common-divisor index uses strictly positive a,b. -/
abbrev CommonIndex (q : ℕ) := Σ p : ℕ+ × ℕ+, commonDivisors q p.1.val p.2.val

/-- The corresponding strictly positive d,u,v index, with d coprime to q. -/
abbrev TripleIndex (q : ℕ) := {d : ℕ+ // d.val.Coprime q} × ℕ+ × ℕ+

def commonForward {q : ℕ} (x : CommonIndex q) : TripleIndex q := by
  have hd := (mem_commonDivisors x.1.1.property).mp x.2.property
  have hd0 := commonDivisors_pos x.2.property
  exact (⟨⟨x.2.val,hd0⟩,hd.2.2⟩,
    ⟨x.1.1.val/x.2.val,Nat.div_pos (Nat.le_of_dvd x.1.1.property hd.1) hd0⟩,
    ⟨x.1.2.val/x.2.val,Nat.div_pos (Nat.le_of_dvd x.1.2.property hd.2.1) hd0⟩)

def commonBackward {q : ℕ} (x : TripleIndex q) : CommonIndex q :=
  ⟨(x.1.val*x.2.1,x.1.val*x.2.2),⟨x.1.val.val,
    (mem_commonDivisors (x.1.val*x.2.1).property).mpr
      ⟨dvd_mul_right _ _,dvd_mul_right _ _,x.1.property⟩⟩⟩

/-- The exact global index bijection used for absolutely convergent series. -/
def commonEquiv (q : ℕ) : CommonIndex q ≃ TripleIndex q where
  toFun := commonForward
  invFun := commonBackward
  left_inv x := by
    have hd := (mem_commonDivisors x.1.1.property).mp x.2.property
    have hp : (commonBackward (commonForward x)).1 = x.1 := by
      apply Prod.ext <;> apply Subtype.ext
      · exact Nat.mul_div_cancel' hd.1
      · exact Nat.mul_div_cancel' hd.2.1
    apply Sigma.ext hp
    apply (Subtype.heq_iff_coe_eq (by intro d; rw [hp])).mpr
    rfl
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      rfl
    · apply Prod.ext <;> apply Subtype.ext <;>
        exact Nat.mul_div_cancel_left _ x.1.val.property

/-- Genuine Dirichlet triple summand, with the square on d in the denominator. -/
def tripleTerm (q : ℕ) (A : ℕ → ℂ) (s : ℂ) (p : TripleIndex q) : ℂ :=
  A (p.2.1.val*p.2.2.val) / (((p.1.val.val^2*p.2.1.val*p.2.2.val : ℕ) : ℂ)^s)

/-- The Hecke-expanded pair term, still on its actual finite common divisors. -/
def commonTerm (q : ℕ) (A : ℕ → ℂ) (s : ℂ) (x : CommonIndex q) : ℂ :=
  A (x.1.1.val*x.1.2.val/x.2.val^2) / (((x.1.1.val*x.1.2.val : ℕ) : ℂ)^s)

theorem commonTerm_equiv (q : ℕ) (A : ℕ → ℂ) (s : ℂ) (x : CommonIndex q) :
    commonTerm q A s x = tripleTerm q A s (commonEquiv q x) := by
  have hd := (mem_commonDivisors x.1.1.property).mp x.2.property
  have hred := reduced_product (commonDivisors_pos x.2.property) hd.1 hd.2.1
  have hprod : x.2.val^2*(x.1.1.val/x.2.val)*(x.1.2.val/x.2.val) =
      x.1.1.val*x.1.2.val := by
    calc
      _ = (x.2.val*(x.1.1.val/x.2.val))*(x.2.val*(x.1.2.val/x.2.val)) := by ring
      _ = _ := congrArg₂ (fun a b : ℕ => a*b) (Nat.mul_div_cancel' hd.1) (Nat.mul_div_cancel' hd.2.1)
  change A _ / _ = A ((x.1.1.val/x.2.val)*(x.1.2.val/x.2.val)) / ((↑(x.2.val^2*(x.1.1.val/x.2.val)*(x.1.2.val/x.2.val)) : ℂ)^s)
  exact congrArg₂ (fun a b : ℕ => A a / ((b : ℂ)^s)) hred.symm hprod.symm

/-- A positive-index p-series, obtained from the genuine natural-index summable series. -/
theorem summable_positive_rpow {t : ℝ} (ht : t < -1) :
    Summable (fun n : ℕ+ => (n.val : ℝ)^t) :=
  (Real.summable_nat_rpow.mpr ht).subtype (fun n : ℕ => 0 < n)

/-- Exact real-power normalization of the polynomial-growth majorant. -/
theorem power_ratio (d u v k σ : ℝ) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    (u*v)^k / (d^2*u*v)^σ = d^(-(2*σ)) * (u^(k-σ)*v^(k-σ)) := by
  have hs : (d^2)^σ = d^(2*σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    norm_num
  rw [Real.mul_rpow hu.le hv.le,
    Real.mul_rpow (mul_nonneg (sq_nonneg d) hu.le) hv.le,
    Real.mul_rpow (sq_nonneg d) hu.le, hs]
  calc
    _ = (d^(2*σ))⁻¹ * ((u^k/u^σ)*(v^k/v^σ)) := by ring
    _ = _ := by rw [← Real.rpow_neg hd.le, ← Real.rpow_sub hu, ← Real.rpow_sub hv]

/-- Polynomial coefficient growth gives a product p-series bound on the actual triple term. -/
theorem norm_tripleTerm_le {q : ℕ} {A : ℕ → ℂ} {C k : ℝ}
    (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k) (s : ℂ) (p : TripleIndex q) :
    ‖tripleTerm q A s p‖ ≤ C * ((p.1.val.val : ℝ)^(-(2*s.re)) *
      ((p.2.1.val : ℝ)^(k-s.re)*(p.2.2.val : ℝ)^(k-s.re))) := by
  have hd : (0 : ℝ) < p.1.val.val := by exact_mod_cast p.1.val.property
  have hu : (0 : ℝ) < p.2.1.val := by exact_mod_cast p.2.1.property
  have hv : (0 : ℝ) < p.2.2.val := by exact_mod_cast p.2.2.property
  rw [tripleTerm, norm_div, Complex.norm_natCast_cpow_of_pos (by positivity)]
  calc
    _ ≤ (C*((p.2.1.val*p.2.2.val : ℕ) : ℝ)^k) /
        (((p.1.val.val^2*p.2.1.val*p.2.2.val : ℕ) : ℝ)^s.re) :=
      div_le_div_of_nonneg_right (hA _ (mul_pos p.2.1.property p.2.2.property)) (by positivity)
    _ = _ := by
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [mul_div_assoc, power_ratio _ _ _ _ _ hd hu hv]

/-- The whole d,u,v series converges absolutely, before any summation is interchanged. -/
theorem summable_tripleTerm {q : ℕ} {A : ℕ → ℂ} {C k : ℝ}
    (hk : 0 ≤ k) (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    {s : ℂ} (hs : k+1 < s.re) : Summable (tripleTerm q A s) := by
  have hd : Summable (fun d : {d : ℕ+ // d.val.Coprime q} => (d.val.val : ℝ)^(-(2*s.re))) :=
    (summable_positive_rpow (t := -(2*s.re)) (by linarith)).subtype _
  have hu := summable_positive_rpow (t := k-s.re) (by linarith)
  have huv := hu.mul_of_nonneg hu (fun n => Real.rpow_nonneg (Nat.cast_nonneg n.val) _)
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n.val) _)
  have hdUV := hd.mul_of_nonneg huv
    (fun d => Real.rpow_nonneg (Nat.cast_nonneg d.val.val) _)
    (fun p => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p.1.val) _)
      (Real.rpow_nonneg (Nat.cast_nonneg p.2.val) _))
  exact Summable.of_norm_bounded (hdUV.mul_left C) (norm_tripleTerm_le hA s)

/-- Absolute summability transported along the proved common-divisor bijection. -/
theorem summable_commonTerm {q : ℕ} {A : ℕ → ℂ} {C k : ℝ}
    (hk : 0 ≤ k) (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    {s : ℂ} (hs : k+1 < s.re) : Summable (commonTerm q A s) := by
  have h := (commonEquiv q).summable_iff.mpr (summable_tripleTerm hk hA hs)
  change Summable (fun x => tripleTerm q A s (commonEquiv q x)) at h
  simpa only [← commonTerm_equiv] using h

/-- The finite common-divisor sum at each positive pair is exactly its Hecke product. -/
theorem sum_commonTerm {q : ℕ} {A : ℕ → ℂ} (hA : HeckeRelation q A)
    (s : ℂ) (p : ℕ+ × ℕ+) :
    (∑' d : commonDivisors q p.1.val p.2.val, commonTerm q A s ⟨p,d⟩) =
      A p.1.val * A p.2.val / (((p.1.val*p.2.val : ℕ) : ℂ)^s) := by
  rw [tsum_fintype]
  change (∑ d : commonDivisors q p.1.val p.2.val,
    A (p.1.val*p.2.val/d.val^2) / (((p.1.val*p.2.val : ℕ) : ℂ)^s)) = _
  rw [Finset.sum_coe_sort (commonDivisors q p.1.val p.2.val)
    (fun d => A (p.1.val*p.2.val/d^2) / (((p.1.val*p.2.val : ℕ) : ℂ)^s)),
    ← Finset.sum_div, ← hA.2 p.1.val p.2.val p.1.property p.2.property]

/-- The Dirichlet-square pair series is jointly absolutely summable. -/
theorem summable_pairTerm {q : ℕ} {A : ℕ → ℂ} (hHecke : HeckeRelation q A)
    {C k : ℝ} (hk : 0 ≤ k) (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    {s : ℂ} (hs : k+1 < s.re) :
    Summable (fun p : ℕ+ × ℕ+ => A p.1.val * A p.2.val / (((p.1.val*p.2.val : ℕ) : ℂ)^s)) := by
  have h := (summable_commonTerm (q := q) hk hA hs).sigma
  simpa only [sum_commonTerm hHecke] using h

/-- The absolutely convergent Hecke-to-square series identity; the Hecke relation stays explicit. -/
theorem series_identity {q : ℕ} {A : ℕ → ℂ} (hHecke : HeckeRelation q A)
    {C k : ℝ} (hk : 0 ≤ k) (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    {s : ℂ} (hs : k+1 < s.re) :
    (∑' p : ℕ+ × ℕ+, A p.1.val * A p.2.val / (((p.1.val*p.2.val : ℕ) : ℂ)^s)) =
      ∑' p : TripleIndex q, tripleTerm q A s p := by
  have hc := summable_commonTerm (q := q) hk hA hs
  calc
    _ = ∑' x : CommonIndex q, commonTerm q A s x := by
      rw [hc.tsum_sigma]
      apply tsum_congr
      intro p
      exact (sum_commonTerm hHecke s p).symm
    _ = _ := by
      simpa only [← commonTerm_equiv] using (commonEquiv q).tsum_eq (tripleTerm q A s)

/-- The same genuine identity as an iterated double and triple series over positive integers. -/
theorem series_identity_iterated {q : ℕ} {A : ℕ → ℂ} (hHecke : HeckeRelation q A)
    {C k : ℝ} (hk : 0 ≤ k) (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    {s : ℂ} (hs : k+1 < s.re) :
    (∑' a : ℕ+, ∑' b : ℕ+, A a.val * A b.val / (((a.val*b.val : ℕ) : ℂ)^s)) =
      ∑' d : {d : ℕ+ // d.val.Coprime q}, ∑' m : ℕ+, ∑' n : ℕ+,
        A (m.val*n.val) / (((d.val.val^2*m.val*n.val : ℕ) : ℂ)^s) := by
  rw [← (summable_pairTerm hHecke hk hA hs).tsum_prod, series_identity hHecke hk hA hs,
    (summable_tripleTerm (q := q) hk hA hs).tsum_prod]
  apply tsum_congr
  intro d
  exact ((summable_tripleTerm (q := q) hk hA hs).prod_factor d).tsum_prod

end DirichletWeylBound.HeckeSquare
