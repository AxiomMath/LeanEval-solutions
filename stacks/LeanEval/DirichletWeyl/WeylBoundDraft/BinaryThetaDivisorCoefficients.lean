module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaFourierCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaDivisorCoefficients
open Classical Complex BinaryPartialGaussianSeries

lemma finite_divisors {N : ℤ} (hN : N≠0) : Set.Finite {c : ℤ | c∣N} := by
  apply (Set.finite_Icc (-|N|) |N|).subset
  intro c hc
  apply abs_le.mp
  rw [←Int.natCast_natAbs c,←Int.natCast_natAbs N]
  exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hc hN

/-- Exact signed divisor reindexing of a genuine summable hyperbola coefficient. -/
lemma sum_hyperbola {F : ℤ × ℤ→ℂ} (hF : Summable F) {N : ℤ} (hN : N≠0) :
    (∑'p : ℤ × ℤ,if p.1*p.2=N then F p else 0)=
      ∑'c : ℤ,if c=0 then 0 else if c∣N then F (c,N/c) else 0 := by
  have hs : Summable (fun p : ℤ × ℤ=>if p.1*p.2=N then F p else 0) := by
    apply (hF.indicator {p : ℤ × ℤ | p.1*p.2=N}).congr
    intro p
    by_cases hp : p.1*p.2=N <;> simp [hp]
  rw [hs.tsum_prod]
  apply tsum_congr
  intro c
  by_cases hc : c=0
  · subst c
    simp [Ne.symm hN]
  · rw [ite_eq_right hc]
    by_cases hd : c∣N
    · rw [ite_eq_left hd]
      have he : c*(N/c)=N := Int.mul_ediv_cancel' hd
      calc
        _=(if c*(N/c)=N then F (c,N/c) else 0) := by
          apply tsum_eq_single (N/c)
          intro m hm
          apply ite_eq_right
          intro h
          exact hm (mul_left_cancel₀ hc (h.trans he.symm))
        _=_ := ite_eq_left he
    · rw [ite_eq_right hd]
      calc
        _=∑'m : ℤ,(0:ℂ) := by
          apply tsum_congr
          intro m
          apply ite_eq_right
          intro h
          exact hd (h ▸ dvd_mul_right c m)
        _=0 := tsum_zero

/-- The finite set of ALL signed integer divisors of a nonzero integer. -/
def divisors (N : ℤ) (hN : N≠0) : Finset ℤ := (finite_divisors hN).toFinset

lemma mem_divisors (N : ℤ) (hN : N≠0) (c : ℤ) : c∈divisors N hN ↔ c∣N := by
  simp only [divisors,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]

variable (q : ℕ) [NeZero q]

/-- The literal signed nonzero Fourier divisor sum; no sign is collapsed or discarded. -/
def value (K : ZMod q→ZMod q→ℂ) (y t : ℝ) (n : ℤ) : ℂ :=
  ∑'c : ℤ,if c=0 then 0 else if c∣n*(q:ℤ) then term q K y t 0 (c,n*(q:ℤ)/c) else 0

/-- The displayed signed divisor series is a genuine finite sum, including both signs. -/
lemma value_eq_sum (K : ZMod q→ZMod q→ℂ) (y t : ℝ) {n : ℤ} (hn : n≠0) :
    value q K y t n=∑c∈divisors (n*(q:ℤ)) (mul_ne_zero hn (by exact_mod_cast NeZero.ne q)),
      term q K y t 0 (c,n*(q:ℤ)/c) := by
  let hN : n*(q:ℤ)≠0 := mul_ne_zero hn (by exact_mod_cast NeZero.ne q)
  unfold value
  rw [tsum_eq_sum (s:=divisors (n*(q:ℤ)) hN) (by
    intro c hc
    have hd : ¬c∣n*(q:ℤ) := fun h=>hc ((mem_divisors _ hN c).mpr h)
    simp [hd])]
  apply Finset.sum_congr rfl
  intro c hc
  have hd := (mem_divisors _ hN c).mp hc
  have hc0 : c≠0 := by intro h;rw [h,zero_dvd_iff] at hd;exact hN hd
  simp [hc0,hd]

lemma coefficient_theta (A : (Fin 2→Fin q)→ℂ)
    (hU : ∀ c d b,BinaryThetaPartialPoisson.coefficient q A c (c*b+d)=
      BinaryThetaPartialPoisson.coefficient q A c d) {y t : ℝ} (hy : 0<y) (ht : 0<t)
    {n : ℤ} (hn : n≠0) :
    UnitIntervalFourier.coeff (fun x=>BinaryPeriodicTheta.theta q A
      (BinaryThetaFourierCoefficients.point y hy x) t) n=
      (t/y:ℂ)^(-(1/2:ℂ))*value q (BinaryThetaPartialPoisson.coefficient q A) y t n := by
  rw [BinaryThetaFourierCoefficients.coefficient_theta q A hU hy ht n]
  congr 1
  exact sum_hyperbola ((summable_norm q _ hy ht 0).of_norm)
    (mul_ne_zero hn (by exact_mod_cast NeZero.ne q))

end DirichletWeylBound.BinaryThetaDivisorCoefficients
