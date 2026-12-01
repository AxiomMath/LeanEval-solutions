module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TraceZeroInvariantLines
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TraceZeroInvariantCount
open OnePoint TraceZeroInvariantLines
variable {K : Type*} [Field K]

/-- A count of actual invariant one-dimensional submodules, not a casewise definition. -/
def count (v : Fin 3→K) : ℕ := Nat.card {L : Line K // Invariant v L}

/-- Restrict the actual chart equivalence to the invariant subspaces. -/
def chartEquiv (v : Fin 3→K) :
    {i : OnePoint K // Invariant v (chart i)} ≃ {L : Line K // Invariant v L} :=
  chart.subtypeEquivOfSubtype

lemma count_chart (v : Fin 3→K) : count v=Nat.card {i : OnePoint K // Invariant v (chart i)} :=
  (Nat.card_congr (chartEquiv v)).symm

/-- With c nonzero, infinity is excluded and all actual invariant lines are finite roots. -/
def finiteEquiv (v : Fin 3→K) (hc : v 2≠0) :
    {r : K // v 2*r^2-2*v 0*r-v 1=0} ≃ {i : OnePoint K // Invariant v (chart i)} := by
  classical
  apply Equiv.ofBijective (fun r=>⟨(r.val : OnePoint K),(invariant_coe v r.val).mpr r.property⟩)
  constructor
  · intro r s h
    apply Subtype.ext
    exact OnePoint.coe_injective (congrArg Subtype.val h)
  · rintro ⟨i,hi⟩
    induction i using OnePoint.rec with
    | infty => exact (hc ((invariant_infty v).mp hi)).elim
    | coe r => exact ⟨⟨r,(invariant_coe v r).mp hi⟩,rfl⟩

/-- Completing the square gives a genuine bijection to square roots of -det X. -/
def squareEquiv (v : Fin 3→K) (hc : v 2≠0) :
    {r : K // v 2*r^2-2*v 0*r-v 1=0} ≃ {s : K // s^2=TernaryTraceZero.quadratic v} where
  toFun r := ⟨v 2*r.val-v 0,by
    dsimp [TernaryTraceZero.quadratic]
    linear_combination v 2*r.property⟩
  invFun s := ⟨(s.val+v 0)/v 2,by
    dsimp [TernaryTraceZero.quadratic] at s
    field_simp
    linear_combination s.property⟩
  left_inv r := by
    apply Subtype.ext
    dsimp
    field_simp
    ring
  right_inv s := by
    apply Subtype.ext
    dsimp
    field_simp
    ring

variable [Fintype K]

lemma count_zero : count (0 : Fin 3→K)=Fintype.card K+1 := by
  classical
  rw [count_chart]
  have he (i : OnePoint K) : Invariant (0 : Fin 3→K) (chart i) ↔ True :=
    ⟨fun _=>trivial,fun _=>invariant_zero _⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight he),Nat.card_subtype_true,Nat.card_eq_fintype_card]
  change Fintype.card (Option K)=_
  simp

lemma count_of_c_ne_zero [DecidableEq K] (hK : ringChar K≠2) (v : Fin 3→K) (hc : v 2≠0) :
    (count v : ℤ)=1+quadraticChar K (TernaryTraceZero.quadratic v) := by
  classical
  rw [count_chart,←Nat.card_congr (finiteEquiv v hc),Nat.card_congr (squareEquiv v hc),
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  simpa [add_comm] using quadraticChar_card_sqrts hK (TernaryTraceZero.quadratic v)

omit [Fintype K] in
lemma count_of_c_zero_a_ne_zero (h2 : (2 : K)≠0) (v : Fin 3→K) (hc : v 2=0) (ha : v 0≠0) :
    count v=2 := by
  classical
  have he (i : OnePoint K) : Invariant v (chart i) ↔ i=∞ ∨ i=((-(v 1)/(2*v 0) : K) : OnePoint K) := by
    induction i using OnePoint.rec with
    | infty => simp [invariant_infty,hc]
    | coe r =>
      rw [invariant_coe]
      simp only [hc,zero_mul,zero_sub,OnePoint.coe_ne_infty,OnePoint.coe_eq_coe,false_or]
      constructor
      · intro h
        apply (eq_div_iff (mul_ne_zero h2 ha)).mpr
        linear_combination -h
      · intro h
        have ht:=(eq_div_iff (mul_ne_zero h2 ha)).mp h
        linear_combination -ht
  rw [count_chart,Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact Set.ncard_pair (by simp)

omit [Fintype K] in
lemma count_of_c_a_zero_b_ne_zero (v : Fin 3→K) (hc : v 2=0) (ha : v 0=0) (hb : v 1≠0) :
    count v=1 := by
  classical
  have he (i : OnePoint K) : Invariant v (chart i) ↔ i=∞ := by
    induction i using OnePoint.rec with
    | infty => simp [invariant_infty,hc]
    | coe r => simp [invariant_coe,hc,ha,hb]
  rw [count_chart,Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact Nat.card_unique

lemma count_nonzero [DecidableEq K] (hK : ringChar K≠2) (v : Fin 3→K) (hv : v≠0) :
    (count v : ℤ)=1+quadraticChar K (TernaryTraceZero.quadratic v) := by
  have h2 : (2 : K)≠0 := Ring.two_ne_zero hK
  by_cases hc : v 2=0
  · by_cases ha : v 0=0
    · have hb : v 1≠0 := by
        intro hb
        apply hv
        ext i
        fin_cases i <;> simp [ha,hb,hc]
      rw [count_of_c_a_zero_b_ne_zero v hc ha hb]
      simp [TernaryTraceZero.quadratic,ha,hc]
    · rw [count_of_c_zero_a_ne_zero h2 v hc ha]
      simp [TernaryTraceZero.quadratic,hc,quadraticChar_sq_one' ha]
  · exact count_of_c_ne_zero hK v hc

lemma count_nilpotent [DecidableEq K] (hK : ringChar K≠2) (v : Fin 3→K) (hv : v≠0)
    (hD : TernaryTraceZero.quadratic v=0) : count v=1 := by
  have h:=count_nonzero hK v hv
  simpa [hD] using h

lemma count_split [DecidableEq K] (hK : ringChar K≠2) (v : Fin 3→K) (hv : v≠0)
    (hD : TernaryTraceZero.quadratic v≠0) (hs : IsSquare (TernaryTraceZero.quadratic v)) : count v=2 := by
  have h:=count_nonzero hK v hv
  rw [(quadraticChar_one_iff_isSquare hD).mpr hs] at h
  exact_mod_cast h

lemma count_nonsplit [DecidableEq K] (hK : ringChar K≠2) (v : Fin 3→K) (hv : v≠0)
    (hs : ¬IsSquare (TernaryTraceZero.quadratic v)) : count v=0 := by
  have h:=count_nonzero hK v hv
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs] at h
  simpa using h

end DirichletWeylBound.TraceZeroInvariantCount
