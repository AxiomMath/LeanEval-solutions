module
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPrimeNeighborCount
public import Mathlib.RingTheory.Int.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrimeSquareNeighborCount
open PrimeHeckeRepresentatives PrimeNeighborReduction TernaryTraceZero OnePoint
variable (p : ℕ) [Fact p.Prime]

/-- The literal enlarged-lattice integrality condition, with denominator p². -/
def Divisible (v : Fin 3→ℤ) (i : Index p) : Prop :=
  ∀ j k,(p:ℤ)^2∣numerator p v i j k

instance decidableDivisible (v : Fin 3→ℤ) (i : Index p) : Decidable (Divisible p v i) :=
  Classical.propDecidable _

lemma cancel_prime (a : ℤ) : (p:ℤ)^2∣(p:ℤ)*a ↔ (p:ℤ)∣a := by
  have hp : (p:ℤ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    apply mul_left_cancel₀ hp
    simpa only [pow_two,mul_assoc] using hz
  · rintro ⟨z,rfl⟩
    exact ⟨z,by ring⟩

lemma divisible_infty (v : Fin 3→ℤ) : Divisible p v ∞ ↔
    (p:ℤ)∣v 0 ∧ (p:ℤ)^2∣v 2 := by
  simp [Divisible,numerator_infty,Fin.forall_fin_two,neg_mul,cancel_prime]
  intro h _
  exact h

lemma divisible_coe (v : Fin 3→ℤ) (b : ZMod p) : Divisible p v (b : Index p) ↔
    (p:ℤ)∣v 0+(b.val:ℤ)*v 2 ∧ (p:ℤ)^2∣v 1-2*v 0*(b.val:ℤ)-v 2*(b.val:ℤ)^2 := by
  simp [Divisible,numerator_coe,Fin.forall_fin_two,neg_mul,cancel_prime]
  intro h _
  exact h

omit [Fact p.Prime] in
lemma square_to_prime {a : ℤ} (h : (p:ℤ)^2∣a) : (p:ℤ)∣a :=
  (dvd_pow_self (p:ℤ) (by decide : 2≠0)).trans h

lemma prime_of_square {a : ℤ} (h : (p:ℤ)∣a^2) : (p:ℤ)∣a := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  simpa only [Int.cast_pow,sq_eq_zero_iff] using h

lemma coprime_of_not_dvd {a : ℤ} (h : ¬(p:ℤ)∣a) : IsCoprime (p:ℤ) a := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr (fun h'=>h (Int.natCast_dvd.mpr h'))

lemma primitive_not_all (v : Fin 3→ℤ) (hv : reduce p v≠0)
    (ha : (p:ℤ)∣v 0) (hb : (p:ℤ)∣v 1) (hc : (p:ℤ)∣v 2) : False := by
  apply hv
  rw [ActualPrimeNeighborCount.reduce_zero_iff]
  intro j
  fin_cases j <;> assumption

lemma quadratic_identity (v : Fin 3→ℤ) (r : ℤ) :
    quadratic v=(v 0+r*v 2)^2+v 2*(v 1-2*v 0*r-v 2*r^2) := by
  dsimp [quadratic]
  ring

lemma quadratic_dvd (v : Fin 3→ℤ) (i : Index p) (h : Divisible p v i) : (p:ℤ)^2∣quadratic v := by
  induction i using OnePoint.rec with
  | infty =>
    obtain ⟨ha,hc⟩:=(divisible_infty p v).mp h
    exact dvd_add (pow_dvd_pow_of_dvd ha 2) (dvd_mul_of_dvd_right hc _)
  | coe b =>
    obtain ⟨ha,hb⟩:=(divisible_coe p v b).mp h
    rw [quadratic_identity v (b.val:ℤ)]
    exact dvd_add (pow_dvd_pow_of_dvd ha 2) (dvd_mul_of_dvd_right hb _)

omit [Fact p.Prime] in
lemma prime_divisible (v : Fin 3→ℤ) (i : Index p) (h : Divisible p v i) :
    PrimeNeighborReduction.Divisible p v i := fun j k=>square_to_prime p (h j k)

lemma primitive_iff (v : Fin 3→ℤ) (hv : reduce p v≠0) (i : Index p) :
    Divisible p v i ↔ PrimeNeighborReduction.Divisible p v i ∧ (p:ℤ)^2∣quadratic v := by
  refine ⟨fun h=>⟨prime_divisible p v i h,quadratic_dvd p v i h⟩,?_⟩
  rintro ⟨hi,hQ⟩
  induction i using OnePoint.rec with
  | infty =>
    rw [PrimeNeighborReduction.divisible_infty] at hi
    have ha : (p:ℤ)∣v 0 := prime_of_square p (by
      convert dvd_sub (square_to_prime p hQ) (dvd_mul_of_dvd_right hi (v 1)) using 1 <;> try rfl
      dsimp [quadratic]
      ring)
    have hb : ¬(p:ℤ)∣v 1 := fun hb=>primitive_not_all p v hv ha hb hi
    apply (divisible_infty p v).mpr
    refine ⟨ha,(coprime_of_not_dvd p hb).pow_left.dvd_of_dvd_mul_left ?_⟩
    convert dvd_sub hQ (pow_dvd_pow_of_dvd ha 2) using 1
    dsimp [quadratic]
    ring
  | coe b =>
    rw [PrimeNeighborReduction.divisible_coe] at hi
    let r : ℤ:=b.val
    have ha : (p:ℤ)∣v 0+r*v 2 := prime_of_square p (by
      convert dvd_sub (square_to_prime p hQ) (dvd_mul_of_dvd_right hi (v 2)) using 1 <;> try rfl
      dsimp [r,quadratic]
      ring)
    have hc : ¬(p:ℤ)∣v 2 := by
      intro hc
      have ha' : (p:ℤ)∣v 0 := by
        convert dvd_sub ha (dvd_mul_of_dvd_right hc r) using 1 <;> try rfl
        ring
      have hb' : (p:ℤ)∣v 1 := by
        convert dvd_add (dvd_add hi (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha' 2) r))
          (dvd_mul_of_dvd_left hc (r^2)) using 1 <;> try rfl
        dsimp [r]
        ring
      exact primitive_not_all p v hv ha' hb' hc
    apply (divisible_coe p v b).mpr
    refine ⟨ha,(coprime_of_not_dvd p hc).pow_left.dvd_of_dvd_mul_left ?_⟩
    convert dvd_sub hQ (pow_dvd_pow_of_dvd ha 2) using 1
    dsimp [r,quadratic]
    ring

/-- Count actual source indices satisfying the p² denominator condition. -/
def count (v : Fin 3→ℤ) : ℕ := Nat.card {i : Index p // Divisible p v i}

lemma primitive_count (hp2 : p≠2) (v : Fin 3→ℤ) (hv : reduce p v≠0) :
    count p v=if (p:ℤ)^2∣quadratic v then 1 else 0 := by
  classical
  by_cases hQ : (p:ℤ)^2∣quadratic v
  · rw [ite_eq_left hQ]
    have he (i : Index p) : Divisible p v i ↔ PrimeNeighborReduction.Divisible p v i := by
      rw [primitive_iff p v hv i,and_iff_left hQ]
    change Nat.card {i : Index p // Divisible p v i}=1
    rw [Nat.card_congr (Equiv.subtypeEquivRight he),Nat.card_congr (neighborEquiv p v)]
    apply TraceZeroInvariantCount.count_nilpotent (by simpa only [ZMod.ringChar_zmod_n] using hp2) _ hv
    rw [ActualPrimeNeighborCount.reduce_quadratic,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact square_to_prime p hQ
  · rw [ite_eq_right hQ]
    have he (i : Index p) : Divisible p v i ↔ False :=
      ⟨fun h=>hQ (quadratic_dvd p v i h),False.elim⟩
    change Nat.card {i : Index p // Divisible p v i}=0
    rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
    simp

omit [Fact p.Prime] in
lemma numerator_scale (v : Fin 3→ℤ) (i : Index p) :
    numerator p ((p:ℤ) • v) i=(p:ℤ) • numerator p v i := by
  simp only [numerator,TernaryGeneralLinearAction.matrix_smul,Matrix.mul_smul,Matrix.smul_mul]

lemma divisible_scale (v : Fin 3→ℤ) (i : Index p) :
    Divisible p ((p:ℤ) • v) i ↔ PrimeNeighborReduction.Divisible p v i := by
  simp only [Divisible,PrimeNeighborReduction.Divisible,numerator_scale,Matrix.smul_apply,smul_eq_mul,cancel_prime]

lemma count_scale (v : Fin 3→ℤ) : count p ((p:ℤ) • v)=TraceZeroInvariantCount.count (reduce p v) := by
  exact (Nat.card_congr (Equiv.subtypeEquivRight (divisible_scale p v))).trans
    (Nat.card_congr (neighborEquiv p v))

end DirichletWeylBound.PrimeSquareNeighborCount
