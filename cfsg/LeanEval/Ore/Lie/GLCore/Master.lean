module

public import LeanEval.Ore.Lie.GLCore.Peel
public import LeanEval.Ore.Lie.GLCore.Base
public import LeanEval.Ore.Lie.GLCore.SplitThree
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.ComputeDegree

/-!
# glcore master lemmas (small fields)

Induction on the number `a` of φ-blocks (`tower` in `Peel.lean`): `split_*` puts `A` in the peel form,
the Schur complement is handled by the induction hypothesis (with arbitrary side data),
`phiFact_step_dvd` / `_coprime` glue; `A = 1` by `phiFact_one`; bottoms by `Base.lean`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem exists_ne_zero_vec (m : ℕ) (hm : 0 < m) : ∃ c : Fin m → K, c ≠ 0 :=
  ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, hm⟩)⟩

theorem charP_of_card_prime [Finite K] (p : ℕ) [Fact p.Prime] (h : Nat.card K = p) : CharP K p := by
  haveI := Fintype.ofFinite K
  exact charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card]; exact h)

theorem pow_natCard [Finite K] (x : K) : x ^ Nat.card K = x := by
  haveI := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card x

theorem polyC_two_zero (h : (2 : K) = 0) : (2 : K[X]) = 0 := by
  rw [← map_ofNat (Polynomial.C : K →+* K[X]) 2, h, map_zero]

theorem polyC_three_zero (h : (3 : K) = 0) : (3 : K[X]) = 0 := by
  rw [← map_ofNat (Polynomial.C : K →+* K[X]) 3, h, map_zero]

/-! ### Polynomial facts -/

section PolyTwo
variable [Finite K] (hK : Nat.card K = 2)
include hK

theorem two_eq_zero_of_card_two : (2 : K) = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI := charP_of_card_prime (K := K) 2 hK
  exact CharP.cast_eq_zero K 2

theorem irred_two_three : Irreducible (X ^ 3 + X + 1 : K[X]) := by
  have h2 := two_eq_zero_of_card_two hK
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]; constructor <;> (have : (X ^ 3 + X + 1 : K[X]).natDegree = 3 := by compute_degree!) <;> omega
  · intro x hx
    have hp := pow_natCard (K := K) x
    rw [hK] at hp
    have e : x ^ 3 = x := by
      calc x ^ 3 = x * x ^ 2 := by ring
        _ = x * x := by rw [hp]
        _ = x ^ 2 := by ring
        _ = x := hp
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    exact one_ne_zero (show (1 : K) = 0 by linear_combination hx - e - x * h2)

end PolyTwo

section PolyThree
variable [Finite K] (hK : Nat.card K = 3)
include hK

theorem three_eq_zero_of_card_three : (3 : K) = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI := charP_of_card_prime (K := K) 3 hK
  exact CharP.cast_eq_zero K 3

theorem irred_three_two : Irreducible (X ^ 2 + X - 1 : K[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]; have : (X ^ 2 + X - 1 : K[X]).natDegree = 2 := by compute_degree!
    omega
  · intro x hx
    have e := pow_natCard (K := K) x
    rw [hK] at e
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_one] at hx
    have hA : x - 1 = 0 := by linear_combination (e - (x - 1) * hx)
    exact one_ne_zero (show (1 : K) = 0 by linear_combination hx - (x + 2) * hA)

end PolyThree


/-! ### Coprimality, monicity, degrees -/

theorem phi2_monic : (X ^ 3 + X + 1 : K[X]).Monic := by monicity!
theorem phi2_deg : (X ^ 3 + X + 1 : K[X]).natDegree = 3 := by compute_degree!
theorem phi2_c0 : (X ^ 3 + X + 1 : K[X]).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]; simp
theorem phi3_monic : (X ^ 2 + X - 1 : K[X]).Monic := by monicity!
theorem phi3_deg : (X ^ 2 + X - 1 : K[X]).natDegree = 2 := by compute_degree!
theorem phi3_c0 : (X ^ 2 + X - 1 : K[X]).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]; simp

theorem cop_two_four [Finite K] (hK : Nat.card K = 2) :
    IsCoprime (X ^ 3 + X + 1 : K[X]) (X ^ 4 + X + 1) := by
  have h2 : (2 : K[X]) = 0 := polyC_two_zero (two_eq_zero_of_card_two hK)
  exact ⟨1 + X ^ 2, X, by linear_combination (X + X ^ 2 + X ^ 3 + X ^ 5) * h2⟩

theorem cop_two_five [Finite K] (hK : Nat.card K = 2) :
    IsCoprime (X ^ 3 + X + 1 : K[X]) (X ^ 5 + X ^ 2 + 1) := by
  have h2 : (2 : K[X]) = 0 := polyC_two_zero (two_eq_zero_of_card_two hK)
  exact ⟨X ^ 4, 1 + X ^ 2, by linear_combination (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) * h2⟩

theorem cop_three_four [Finite K] (hK : Nat.card K = 3) :
    IsCoprime (X ^ 2 + X - 1 : K[X]) (X ^ 4 + X - 1) := by
  have h3 : (3 : K[X]) = 0 := polyC_three_zero (three_eq_zero_of_card_three hK)
  exact ⟨2 + X + X ^ 2 + 2 * X ^ 3, X,
    by linear_combination (-1 + X ^ 2 + X ^ 4 + X ^ 5) * h3⟩

theorem cop_three_three [Finite K] (hK : Nat.card K = 3) :
    IsCoprime (X ^ 2 + X - 1 : K[X]) (X ^ 3 - X - 1) := by
  have h3 : (3 : K[X]) = 0 := polyC_three_zero (three_eq_zero_of_card_three hK)
  exact ⟨2 + X + 2 * X ^ 2, X, by linear_combination (-1 + X ^ 3 + X ^ 4) * h3⟩

/-! ### Towers -/

theorem split2fn [Finite K] (hK : Nat.card K = 2) :
    ∀ n, 3 ≤ n → ∀ A : Matrix (Fin (3 + n)) (Fin (3 + n)) K, A.det = 1 →
      (fun n (A : Matrix (Fin n) (Fin n) K) => Good2 A) _ A → A ≠ 1 →
      ∀ c0 r0 : Fin (3 + n) → K, c0 ≠ 0 → r0 ≠ 0 →
        SplitData 3 A c0 r0 ((fun n (A : Matrix (Fin n) (Fin n) K) => Good2 A) n) :=
  fun n hn A hdet hG h1 c0 r0 hc hr =>
    split_two hK n hn A hdet (Or.resolve_left hG h1) c0 r0 hc hr

theorem split3fn [Finite K] (hK : Nat.card K = 3) :
    ∀ n, 3 ≤ n → ∀ A : Matrix (Fin (2 + n)) (Fin (2 + n)) K, A.det = 1 →
      (fun n (A : Matrix (Fin n) (Fin n) K) => Good3 A) _ A → A ≠ 1 →
      ∀ c0 r0 : Fin (2 + n) → K, c0 ≠ 0 → r0 ≠ 0 →
        SplitData 2 A c0 r0 ((fun n (A : Matrix (Fin n) (Fin n) K) => Good3 A) n) :=
  fun n hn A hdet hG h1 c0 r0 hc hr => split_three hK n hn A hdet hG h1 c0 r0 hc hr

/-- q = 2 tower over a bottom `r` coprime to `φ`. -/
theorem tower_two [Finite K] (hK : Nat.card K = 2) {r : K[X]} {e : ℕ} (hr : r.Monic)
    (hre : r.natDegree = e) (hr0 : r.coeff 0 ≠ 0) (hcop : IsCoprime (X ^ 3 + X + 1 : K[X]) r)
    (he : 3 ≤ e) (base : ∀ S : Matrix (Fin e) (Fin e) K, S.det = 1 → Good2 S → CycFact r S)
    (a : ℕ) : ∀ m, m = 3 * (a + 1) + e → ∀ A : Matrix (Fin m) (Fin m) K, A.det = 1 → Good2 A →
      ∀ c0 r0 : Fin m → K, c0 ≠ 0 → r0 ≠ 0 →
        PhiFact (X ^ 3 + X + 1 : K[X]) ((X ^ 3 + X + 1) ^ (a + 1) * r) A c0 r0 := by
  refine tower (fun n (A : Matrix (Fin n) (Fin n) K) => Good2 A) (irred_two_three hK)
    phi2_monic phi2_c0 phi2_deg (fun h => absurd h.2 (by norm_num)) hr hre hr0 (by omega)
    (split2fn hK) ?_ a
  intro m hm A hA hG c r' hc hr'
  subst hm
  exact level_coprime (fun n (A : Matrix (Fin n) (Fin n) K) => Good2 A) (irred_two_three hK)
    phi2_monic phi2_c0 phi2_deg hcop hr hre hr0 he (split2fn hK) base _ rfl A hA hG c r' hc hr'

/-- q = 2 pure tower `φ^(a+1)`. -/
theorem tower_two_one [Finite K] (hK : Nat.card K = 2) (a : ℕ) :
    ∀ m, m = 3 * (a + 1) + 0 → ∀ A : Matrix (Fin m) (Fin m) K, A.det = 1 → Good2 A →
      ∀ c0 r0 : Fin m → K, c0 ≠ 0 → r0 ≠ 0 →
        PhiFact (X ^ 3 + X + 1 : K[X]) ((X ^ 3 + X + 1) ^ (a + 1) * 1) A c0 r0 := by
  refine tower (fun n (A : Matrix (Fin n) (Fin n) K) => Good2 A) (irred_two_three hK)
    phi2_monic phi2_c0 phi2_deg (fun h => absurd h.2 (by norm_num)) monic_one natDegree_one
    (by simp) (by omega) (split2fn hK) ?_ a
  intro m hm A hA hG c r' hc hr'
  subst hm
  have := phiFact_of_cycFact_irr (gow_two_three hK A hA hG) c r' hc hr'
  simpa using this

/-- q = 3 tower over a bottom `r` coprime to `φ`. -/
theorem tower_three [Finite K] (hK : Nat.card K = 3) {r : K[X]} {e : ℕ} (hr : r.Monic)
    (hre : r.natDegree = e) (hr0 : r.coeff 0 ≠ 0) (hcop : IsCoprime (X ^ 2 + X - 1 : K[X]) r)
    (he : 3 ≤ e) (base : ∀ S : Matrix (Fin e) (Fin e) K, S.det = 1 → Good3 S → CycFact r S)
    (a : ℕ) : ∀ m, m = 2 * (a + 1) + e → ∀ A : Matrix (Fin m) (Fin m) K, A.det = 1 → Good3 A →
      ∀ c0 r0 : Fin m → K, c0 ≠ 0 → r0 ≠ 0 →
        PhiFact (X ^ 2 + X - 1 : K[X]) ((X ^ 2 + X - 1) ^ (a + 1) * r) A c0 r0 := by
  have hqd : ¬ (Nat.card K = 2 ∧ 2 = 2) := fun h => by omega
  refine tower (fun n (A : Matrix (Fin n) (Fin n) K) => Good3 A) (irred_three_two hK)
    phi3_monic phi3_c0 phi3_deg hqd hr hre hr0 (by omega) (split3fn hK) ?_ a
  intro m hm A hA hG c r' hc hr'
  subst hm
  exact level_coprime (fun n (A : Matrix (Fin n) (Fin n) K) => Good3 A) (irred_three_two hK)
    phi3_monic phi3_c0 phi3_deg hcop hr hre hr0 he (split3fn hK) base _ rfl A hA hG c r' hc hr'

/-- q = 3 odd tower `φ^(a+1) (X+1)`. -/
theorem tower_three_odd [Finite K] (hK : Nat.card K = 3) (a : ℕ) :
    ∀ m, m = 2 * (a + 1) + 1 → ∀ A : Matrix (Fin m) (Fin m) K, A.det = 1 → Good3 A →
      ∀ c0 r0 : Fin m → K, c0 ≠ 0 → r0 ≠ 0 →
        PhiFact (X ^ 2 + X - 1 : K[X]) ((X ^ 2 + X - 1) ^ (a + 1) * (X + 1)) A c0 r0 := by
  have hqd : ¬ (Nat.card K = 2 ∧ 2 = 2) := fun h => by omega
  refine tower (fun n (A : Matrix (Fin n) (Fin n) K) => Good3 A) (irred_three_two hK)
    phi3_monic phi3_c0 phi3_deg hqd (by monicity!) (by compute_degree!)
    (by rw [coeff_zero_eq_eval_zero]; simp) (by omega) (split3fn hK) ?_ a
  intro m hm A hA hG c r' hc hr'
  subst hm
  exact base_three_odd hK A hA (Or.imp_right And.left hG) c r' hc hr'

/-! ### Master theorems -/

theorem master_two [Finite K] (hK : Nat.card K = 2) (a e : ℕ) (r : K[X])
    (hr : (r = 1 ∧ e = 0 ∧ 1 ≤ a) ∨ (r = X ^ 4 + X + 1 ∧ e = 4) ∨ (r = X ^ 5 + X ^ 2 + 1 ∧ e = 5))
    (A : Matrix (Fin (3 * a + e)) (Fin (3 * a + e)) K) (hdet : A.det = 1) (hA : Good2 A) :
    CycFact ((X ^ 3 + X + 1) ^ a * r) A := by
  rcases hr with ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨c, hc⟩ := exists_ne_zero_vec (K := K) (3 * (a' + 1) + 0) (by omega)
    exact (tower_two_one hK a' _ rfl A hdet hA c c hc hc).cycFact
  · rcases a with _ | a'
    · simpa using gow_two_four hK A hdet hA
    · obtain ⟨c, hc⟩ := exists_ne_zero_vec (K := K) (3 * (a' + 1) + 4) (by omega)
      exact (tower_two hK (by monicity!) (by compute_degree!)
        (by rw [coeff_zero_eq_eval_zero]; simp) (cop_two_four hK) (by norm_num)
        (fun S h g => gow_two_four hK S h g) a' _ rfl A hdet hA c c hc hc).cycFact
  · rcases a with _ | a'
    · simpa using gow_two_five hK A hdet hA
    · obtain ⟨c, hc⟩ := exists_ne_zero_vec (K := K) (3 * (a' + 1) + 5) (by omega)
      exact (tower_two hK (by monicity!) (by compute_degree!)
        (by rw [coeff_zero_eq_eval_zero]; simp) (cop_two_five hK) (by norm_num)
        (fun S h g => gow_two_five hK S h g) a' _ rfl A hdet hA c c hc hc).cycFact

theorem good3_ne_neg [Finite K] (hK : Nat.card K = 3) {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) K} (hA : Good3 A) : A ≠ -1 := by
  rcases hA with rfl | ⟨-, hb⟩
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    simp only [Matrix.one_apply_eq, Matrix.neg_apply] at h1
    have h3 := three_eq_zero_of_card_three hK
    exact one_ne_zero (show (1 : K) = 0 by linear_combination h3 - h1)
  · intro h
    subst h
    simp at hb

theorem master_three_even [Finite K] (hK : Nat.card K = 3) (b : ℕ)
    (A : Matrix (Fin (2 * b + 4)) (Fin (2 * b + 4)) K) (hdet : A.det = 1) (hA : Good3 A) :
    CycFact ((X ^ 2 + X - 1 : K[X]) ^ b * (X ^ 4 + X - 1)) A := by
  rcases b with _ | b'
  · simpa using gow_three_four hK A hdet (good3_ne_neg hK hA) (Or.imp_right And.left hA)
  · obtain ⟨c, hc⟩ := exists_ne_zero_vec (K := K) (2 * (b' + 1) + 4) (by omega)
    exact (tower_three hK (by monicity!) (by compute_degree!)
      (by rw [coeff_zero_eq_eval_zero]; simp) (cop_three_four hK) (by norm_num)
      (fun S h g => gow_three_four hK S h (good3_ne_neg hK g) (Or.imp_right And.left g))
      b' _ rfl A hdet hA c c hc hc).cycFact

theorem master_three_odd [Finite K] (hK : Nat.card K = 3) (b : ℕ)
    (A : Matrix (Fin (2 * b + 3)) (Fin (2 * b + 3)) K) (hdet : A.det = 1) (hA : Good3 A) :
    CycFact ((X ^ 2 + X - 1 : K[X]) ^ (b + 1) * (X + 1)) A := by
  obtain ⟨c, hc⟩ := exists_ne_zero_vec (K := K) (2 * b + 3) (by omega)
  exact (tower_three_odd hK b _ (by ring) A hdet hA c c hc hc).cycFact

theorem master_three_odd_cubic [Finite K] (hK : Nat.card K = 3) (b : ℕ)
    (A : Matrix (Fin (2 * b + 3)) (Fin (2 * b + 3)) K) (hdet : A.det = 1) (hA : Good3 A) :
    CycFact ((X ^ 2 + X - 1 : K[X]) ^ b * (X ^ 3 - X - 1)) A := by
  rcases b with _ | b'
  · simpa using gow_three_three hK A hdet (Or.imp_right And.left hA)
  · obtain ⟨c, hc⟩ := exists_ne_zero_vec (K := K) (2 * (b' + 1) + 3) (by omega)
    exact (tower_three hK (by monicity!) (by compute_degree!)
      (by rw [coeff_zero_eq_eval_zero]; simp) (cop_three_three hK) (le_refl 3)
      (fun S h g => gow_three_three hK S h (Or.imp_right And.left g))
      b' _ rfl A hdet hA c c hc hc).cycFact


/-! ### Tail-parametric masters -/

theorem coeff_zero_ne_of_irred {r : K[X]} (hr : Irreducible r) {e : ℕ} (hre : r.natDegree = e)
    (he : 2 ≤ e) : r.coeff 0 ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := Polynomial.X_dvd_iff.mpr h
  rcases hr.isUnit_or_isUnit hc with hX | hu
  · exact Polynomial.not_isUnit_X hX
  · have : r.natDegree = 1 := by
      rw [hc, Polynomial.natDegree_X_mul (by rintro rfl; simp at hc; exact hr.ne_zero hc),
        Polynomial.natDegree_eq_zero_of_isUnit hu]
    omega

theorem master_two_gen [Finite K] (hK : Nat.card K = 2) {r : K[X]} {e : ℕ} (hirr : Irreducible r)
    (hr : r.Monic) (hcop : IsCoprime (X ^ 3 + X + 1 : K[X]) r) (hre : r.natDegree = e)
    (he : 3 ≤ e) (hbase : ∀ S : Matrix (Fin e) (Fin e) K, S.det = 1 → Good2 S → CycFact r S)
    (a : ℕ) (A : Matrix (Fin (3 * a + e)) (Fin (3 * a + e)) K) (hdet : A.det = 1)
    (hA : Good2 A) : CycFact ((X ^ 3 + X + 1 : K[X]) ^ a * r) A := by
  rcases a with _ | a'
  · have key : ∀ m, m = e → ∀ A : Matrix (Fin m) (Fin m) K, A.det = 1 → Good2 A →
        CycFact r A := by
      intro m hm; subst hm; exact hbase
    simpa using key _ (by simp) A hdet hA
  · obtain ⟨c, hc⟩ := exists_ne_zero_vec (K := K) (3 * (a' + 1) + e) (by omega)
    exact (tower_two hK hr hre (coeff_zero_ne_of_irred hirr hre (by omega)) hcop he hbase
      a' _ rfl A hdet hA c c hc hc).cycFact

theorem master_three_gen [Finite K] (hK : Nat.card K = 3) {r : K[X]} {e : ℕ}
    (hirr : Irreducible r) (hr : r.Monic) (hcop : IsCoprime (X ^ 2 + X - 1 : K[X]) r)
    (hre : r.natDegree = e) (he : 3 ≤ e)
    (hbase : ∀ S : Matrix (Fin e) (Fin e) K, S.det = 1 → Good3 S → CycFact r S)
    (b : ℕ) (A : Matrix (Fin (2 * b + e)) (Fin (2 * b + e)) K) (hdet : A.det = 1)
    (hA : Good3 A) : CycFact ((X ^ 2 + X - 1 : K[X]) ^ b * r) A := by
  rcases b with _ | b'
  · have key : ∀ m, m = e → ∀ A : Matrix (Fin m) (Fin m) K, A.det = 1 → Good3 A →
        CycFact r A := by
      intro m hm; subst hm; exact hbase
    simpa using key _ (by simp) A hdet hA
  · obtain ⟨c, hc⟩ := exists_ne_zero_vec (K := K) (2 * (b' + 1) + e) (by omega)
    exact (tower_three hK hr hre (coeff_zero_ne_of_irred hirr hre (by omega)) hcop he hbase
      b' _ rfl A hdet hA c c hc hc).cycFact

/-- Pure q = 2 tower `φ₂^a`, `a ≥ 1`. -/
theorem master_two_pure [Finite K] (hK : Nat.card K = 2) (a : ℕ) (ha : 1 ≤ a)
    (A : Matrix (Fin (3 * a)) (Fin (3 * a)) K) (hdet : A.det = 1) (hA : Good2 A) :
    CycFact ((X ^ 3 + X + 1 : K[X]) ^ a) A := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨c, hc⟩ := exists_ne_zero_vec (K := K) (3 * (a' + 1) + 0) (by omega)
  simpa using (tower_two_one hK a' _ rfl A hdet hA c c hc hc).cycFact

end CFSG.LeanEval.Ore.GLCore
