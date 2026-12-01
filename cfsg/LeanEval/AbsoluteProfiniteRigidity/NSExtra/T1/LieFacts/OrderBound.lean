module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Defs
public import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import CFSG.Assembly.InCatalogConverse

/-!
# Crude order bounds for finite groups of Lie type

For a valid Lie-type index `d` with field order `q` and rank `r`:
`q ≤ |d.Group| ≤ q ^ (8 (r+1)^2)`.  The constant `8` works for all families (the bound is
proved factor by factor from the order formula `lieOrderFormula`, using `q^k - 1 ≤ q^k` and
`q^k + 1 ≤ q^(k+1)`).

## Main results

* `LieOrderBound.order*_le` / `order*_ge`: per-family upper bound `q^(8 (r+1)^2)` and lower bound
  `q` for each order polynomial (`orderA`, `orderTwistedA`, `orderBC`, `orderD`, `orderTwistedD`,
  `orderE6`, ..., `orderTits`).
* `card_group_eq_formula`: `|d.Group|` equals the order formula `lieOrderFormula`.
* `card_group_le_fieldOrder_pow`: `|d.Group| ≤ q ^ (8 (r+1)^2)`.
* `fieldOrder_le_card_group`: `q ≤ |d.Group|`.

## Blueprint

Used for the bounded-rank case of the class-number node `KP` (`lieClassNumberPoly`,
`Outer/ClassNumberPoly`) of `BLUEPRINT.md` / `BLUEPRINT-ClassNumber.md` ("bounded rank via `|G|`"),
where `k(G) ≤ |G|` is polynomial in `q`.

## References

Elementary consequence of the standard order formulas for the finite simple groups of Lie type
(as encoded in the corpus, `CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds`); no
sharp class-number or degree results (Liebeck–Shalev, Fulman–Guralnick) are used.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open CFSG.Open Finset

namespace LieOrderBound

variable {q : ℕ}

/-- Weaken an exponent bound: `x ≤ q ^ E` and `E ≤ M` give `x ≤ q ^ M` (for `1 ≤ q`). -/
theorem le_of_exp {x E M : ℕ} (hq : 1 ≤ q) (h : x ≤ q ^ E) (hM : E ≤ M) : x ≤ q ^ M :=
  h.trans (pow_le_pow_right₀ hq hM)

/-- `q ^ k - 1 ≤ q ^ k` (natural subtraction). -/
theorem sub_le_pow (k : ℕ) : q ^ k - 1 ≤ q ^ k := Nat.sub_le _ _

/-- `q ^ k + 1 ≤ q ^ (k + 1)` for `q ≥ 2`. -/
theorem add_le_pow (hq : 2 ≤ q) (k : ℕ) : q ^ k + 1 ≤ q ^ (k + 1) := by
  have : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]; nlinarith

/-- `q ^ k - 1` is positive for `q ≥ 2` and `k ≥ 1`. -/
theorem pos_sub (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) : 0 < q ^ k - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))

/-- If each factor on `Icc a b` is at most `q ^ K`, the product is at most `q ^ (K * (b + 1 - a))`. -/
theorem prod_Icc_le (hq : 1 ≤ q) {a b K : ℕ} (f : ℕ → ℕ) (hf : ∀ i ∈ Icc a b, f i ≤ q ^ K) :
    ∏ i ∈ Icc a b, f i ≤ q ^ (K * (b + 1 - a)) := by
  calc ∏ i ∈ Icc a b, f i ≤ (q ^ K) ^ (Icc a b).card := Finset.prod_le_pow_card _ _ _ hf
    _ = _ := by rw [← pow_mul, Nat.card_Icc]

/-- Multiplying by a positive factor preserves a lower bound `q ≤ M`. -/
theorem le_mul_pos {M b : ℕ} (h : q ≤ M) (hb : 0 < b) : q ≤ M * b :=
  h.trans (Nat.le_mul_of_pos_right _ hb)

/-- A lower bound `q ≤ M` survives `M * f / g` when `g ∣ f` and `f > 0`. -/
theorem le_mul_div {M f g : ℕ} (h : q ≤ M) (hg : g ∣ f) (hf : 0 < f) : q ≤ M * f / g := by
  rw [Nat.mul_div_assoc _ hg]
  exact le_mul_pos h (Nat.div_pos (Nat.le_of_dvd hf hg) (Nat.pos_of_dvd_of_pos hg hf))

/-- `q ≤ q ^ e` for `e ≥ 1`. -/
theorem q_le_pow (hq : 1 ≤ q) {e : ℕ} (he : 1 ≤ e) : q ≤ q ^ e :=
  Nat.le_self_pow (by omega) q

/-- `q + 1 ∣ q ^ 2 - 1` for `q ≥ 2`. -/
theorem sq_sub_dvd_add (hq : 2 ≤ q) : q + 1 ∣ q ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  exact Dvd.intro (k + 1) (by rw [show (k + 2) ^ 2 = (k + 2 + 1) * (k + 1) + 1 by ring]; simp)

/-- `q - 1 ∣ q ^ 2 - 1` for `q ≥ 2`. -/
theorem sq_sub_dvd_sub (hq : 2 ≤ q) : q - 1 ∣ q ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  exact Dvd.intro (k + 3) (by
    rw [show (k + 2) ^ 2 = (k + 2 - 1) * (k + 3) + 1 by
      rw [show k + 2 - 1 = k + 1 by omega]; ring]; simp)

/-! ### Upper bounds -/

/-- Upper bound `orderA n q ≤ q ^ (8 (n+1)^2)` (type `A_n`). -/
theorem orderA_le (hq : 2 ≤ q) (n : ℕ) : orderA n q ≤ q ^ (8 * (n + 1) ^ 2) := by
  unfold orderA
  refine (Nat.div_le_self _ _).trans ?_
  have h := prod_Icc_le (q := q) (by omega) (a := 2) (b := n + 1) (K := n + 1) (fun i => q ^ i - 1)
    (fun i hi => (sub_le_pow i).trans (pow_le_pow_right₀ (by omega) (by simp at hi; omega)))
  refine le_of_exp (by omega) ((Nat.mul_le_mul_left _ h).trans_eq (by rw [← pow_add])) ?_
  have := Nat.div_le_self (n * (n + 1)) 2
  have h2 : n + 1 + 1 - 2 = n := by omega
  rw [h2]; nlinarith

/-- Upper bound `orderTwistedA n q ≤ q ^ (8 (n+1)^2)` (type `²A_n`). -/
theorem orderTwistedA_le (hq : 2 ≤ q) (n : ℕ) : orderTwistedA n q ≤ q ^ (8 * (n + 1) ^ 2) := by
  unfold orderTwistedA
  refine (Nat.div_le_self _ _).trans ?_
  have h := prod_Icc_le (q := q) (by omega) (a := 2) (b := n + 1) (K := n + 2)
    (fun i => if Even i then q ^ i - 1 else q ^ i + 1)
    (fun i hi => by
      have hi' : i ≤ n + 1 := by simp at hi; omega
      split_ifs
      · exact (sub_le_pow i).trans (pow_le_pow_right₀ (by omega) (by omega))
      · exact (add_le_pow hq i).trans (pow_le_pow_right₀ (by omega) (by omega)))
  refine le_of_exp (by omega) ((Nat.mul_le_mul_left _ h).trans_eq (by rw [← pow_add])) ?_
  have := Nat.div_le_self (n * (n + 1)) 2
  have h2 : n + 1 + 1 - 2 = n := by omega
  rw [h2]; nlinarith

/-- Upper bound `orderBC n q ≤ q ^ (8 (n+1)^2)` (types `B_n`, `C_n`). -/
theorem orderBC_le (hq : 2 ≤ q) (n : ℕ) : orderBC n q ≤ q ^ (8 * (n + 1) ^ 2) := by
  unfold orderBC
  refine (Nat.div_le_self _ _).trans ?_
  have h := prod_Icc_le (q := q) (by omega) (a := 1) (b := n) (K := 2 * n) (fun i => q ^ (2 * i) - 1)
    (fun i hi => (sub_le_pow _).trans (pow_le_pow_right₀ (by omega) (by simp at hi; omega)))
  refine le_of_exp (by omega) ((Nat.mul_le_mul_left _ h).trans_eq (by rw [← pow_add])) ?_
  have h2 : n + 1 - 1 = n := by omega
  rw [h2]; nlinarith

/-- Upper bound `orderD n q ≤ q ^ (8 (n+1)^2)` (type `D_n`). -/
theorem orderD_le (hq : 2 ≤ q) (n : ℕ) : orderD n q ≤ q ^ (8 * (n + 1) ^ 2) := by
  unfold orderD
  refine (Nat.div_le_self _ _).trans ?_
  have h := prod_Icc_le (q := q) (by omega) (a := 1) (b := n - 1) (K := 2 * n)
    (fun i => q ^ (2 * i) - 1)
    (fun i hi => (sub_le_pow _).trans (pow_le_pow_right₀ (by omega) (by simp at hi; omega)))
  have h1 : q ^ n - 1 ≤ q ^ n := sub_le_pow n
  have := Nat.mul_le_mul (Nat.mul_le_mul_left (q ^ (n * (n - 1))) h1) h
  refine le_of_exp (by omega) (this.trans_eq (by rw [← pow_add, ← pow_add])) ?_
  have h2 : n - 1 + 1 - 1 = n - 1 := by omega
  rw [h2]
  have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (by omega)
  have : 2 * n * (n - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- Upper bound `orderTwistedD n q ≤ q ^ (8 (n+1)^2)` (type `²D_n`). -/
theorem orderTwistedD_le (hq : 2 ≤ q) (n : ℕ) : orderTwistedD n q ≤ q ^ (8 * (n + 1) ^ 2) := by
  unfold orderTwistedD
  refine (Nat.div_le_self _ _).trans ?_
  have h := prod_Icc_le (q := q) (by omega) (a := 1) (b := n - 1) (K := 2 * n)
    (fun i => q ^ (2 * i) - 1)
    (fun i hi => (sub_le_pow _).trans (pow_le_pow_right₀ (by omega) (by simp at hi; omega)))
  have h1 : q ^ n + 1 ≤ q ^ (n + 1) := add_le_pow hq n
  have := Nat.mul_le_mul (Nat.mul_le_mul_left (q ^ (n * (n - 1))) h1) h
  refine le_of_exp (by omega) (this.trans_eq (by rw [← pow_add, ← pow_add])) ?_
  have h2 : n - 1 + 1 - 1 = n - 1 := by omega
  rw [h2]
  have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (by omega)
  have : 2 * n * (n - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- Upper bound `orderE6 q ≤ q ^ (8 · 7^2)` (type `E₆`). -/
theorem orderE6_le (hq : 2 ≤ q) : orderE6 q ≤ q ^ (8 * (6 + 1) ^ 2) := by
  unfold orderE6
  refine (Nat.div_le_self _ _).trans (le_of_exp (by omega) ?_ (by norm_num : 78 ≤ _))
  calc _ ≤ q ^ 36 * q ^ 12 * q ^ 9 * q ^ 8 * q ^ 6 * q ^ 5 * q ^ 2 := by
        gcongr <;> exact sub_le_pow _
    _ = q ^ 78 := by ring

/-- Upper bound `orderTwistedE6 q ≤ q ^ (8 · 7^2)` (type `²E₆`). -/
theorem orderTwistedE6_le (hq : 2 ≤ q) : orderTwistedE6 q ≤ q ^ (8 * (6 + 1) ^ 2) := by
  unfold orderTwistedE6
  refine (Nat.div_le_self _ _).trans (le_of_exp (by omega) ?_ (by norm_num : 80 ≤ _))
  calc _ ≤ q ^ 36 * q ^ 12 * q ^ (9 + 1) * q ^ 8 * q ^ 6 * q ^ (5 + 1) * q ^ 2 := by
        gcongr
        · exact sub_le_pow _
        · exact add_le_pow hq _
        · exact sub_le_pow _
        · exact sub_le_pow _
        · exact add_le_pow hq _
        · exact sub_le_pow _
    _ = q ^ 80 := by ring

/-- Upper bound `orderE7 q ≤ q ^ (8 · 8^2)` (type `E₇`). -/
theorem orderE7_le (hq : 2 ≤ q) : orderE7 q ≤ q ^ (8 * (7 + 1) ^ 2) := by
  unfold orderE7
  refine (Nat.div_le_self _ _).trans (le_of_exp (by omega) ?_ (by norm_num : 133 ≤ _))
  calc _ ≤ q ^ 63 * q ^ 18 * q ^ 14 * q ^ 12 * q ^ 10 * q ^ 8 * q ^ 6 * q ^ 2 := by
        gcongr <;> exact sub_le_pow _
    _ = q ^ 133 := by ring

/-- Upper bound `orderE8 q ≤ q ^ (8 · 9^2)` (type `E₈`). -/
theorem orderE8_le (hq : 2 ≤ q) : orderE8 q ≤ q ^ (8 * (8 + 1) ^ 2) := by
  unfold orderE8
  refine le_of_exp (by omega) ?_ (by norm_num : 248 ≤ _)
  calc _ ≤ q ^ 120 * q ^ 30 * q ^ 24 * q ^ 20 * q ^ 18 * q ^ 14 * q ^ 12 * q ^ 8 * q ^ 2 := by
        gcongr <;> exact sub_le_pow _
    _ = q ^ 248 := by ring

/-- Upper bound `orderF4 q ≤ q ^ (8 · 5^2)` (type `F₄`). -/
theorem orderF4_le (hq : 2 ≤ q) : orderF4 q ≤ q ^ (8 * (4 + 1) ^ 2) := by
  unfold orderF4
  refine le_of_exp (by omega) ?_ (by norm_num : 52 ≤ _)
  calc _ ≤ q ^ 24 * q ^ 12 * q ^ 8 * q ^ 6 * q ^ 2 := by
        gcongr <;> exact sub_le_pow _
    _ = q ^ 52 := by ring

/-- Upper bound `orderG2 q ≤ q ^ (8 · 3^2)` (type `G₂`). -/
theorem orderG2_le (hq : 2 ≤ q) : orderG2 q ≤ q ^ (8 * (2 + 1) ^ 2) := by
  unfold orderG2
  refine le_of_exp (by omega) ?_ (by norm_num : 14 ≤ _)
  calc _ ≤ q ^ 6 * q ^ 6 * q ^ 2 := by
        gcongr <;> exact sub_le_pow _
    _ = q ^ 14 := by ring

/-- Upper bound `orderTrialityD4 q ≤ q ^ (8 · 5^2)` (type `³D₄`). -/
theorem orderTrialityD4_le (hq : 2 ≤ q) : orderTrialityD4 q ≤ q ^ (8 * (4 + 1) ^ 2) := by
  unfold orderTrialityD4
  refine le_of_exp (by omega) ?_ (by norm_num : 29 ≤ _)
  have h1 : q ^ 8 + q ^ 4 + 1 ≤ q ^ 9 := by
    have a : 2 ≤ q ^ 4 := by
      calc 2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ 4 := pow_le_pow_right₀ (by omega) (by omega)
    have e8 : q ^ 8 = q ^ 4 * q ^ 4 := by ring
    have e9 : q ^ 9 = q ^ 4 * q ^ 4 * q := by ring
    rw [e8, e9]
    nlinarith
  calc _ ≤ q ^ 12 * q ^ 9 * q ^ 6 * q ^ 2 := by
        gcongr
        · exact sub_le_pow _
        · exact sub_le_pow _
    _ = q ^ 29 := by ring

/-- Upper bound `orderSuzuki q ≤ q ^ (8 · 3^2)` (Suzuki groups `²B₂`). -/
theorem orderSuzuki_le (hq : 2 ≤ q) : orderSuzuki q ≤ q ^ (8 * (2 + 1) ^ 2) := by
  unfold orderSuzuki
  refine le_of_exp (by omega) ?_ (by norm_num : 6 ≤ _)
  have h1 : q ^ 2 + 1 ≤ q ^ 3 := add_le_pow hq 2
  have h2 : q - 1 ≤ q := Nat.sub_le _ _
  calc _ ≤ q ^ 2 * q ^ 3 * q := by gcongr
    _ = q ^ 6 := by ring

/-- Upper bound `orderRee q ≤ q ^ (8 · 3^2)` (Ree groups `²G₂`). -/
theorem orderRee_le (hq : 2 ≤ q) : orderRee q ≤ q ^ (8 * (2 + 1) ^ 2) := by
  unfold orderRee
  refine le_of_exp (by omega) ?_ (by norm_num : 8 ≤ _)
  have h1 : q ^ 3 + 1 ≤ q ^ 4 := add_le_pow hq 3
  have h2 : q - 1 ≤ q := Nat.sub_le _ _
  calc _ ≤ q ^ 3 * q ^ 4 * q := by gcongr
    _ = q ^ 8 := by ring

/-- Upper bound `orderTwistedF4 q ≤ q ^ (8 · 5^2)` (Ree groups `²F₄`). -/
theorem orderTwistedF4_le (hq : 2 ≤ q) : orderTwistedF4 q ≤ q ^ (8 * (4 + 1) ^ 2) := by
  unfold orderTwistedF4
  refine le_of_exp (by omega) ?_ (by norm_num : 28 ≤ _)
  have h1 : q ^ 6 + 1 ≤ q ^ 7 := add_le_pow hq 6
  have h2 : q ^ 3 + 1 ≤ q ^ 4 := add_le_pow hq 3
  have h3 : q - 1 ≤ q := Nat.sub_le _ _
  calc _ ≤ q ^ 12 * q ^ 7 * q ^ 4 * q ^ 4 * q := by
        gcongr
        exact sub_le_pow _
    _ = q ^ 28 := by ring

/-- Upper bound `orderTits ≤ 2 ^ (8 · 5^2)` for the Tits group. -/
theorem orderTits_le : orderTits ≤ 2 ^ (8 * (4 + 1) ^ 2) := by
  unfold orderTits; norm_num

/-! ### Lower bounds -/

/-- Lower bound `q ≤ orderA n q` (type `A_n`, `n ≥ 1`). -/
theorem orderA_ge (hq : 2 ≤ q) {n : ℕ} (hn : 1 ≤ n) : q ≤ orderA n q := by
  unfold orderA
  have hmem : 2 ∈ Icc 2 (n + 1) := by simp; omega
  have hdvd : Nat.gcd (n + 1) (q - 1) ∣ ∏ i ∈ Icc 2 (n + 1), (q ^ i - 1) :=
    ((Nat.gcd_dvd_right _ _).trans (sq_sub_dvd_sub hq)).trans
      (Finset.dvd_prod_of_mem (fun i => q ^ i - 1) hmem)
  have hpos : 0 < ∏ i ∈ Icc 2 (n + 1), (q ^ i - 1) :=
    Finset.prod_pos fun i hi => pos_sub hq (by simp at hi; omega)
  exact le_mul_div (q_le_pow (by omega) (by
    have : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by omega)
    omega)) hdvd hpos

/-- Lower bound `q ≤ orderTwistedA n q` (type `²A_n`, `n ≥ 2`). -/
theorem orderTwistedA_ge (hq : 2 ≤ q) {n : ℕ} (hn : 2 ≤ n) : q ≤ orderTwistedA n q := by
  unfold orderTwistedA
  have hmem : 2 ∈ Icc 2 (n + 1) := by simp; omega
  have hdvd : Nat.gcd (n + 1) (q + 1) ∣
      ∏ i ∈ Icc 2 (n + 1), (if Even i then q ^ i - 1 else q ^ i + 1) := by
    refine ((Nat.gcd_dvd_right _ _).trans (sq_sub_dvd_add hq)).trans ?_
    have := Finset.dvd_prod_of_mem (fun i => if Even i then q ^ i - 1 else q ^ i + 1) hmem
    simpa using this
  have hpos : 0 < ∏ i ∈ Icc 2 (n + 1), (if Even i then q ^ i - 1 else q ^ i + 1) :=
    Finset.prod_pos fun i hi => by
      have : 1 ≤ i := by simp at hi; omega
      split_ifs
      · exact pos_sub hq this
      · omega
  exact le_mul_div (q_le_pow (by omega) (by
    have : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by omega)
    omega)) hdvd hpos

/-- Lower bound `q ≤ orderBC n q` (types `B_n`, `C_n`, `n ≥ 1`). -/
theorem orderBC_ge (hq : 2 ≤ q) {n : ℕ} (hn : 1 ≤ n) : q ≤ orderBC n q := by
  unfold orderBC
  have hmem : 1 ∈ Icc 1 n := by simp; omega
  have hdvd : Nat.gcd 2 (q - 1) ∣ ∏ i ∈ Icc 1 n, (q ^ (2 * i) - 1) :=
    ((Nat.gcd_dvd_right _ _).trans (by simpa using sq_sub_dvd_sub hq)).trans
      (Finset.dvd_prod_of_mem (fun i => q ^ (2 * i) - 1) hmem)
  have hpos : 0 < ∏ i ∈ Icc 1 n, (q ^ (2 * i) - 1) :=
    Finset.prod_pos fun i hi => pos_sub hq (by simp at hi; omega)
  exact le_mul_div (q_le_pow (by omega) (by nlinarith)) hdvd hpos

/-- Lower bound `q ≤ orderD n q` (type `D_n`, `n ≥ 2`). -/
theorem orderD_ge (hq : 2 ≤ q) {n : ℕ} (hn : 2 ≤ n) : q ≤ orderD n q := by
  unfold orderD
  have hdvd : Nat.gcd 4 (q ^ n - 1) ∣ (q ^ n - 1) := Nat.gcd_dvd_right _ _
  have hpos : 0 < q ^ n - 1 := pos_sub hq (by omega)
  have hP : 0 < ∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1) :=
    Finset.prod_pos fun i hi => pos_sub hq (by simp at hi; omega)
  rw [show q ^ (n * (n - 1)) * (q ^ n - 1) * ∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1) =
    (q ^ (n * (n - 1)) * ∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1)) * (q ^ n - 1) by ring]
  exact le_mul_div (le_mul_pos (q_le_pow (by omega) (Nat.mul_pos (by omega) (by omega))) hP) hdvd hpos

/-- Lower bound `q ≤ orderTwistedD n q` (type `²D_n`, `n ≥ 2`). -/
theorem orderTwistedD_ge (hq : 2 ≤ q) {n : ℕ} (hn : 2 ≤ n) : q ≤ orderTwistedD n q := by
  unfold orderTwistedD
  have hdvd : Nat.gcd 4 (q ^ n + 1) ∣ (q ^ n + 1) := Nat.gcd_dvd_right _ _
  have hpos : 0 < q ^ n + 1 := Nat.succ_pos _
  have hP : 0 < ∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1) :=
    Finset.prod_pos fun i hi => pos_sub hq (by simp at hi; omega)
  rw [show q ^ (n * (n - 1)) * (q ^ n + 1) * ∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1) =
    (q ^ (n * (n - 1)) * ∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1)) * (q ^ n + 1) by ring]
  exact le_mul_div (le_mul_pos (q_le_pow (by omega) (Nat.mul_pos (by omega) (by omega))) hP) hdvd hpos

/-- Lower bound `q ≤ orderE6 q` (type `E₆`). -/
theorem orderE6_ge (hq : 2 ≤ q) : q ≤ orderE6 q := by
  unfold orderE6
  have p := fun k (hk : 1 ≤ k) => pos_sub hq hk
  exact le_mul_div (le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos
    (q_le_pow (by omega) (by omega)) (p 12 (by omega))) (p 9 (by omega))) (p 8 (by omega)))
    (p 6 (by omega))) (p 5 (by omega))) ((Nat.gcd_dvd_right _ _).trans (sq_sub_dvd_sub hq))
    (p 2 (by omega))

/-- Lower bound `q ≤ orderTwistedE6 q` (type `²E₆`). -/
theorem orderTwistedE6_ge (hq : 2 ≤ q) : q ≤ orderTwistedE6 q := by
  unfold orderTwistedE6
  have p := fun k (hk : 1 ≤ k) => pos_sub hq hk
  have p' : ∀ k, 0 < q ^ k + 1 := fun k => Nat.succ_pos _
  exact le_mul_div (le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos
    (q_le_pow (by omega) (by omega)) (p 12 (by omega))) (p' 9)) (p 8 (by omega)))
    (p 6 (by omega))) (p' 5)) ((Nat.gcd_dvd_right _ _).trans (sq_sub_dvd_add hq))
    (p 2 (by omega))

/-- Lower bound `q ≤ orderE7 q` (type `E₇`). -/
theorem orderE7_ge (hq : 2 ≤ q) : q ≤ orderE7 q := by
  unfold orderE7
  have p := fun k (hk : 1 ≤ k) => pos_sub hq hk
  exact le_mul_div (le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos
    (q_le_pow (by omega) (by omega)) (p 18 (by omega))) (p 14 (by omega))) (p 12 (by omega)))
    (p 10 (by omega))) (p 8 (by omega))) (p 6 (by omega)))
    ((Nat.gcd_dvd_right _ _).trans (sq_sub_dvd_sub hq)) (p 2 (by omega))

/-- Lower bound `q ≤ orderE8 q` (type `E₈`). -/
theorem orderE8_ge (hq : 2 ≤ q) : q ≤ orderE8 q := by
  unfold orderE8
  have p := fun k (hk : 1 ≤ k) => pos_sub hq hk
  exact le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos
    (le_mul_pos (q_le_pow (by omega) (by omega)) (p 30 (by omega))) (p 24 (by omega)))
    (p 20 (by omega))) (p 18 (by omega))) (p 14 (by omega))) (p 12 (by omega)))
    (p 8 (by omega))) (p 2 (by omega))

/-- Lower bound `q ≤ orderF4 q` (type `F₄`). -/
theorem orderF4_ge (hq : 2 ≤ q) : q ≤ orderF4 q := by
  unfold orderF4
  have p := fun k (hk : 1 ≤ k) => pos_sub hq hk
  exact le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos (q_le_pow (by omega) (by omega))
    (p 12 (by omega))) (p 8 (by omega))) (p 6 (by omega))) (p 2 (by omega))

/-- Lower bound `q ≤ orderG2 q` (type `G₂`). -/
theorem orderG2_ge (hq : 2 ≤ q) : q ≤ orderG2 q := by
  unfold orderG2
  have p := fun k (hk : 1 ≤ k) => pos_sub hq hk
  exact le_mul_pos (le_mul_pos (q_le_pow (by omega) (by omega)) (p 6 (by omega)))
    (p 2 (by omega))

/-- Lower bound `q ≤ orderTrialityD4 q` (type `³D₄`). -/
theorem orderTrialityD4_ge (hq : 2 ≤ q) : q ≤ orderTrialityD4 q := by
  unfold orderTrialityD4
  have p := fun k (hk : 1 ≤ k) => pos_sub hq hk
  exact le_mul_pos (le_mul_pos (le_mul_pos (q_le_pow (by omega) (by omega))
    (Nat.succ_pos _)) (p 6 (by omega))) (p 2 (by omega))

/-- Lower bound `q ≤ orderSuzuki q` (Suzuki groups). -/
theorem orderSuzuki_ge (hq : 2 ≤ q) : q ≤ orderSuzuki q := by
  unfold orderSuzuki
  exact le_mul_pos (le_mul_pos (q_le_pow (by omega) (by omega)) (Nat.succ_pos _))
    (Nat.sub_pos_of_lt (by omega))

/-- Lower bound `q ≤ orderRee q` (Ree groups `²G₂`). -/
theorem orderRee_ge (hq : 2 ≤ q) : q ≤ orderRee q := by
  unfold orderRee
  exact le_mul_pos (le_mul_pos (q_le_pow (by omega) (by omega)) (Nat.succ_pos _))
    (Nat.sub_pos_of_lt (by omega))

/-- Lower bound `q ≤ orderTwistedF4 q` (Ree groups `²F₄`). -/
theorem orderTwistedF4_ge (hq : 2 ≤ q) : q ≤ orderTwistedF4 q := by
  unfold orderTwistedF4
  have p := fun k (hk : 1 ≤ k) => pos_sub hq hk
  exact le_mul_pos (le_mul_pos (le_mul_pos (le_mul_pos (q_le_pow (by omega) (by omega))
    (Nat.succ_pos _)) (p 4 (by omega))) (Nat.succ_pos _)) (Nat.sub_pos_of_lt (by omega))

/-- Lower bound `2 ≤ orderTits` for the Tits group. -/
theorem orderTits_ge : 2 ≤ orderTits := by unfold orderTits; norm_num

end LieOrderBound

open LieOrderBound CFSG.HardMathSupport.Solomon.Coordinator in
/-- The cardinality of `d.Group` is given by the order formula `lieOrderFormula`. -/
theorem card_group_eq_formula (d : TauCeti.ValidLieTypeIndex) :
    Nat.card d.Group = I1420.lieOrderFormula d.1 := by
  haveI := (CFSG.Assembly.index_finite_simple (.lie d)).1
  exact lieOrderBridge_holds d d.Group ⟨MulEquiv.refl _⟩

open LieOrderBound CFSG.HardMathSupport.Solomon.Coordinator in
/-- Crude order bound for finite groups of Lie type: `|d.Group| ≤ q^(8 (r+1)^2)` with
`q = d.fieldOrder`, `r = d.rank`. The constant `8` works for every family (classical families by
factor-wise estimates, exceptional and Suzuki–Ree families by direct computation). -/
theorem card_group_le_fieldOrder_pow (d : TauCeti.ValidLieTypeIndex) :
    Nat.card d.Group ≤ d.fieldOrder ^ (8 * (d.rank + 1) ^ 2) := by
  rw [card_group_eq_formula]
  obtain ⟨d, hd⟩ := d
  have hs : d.InStandardRange := ((TauCeti.LieTypeIndex.valid_iff d).1 hd).1
  rw [TauCeti.LieTypeIndex.inStandardRange_iff] at hs
  cases d with
  | A n q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderA_le q.isPrimePow_card.two_le n
  | twistedA n q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderTwistedA_le q.isPrimePow_card.two_le n
  | B n q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderBC_le q.isPrimePow_card.two_le n
  | C n q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderBC_le q.isPrimePow_card.two_le n
  | D n q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderD_le q.isPrimePow_card.two_le n
  | twistedD n q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderTwistedD_le q.isPrimePow_card.two_le n
  | E6 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderE6_le q.isPrimePow_card.two_le
  | E7 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderE7_le q.isPrimePow_card.two_le
  | E8 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderE8_le q.isPrimePow_card.two_le
  | F4 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderF4_le q.isPrimePow_card.two_le
  | G2 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderG2_le q.isPrimePow_card.two_le
  | twistedE6 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderTwistedE6_le q.isPrimePow_card.two_le
  | trialityD4 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderTrialityD4_le q.isPrimePow_card.two_le
  | suzuki m =>
    simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]
    exact orderSuzuki_le (Nat.prime_two.isPrimePow.pow (k := 2 * m + 1) (by omega)).two_le
  | reeG2 m => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderRee_le (Nat.prime_three.isPrimePow.pow (k := 2 * m + 1) (by omega)).two_le
  | reeF4 m => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderTwistedF4_le (Nat.prime_two.isPrimePow.pow (k := 2 * m + 1) (by omega)).two_le
  | tits => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderTits_le

open LieOrderBound CFSG.HardMathSupport.Solomon.Coordinator in
/-- Lower bound: `q ≤ |d.Group|`. -/
theorem fieldOrder_le_card_group (d : TauCeti.ValidLieTypeIndex) :
    d.fieldOrder ≤ Nat.card d.Group := by
  rw [card_group_eq_formula]
  obtain ⟨d, hd⟩ := d
  have hs : d.InStandardRange := ((TauCeti.LieTypeIndex.valid_iff d).1 hd).1
  rw [TauCeti.LieTypeIndex.inStandardRange_iff] at hs
  cases d with
  | A n q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderA_ge q.isPrimePow_card.two_le hs.1
  | twistedA n q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderTwistedA_ge q.isPrimePow_card.two_le hs.1
  | B n q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderBC_ge q.isPrimePow_card.two_le (by omega)
  | C n q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderBC_ge q.isPrimePow_card.two_le (by omega)
  | D n q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderD_ge q.isPrimePow_card.two_le (by omega)
  | twistedD n q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderTwistedD_ge q.isPrimePow_card.two_le (by omega)
  | E6 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderE6_ge q.isPrimePow_card.two_le
  | E7 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderE7_ge q.isPrimePow_card.two_le
  | E8 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderE8_ge q.isPrimePow_card.two_le
  | F4 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderF4_ge q.isPrimePow_card.two_le
  | G2 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderG2_ge q.isPrimePow_card.two_le
  | twistedE6 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderTwistedE6_ge q.isPrimePow_card.two_le
  | trialityD4 q => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderTrialityD4_ge q.isPrimePow_card.two_le
  | suzuki m => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderSuzuki_ge (Nat.prime_two.isPrimePow.pow (k := 2 * m + 1) (by omega)).two_le
  | reeG2 m => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderRee_ge (Nat.prime_three.isPrimePow.pow (k := 2 * m + 1) (by omega)).two_le
  | reeF4 m => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderTwistedF4_ge (Nat.prime_two.isPrimePow.pow (k := 2 * m + 1) (by omega)).two_le
  | tits => simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_A, TauCeti.LieTypeIndex.fieldOrder_twistedA, TauCeti.LieTypeIndex.fieldOrder_B, TauCeti.LieTypeIndex.fieldOrder_C, TauCeti.LieTypeIndex.fieldOrder_D, TauCeti.LieTypeIndex.fieldOrder_twistedD, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2, TauCeti.LieTypeIndex.fieldOrder_twistedE6, TauCeti.LieTypeIndex.fieldOrder_trialityD4, TauCeti.LieTypeIndex.fieldOrder_suzuki, TauCeti.LieTypeIndex.fieldOrder_reeF4, TauCeti.LieTypeIndex.fieldOrder_reeG2, TauCeti.LieTypeIndex.fieldOrder_tits]; exact orderTits_ge

end NikolovSegal.KeyThm.T1
