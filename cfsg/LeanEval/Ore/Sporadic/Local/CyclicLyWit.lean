module

public import LeanEval.Ore.Sporadic.Local.CyclicLyModel

/-!
# Ly: elements of order 37 and 67 with inversion witnesses

`t = a · (c a c⁻¹)` (a product of two involutions, `c` a short word), so `a t a⁻¹ = t⁻¹`;
the order and the relation `t · (a t a) = 1` are packed kernel checks.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Cyclic.LyWit

open CFSG.KC.Ord CFSG.KD.OrdLy CFSG.KS.SporSch.LyM CertificateChecks.KernelSporSch.LyBS
open CertificateChecks.KernelSporSch.LyBSF CFSG.HardMathSupport.Cooperstein.Coordinator.FFSporadic
open CFSG.Sporadic.LySchreier.Native CFSG.Sporadic.He.Native CFSG.Sporadic.Ly.Native
open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore.Cyclic.LyFix

local notation "U" X:max => unpackL 111 12 1332 X

@[expose] def tw37 : List Int :=
  [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1, 1, -2, 1, -2, 1, -2, -2, 1, -2, 1, -2, 1, -2]

@[expose] def tw67 : List Int :=
  [1, 2, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2,
    -2, -2, -2]

theorem conj_aux {G : Type*} [Group G] {t a : G} {m : ℕ} (h1 : t * (a * t * a) = 1)
    (ho : orderOf t = m + 1) : a * t * a = t ^ m := by
  rw [eq_inv_of_mul_eq_one_right h1]
  have hp : t ^ m * t = 1 := by rw [← pow_succ, ← ho, pow_orderOf_eq_one]
  exact (eq_inv_of_mul_eq_one_left hp).symm

theorem conj_inv_aux {G : Type*} [Group G] {t a : G} {m : ℕ} (h1 : t * (a * t * a) = 1)
    (ha2 : a * a = 1) (ho : orderOf t = m + 1) : a * t * a⁻¹ = t ^ m := by
  rw [show a⁻¹ = a from (eq_inv_of_mul_eq_one_left ha2).symm, eq_inv_of_mul_eq_one_right h1]
  have hp : t ^ m * t = 1 := by rw [← pow_succ, ← ho, pow_orderOf_eq_one]
  exact (eq_inv_of_mul_eq_one_left hp).symm

theorem word_eq_one (w : List Int)
    (c : Nat.beq (wordR 5 12 1332 111 8 L H CM RM GS GSI ONE w) ONE = true) :
    evalWord seedFam w = 1 := by
  obtain ⟨hG, -⟩ := CertificateChecks.KernelLyDih.wordE w
  have rep : RepM (lySeedWordM w) (evalWord seedFam w) :=
    repM_evalWordM repM_seedM repM_seedMInv w
  rw [hG, Nat.eq_of_beq_eq_true c, ← idE] at rep
  exact rep.unique repM_id



theorem check_t37 : evalWord seedFam (tw37 ++ [1] ++ tw37 ++ [1]) = 1 :=
  word_eq_one _ (by decide +kernel)

theorem check_t67 : evalWord seedFam (tw67 ++ [1] ++ tw67 ++ [1]) = 1 :=
  word_eq_one _ (by decide +kernel)

theorem check_a : evalWord seedFam [1, 1] = 1 := word_eq_one _ (by decide +kernel)

theorem order_t37 : orderOf (evalWord seedFam tw37) = 37 := by
  haveI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  exact order_of_word tw37 37 (by decide +kernel) (by decide +kernel)

theorem order_t67 : orderOf (evalWord seedFam tw67) = 67 := by
  haveI : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  exact order_of_word tw67 67 (by decide +kernel) (by decide +kernel)

end CFSG.LeanEval.Ore.Cyclic.LyWit

namespace CFSG.LeanEval.Ore.Cyclic.LyWit2

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore.Cyclic.LyWit

theorem eval_dih (w : List Int) :
    evalWord seedFam (w ++ [1] ++ w ++ [1]) = evalWord seedFam w * a * evalWord seedFam w * a := by
  simp only [evalWord, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, letterVal, seedFam]
  simp

theorem a_mul_a : a * a = 1 := by
  have h := check_a
  simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    letterVal, seedFam] at h
  simpa using h

theorem dih_rel {w : List Int} (hc : evalWord seedFam (w ++ [1] ++ w ++ [1]) = 1) :
    a * evalWord seedFam w * a = (evalWord seedFam w)⁻¹ := by
  rw [eval_dih] at hc
  exact eq_inv_of_mul_eq_one_right (by rw [← hc]; simp only [mul_assoc])

/-- `t37`, `t67` with inversion witnesses `a t a⁻¹ = t ^ (p - 1)`. -/
theorem wit_t37 : a * evalWord seedFam tw37 * a⁻¹ = evalWord seedFam tw37 ^ 36 := by
  rw [a_inv', dih_rel check_t37, inv_eq_iff_mul_eq_one, ← pow_succ']
  rw [show 36 + 1 = 37 from rfl, ← order_t37]
  exact pow_orderOf_eq_one _

theorem wit_t67 : a * evalWord seedFam tw67 * a⁻¹ = evalWord seedFam tw67 ^ 66 := by
  rw [a_inv', dih_rel check_t67, inv_eq_iff_mul_eq_one, ← pow_succ']
  rw [show 66 + 1 = 67 from rfl, ← order_t67]
  exact pow_orderOf_eq_one _

/-! ### Exports in the shape of `LyR3/Inputs.lean` (`wit_t37`, `wit_t67`, `card_t*`) -/

theorem wit_t37' : ∃ (n : J) (m : ℕ), n * evalWord seedFam tw37 * n⁻¹ = evalWord seedFam tw37 ^ (m + 1) ∧
    Nat.Coprime m 37 := ⟨a, 35, wit_t37, by norm_num⟩

theorem wit_t67' : ∃ (n : J) (m : ℕ), n * evalWord seedFam tw67 * n⁻¹ = evalWord seedFam tw67 ^ (m + 1) ∧
    Nat.Coprime m 67 := ⟨a, 65, wit_t67, by norm_num⟩

theorem card_of_order
    (h3 : ∀ u z : J, (orderOf z = 31 ∨ orderOf z = 37 ∨ orderOf z = 67) → orderOf u = 3 →
      ¬ Commute u z) {t : J} {p : ℕ} (hp : p = 31 ∨ p = 37 ∨ p = 67) (ht : orderOf t = p) :
    Nat.card (Subgroup.centralizer ({t} : Set J)) = p := by
  rw [← ht]
  exact CFSG.LeanEval.Ore.Cyclic.LyModel.ly_big_centralizers_J h3 t (ht ▸ hp)

end CFSG.LeanEval.Ore.Cyclic.LyWit2
