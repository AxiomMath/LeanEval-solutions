module

public import CFSG.Sporadic.Ly
public import CFSG.Sporadic.Schreier.LySylow
public import CFSG.RankThree.PartOne.KS.LyFiveCore
public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.Ore.Sporadic.LyR3.Ly31
public import LeanEval.Ore.Sporadic.LyR3.StageCyclic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import LeanEval.Ore.Sporadic.LyR3.EvenMain
public import LeanEval.Ore.Sporadic.LyR3.Five.B
public import LeanEval.Ore.Sporadic.LyR3.Five.A
public import LeanEval.Ore.Sporadic.LyR3.Five.A
public import LeanEval.Ore.Sporadic.LyR3.Wit67
public import LeanEval.Ore.Sporadic.LyR3.Cent
public import LeanEval.Ore.Sporadic.LyR3.Wit37
public import LeanEval.Ore.Sporadic.LyR3.Excl3137
public import LeanEval.Ore.Sporadic.LyR3.Class3
public import LeanEval.Ore.Sporadic.LyR3.Stage3
public import LeanEval.Ore.Sporadic.Local.CyclicLyWit
public import LeanEval.Ore.Sporadic.LyR3.Stage7J
public import LeanEval.Ore.Sporadic.LyR3.Stage11J
public import LeanEval.Ore.Sporadic.LyR3.Stage3

/-!
# Lyons group, route R3 (local covering): the sorried per-stage inputs

`J` is the corpus group `Ly ≤ GL(111,5)`.  See `tasks/spor-Ly-R3.md`.  Every `sorry` here is an input:

| input | owner |
|---|---|
| `heven` | PROVED (`EvenMain.lean`, s-Ly-2) |
| `t3A t3B`, `class3`, `stage3A`, `stage3B` | s-Ly-3 (classification), s-Ly-R3 (stages) |
| `stage5A`, `stage5B` | s-Ly-5 (t5A, t5B, classification and exact centralisers are in the corpus, see Main) |
| `t7 t11 t31 t37 t67`, orders, `stage7 … stage67` | s-Ly-W (elements, witnesses), s-Ly-R3 (stage statements) |
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

/-- The odd stage-`p` statement (L0″) for the order-`p` element `t`: every `g ∈ C(t)` of odd order with `t ∈ ⟨g⟩` and
no prime `> p` dividing `ord g` is a commutator. -/
@[expose] def Stage (p : ℕ) (t : J) : Prop :=
  ∀ g ∈ Subgroup.centralizer ({t} : Set J), t ∈ Subgroup.zpowers g →
    Odd (orderOf g) → (∀ q, q.Prime → p < q → ¬ q ∣ orderOf g) → g ∈ commutatorSet J

/-! ### Even-order elements (L0″): everything through `C(lyz) = lyC ≅ 2.A11` -/

-- `heven` is proved in `EvenMain.lean` (all of `C(lyz) = 2.A11` consists of commutators).

/-! ### p = 3: the two classes of elements of order 3 -/

@[expose] noncomputable def t3A : J := x1J
@[expose] noncomputable def t3B : J := x1J * x2J
theorem order_t3A : orderOf t3A = 3 := lyons_spec.1
theorem order_t3B : orderOf t3B = 3 := order_x1x2_J
/-- classification of the elements of order 3 (`LyData.lemma45_classes`, via `class3_J`) -/
theorem class3 : ∀ s : J, orderOf s = 3 → IsConj t3A s ∨ IsConj t3B s := class3_J
theorem stage3A : Stage 3 t3A := stage3A_J
theorem stage3B : Stage 3 t3B := stage3B_J

/-! ### p = 5: the two classes of elements of order 5 (corpus `LyFiveCore`: classification and exact centralisers) -/

/-- representatives of the two classes of elements of order 5 (5A, 5B) -/
@[expose] noncomputable def t5A : J := CFSG.RankThree.Native.lyFiveXJ
@[expose] noncomputable def t5B : J :=
  CFSG.RankThree.Native.lyFiveVJ 0 * CFSG.RankThree.Native.lyFiveVJ 1

theorem stage5A : Stage 5 t5A := stage5A_core
theorem stage5B : Stage 5 t5B := stage5B_core

/-! ### p ∈ {7, 11, 31, 37, 67}: `p ∥ |J|`, one element of order `p` suffices (L3) -/

theorem class3_std : ∀ s : J, orderOf s = 3 → IsConj x1J s ∨ IsConj (x1J * x2J) s := class3_J

@[expose] noncomputable def t7 : J := (Kit.wd [4]) ^ 3
@[expose] noncomputable def t11 : J := Ly77.t11
theorem order_t7 : orderOf t7 = 7 := by
  rw [show t7 = (Kit.wd [4]) ^ 3 from rfl,
    orderOf_pow_of_dvd (x := Kit.wd [4]) (n := 3) (by norm_num) (by rw [Kit.order_g21]; norm_num),
    Kit.order_g21]
theorem order_t11 : orderOf t11 = 11 := Ly77.order_t11
theorem stage7 : Stage 7 t7 := fun g _ ht hodd hpr => stage7_J class3_std g ht hodd hpr
theorem stage11 : Stage 11 t11 := fun g _ ht hodd hpr => stage11_J class3_std g ht hodd hpr

/-! #### 31: element and normaliser witness from `Ly31.lean` (`t31 = aStar 2`, `x31 t31 x31⁻¹ = t31^26`) -/

noncomputable def t31 : J := Kit.wd [3]
theorem order_t31 : orderOf t31 = 31 := Kit.order_t31'
/-- no element of order 3 commutes with an element of order 31, 37 or 67 (`not_commute_three_prime`, s-Ly-3) -/
theorem h3_big : ∀ u z : J, (orderOf z = 31 ∨ orderOf z = 37 ∨ orderOf z = 67) → orderOf u = 3 →
    ¬ Commute u z := by
  intro u z hz hu hc
  rcases hz with e | e | e <;>
    exact not_commute_three_prime (by norm_num) (by norm_num) hu e hc.symm
/-- `C(t31) = ⟨t31⟩` (Sylow arithmetic + fixed-space exclusions; the order-3 exclusion is `not_commute_three_prime`) -/
theorem card_t31 : Nat.card (Subgroup.centralizer ({t31} : Set J)) = 31 :=
  Cyclic.LyWit2.card_of_order h3_big (Or.inl rfl) order_t31
theorem stage31 : Stage 31 t31 := fun g hg _ _ _ =>
  cyclic_stage t31 (Kit.wd Kit.x31) 31 25 (by norm_num) order_t31 card_t31
    (by simpa [t31] using Kit.x31_conj) (by norm_num) g hg

/-! #### 37, 67: elements, orders, `C(t) = ⟨t⟩` and a normaliser witness (owner fa095fff) -/

@[irreducible] noncomputable def t37 : J := Wit37.t37
@[irreducible] noncomputable def t67 : J := Wit67.t67
theorem t37_eq : t37 = Wit37.t37 := by unfold t37; rfl
theorem order_t37 : orderOf t37 = 37 := by rw [t37_eq]; exact Wit37.order_t37
theorem t67_eq : t67 = Wit67.t67 := by unfold t67; rfl
theorem order_t67 : orderOf t67 = 67 := by rw [t67_eq]; exact Wit67.order_t67
/-- `C(t37) = ⟨t37⟩`: `37:18` witness (absorbs 3, 7) + the 31–37 exclusion `Excl3137.ly_no_31_37`. -/
theorem card_t37 : Nat.card (Subgroup.centralizer ({t37} : Set J)) = 37 :=
  CFSG.LeanEval.Ore.Cyclic.LyModel.card_centralizer_37 (k := 21) order_t37
    (by rw [t37_eq]; exact Wit37.conj_t37) (by
      rw [Cyclic.orderOf_zmod_eq (p := 37) (k := 21) (e := 18) (by norm_num) (by decide +kernel)
        (by decide +kernel)]
      norm_num)
    (fun u hu hc => Excl3137.ly_no_31_37 t37 u order_t37 hu hc.symm)
/-- `C(t67) = ⟨t67⟩`: unconditional, from the `67:22` witness `Wit67.conj_t67` (Sylow arithmetic absorbs 3, 7, 11, 31). -/
theorem card_t67 : Nat.card (Subgroup.centralizer ({t67} : Set J)) = 67 :=
  CFSG.LeanEval.Ore.Cyclic.LyModel.card_centralizer_67 order_t67 (by rw [t67_eq]; exact Wit67.conj_t67)
/-- `n t37 n⁻¹ = t37^(m+1)` with `gcd(m, 37) = 1` (e.g. an involution inverting `t37`: `m = 35`) -/
theorem wit_t37 : ∃ (n : J) (m : ℕ), n * t37 * n⁻¹ = t37 ^ (m + 1) ∧ Nat.Coprime m 37 :=
  ⟨Wit37.x37, 20, by rw [t37_eq]; exact Wit37.conj_t37, by norm_num⟩
theorem wit_t67 : ∃ (n : J) (m : ℕ), n * t67 * n⁻¹ = t67 ^ (m + 1) ∧ Nat.Coprime m 67 :=
  ⟨Wit67.x67, 26, by rw [t67_eq]; exact Wit67.conj_t67, by norm_num⟩
theorem stage37 : Stage 37 t37 := fun g hg _ _ _ => by
  obtain ⟨n, m, h1, h2⟩ := wit_t37
  exact cyclic_stage t37 n 37 m (by norm_num) order_t37 card_t37 h1 h2 g hg
theorem stage67 : Stage 67 t67 := fun g hg _ _ _ => by
  obtain ⟨n, m, h1, h2⟩ := wit_t67
  exact cyclic_stage t67 n 67 m (by norm_num) order_t67 card_t67 h1 h2 g hg

end CFSG.LeanEval.Ore.LyR3
