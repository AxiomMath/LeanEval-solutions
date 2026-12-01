module

public import LeanEval.Ore.Sporadic.Local.Assemble
public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Sylow

/-!
# A7: every 2-element of the Baby Monster is a commutator, from the named per-class inputs

`B2Inputs`: a Co2-side cover of the `2`-elements by representatives `rep i`, and for each `i` a signed word
`c i` in the generators `gH` of `xdataB'` whose image under `θ` is conjugate to `rep i` and such that
`c i · E ⊆ commutatorSet B` (the per-class A5/A6 certificates).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.LeanEval.Ore.Sporadic.Local.XCalc
  CFSG.LeanEval.Ore.Sporadic.Local

/-- the image in `Co2` of a letter `(k, b)` (`b = true` meaning the inverse of `gH k`) -/
@[expose] noncomputable def letterCo2 (x : Fin 2 × Bool) : NativeSporadic.Co2 :=
  if x.2 then (evalWord (wordCo2 x.1))⁻¹ else evalWord (wordCo2 x.1)

/-- the image in `Co2` of a signed word in `gH` -/
@[expose] noncomputable def evalSWCo2 (w : SW 2) : NativeSporadic.Co2 := (w.map letterCo2).prod

theorem letter_mem (x : Fin 2 × Bool) : xdataB'.letter x ∈ CFSG.Monster.B.KB := by
  unfold XData.letter
  split_ifs
  · exact CFSG.Monster.B.KB.inv_mem (gH_mem x.1)
  · exact gH_mem x.1

theorem eval_mem (w : SW 2) : xdataB'.eval w ∈ CFSG.Monster.B.KB := by
  induction w with
  | nil => exact CFSG.Monster.B.KB.one_mem
  | cons x w ih =>
    simp only [XData.eval, List.map_cons, List.prod_cons] at ih ⊢
    exact CFSG.Monster.B.KB.mul_mem (letter_mem x) ih

theorem theta_letter (x : Fin 2 × Bool) :
    theta ⟨xdataB'.letter x, letter_mem x⟩ = letterCo2 x := by
  have h1 := theta_gH x.1
  have key : (⟨xdataB'.letter x, letter_mem x⟩ : CFSG.Monster.B.KB) =
      if x.2 then (⟨xdataB'.gH x.1, gH_mem x.1⟩ : CFSG.Monster.B.KB)⁻¹
      else ⟨xdataB'.gH x.1, gH_mem x.1⟩ := by
    apply Subtype.ext
    unfold XData.letter
    split_ifs <;> simp
  rw [key]
  unfold letterCo2
  by_cases hb : x.2 = true
  · simp only [hb, if_true]
    rw [map_inv, h1]
  · simp only [hb, if_false]
    exact h1

theorem theta_eval (w : SW 2) :
    theta ⟨xdataB'.eval w, eval_mem w⟩ = evalSWCo2 w := by
  induction w with
  | nil => exact map_one _
  | cons x w ih =>
    have : (⟨xdataB'.eval (x :: w), eval_mem (x :: w)⟩ : CFSG.Monster.B.KB) =
        ⟨xdataB'.letter x, letter_mem x⟩ * ⟨xdataB'.eval w, eval_mem w⟩ := rfl
    rw [this, map_mul, theta_letter, ih]
    simp [evalSWCo2]

/-- the named inputs of the `2`-element assembly -/
structure B2Inputs where
  ι : Type
  rep : ι → NativeSporadic.Co2
  hcover : ∀ y : NativeSporadic.Co2, (∃ N : ℕ, y ^ (2 ^ N) = 1) → ∃ i, IsConj (rep i) y
  c : ι → SW 2
  hconj : ∀ i, ∃ h : xdataB'.eval (c i) ∈ CFSG.Monster.B.KB, IsConj (theta ⟨_, h⟩) (rep i)
  hcls : ∀ i, ∀ v ∈ xdataB'.E, xdataB'.eval (c i) * v ∈ commutatorSet (NativeSporadic.B)

/-- **A7.** Every 2-element of `B` is a commutator, given the per-class inputs. -/
theorem two_elements_commutators (I : B2Inputs) :
    ∀ g : NativeSporadic.B, (∃ N : ℕ, g ^ (2 ^ N) = 1) → g ∈ commutatorSet (NativeSporadic.B) := by
  refine pelem_mem_commutatorSet 2 CFSG.Monster.B.KB xdataB'.E E_le_H theta
    theta_surjective theta_eq_one
    (fun i => ⟨xdataB'.eval (I.c i), eval_mem (I.c i)⟩) (fun i v hv => I.hcls i v hv) ?_ ?_
  · intro h ⟨N, hN⟩
    have h2 : (theta h) ^ (2 ^ N) = 1 := by rw [← map_pow, hN, map_one]
    obtain ⟨i, hi⟩ := I.hcover _ ⟨N, h2⟩
    refine ⟨i, ?_⟩
    obtain ⟨hm, hc⟩ := I.hconj i
    exact hc.trans hi
  · intro g ⟨N, hN⟩
    obtain ⟨t, ht⟩ := two_element_conj g N hN
    exact ⟨t, Pb_le_KB ht⟩

/-- the same, in the native carrier -/
theorem two_elements_commutators_carrier (I : B2Inputs) :
    ∀ g : Carrier .B, (∃ N : ℕ, g ^ (2 ^ N) = 1) → g ∈ commutatorSet (Carrier .B) :=
  two_elements_commutators I

/-- the Co2 side: representatives of all classes, their orders, and the cover -/
structure Co2Inputs where
  rep : Fin 60 → NativeSporadic.Co2
  ord : Fin 60 → ℕ
  cover : ∀ g : NativeSporadic.Co2, ∃ i, IsConj (rep i) g
  order : ∀ i, orderOf (rep i) = ord i

/-- the classes of 2-power order -/
abbrev Co2Inputs.TwoCls (C : Co2Inputs) : Type := {i : Fin 60 // ∃ k : ℕ, C.ord i = 2 ^ k}

theorem Co2Inputs.cover_two (C : Co2Inputs) (y : NativeSporadic.Co2) (hy : ∃ N : ℕ, y ^ (2 ^ N) = 1) :
    ∃ i : C.TwoCls, IsConj (C.rep i) y := by
  obtain ⟨N, hN⟩ := hy
  obtain ⟨i, hi⟩ := C.cover y
  have h1 : orderOf y ∣ 2 ^ N := orderOf_dvd_of_pow_eq_one hN
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  refine ⟨⟨i, k, ?_⟩, hi⟩
  obtain ⟨c, hc⟩ := isConj_iff.1 hi
  rw [← C.order i, ← hk, ← hc]
  exact (MulEquiv.orderOf_eq (MulAut.conj c) (C.rep i)).symm

theorem evalWord_eq_of_wordL {L L' : List ℕ} (h : wordL L = wordL L') : evalWord L = evalWord L' := by
  apply eps_injective
  apply Units.ext
  rw [coe_eps_eval, coe_eps_eval, h]

/-- **A7 with the Co2 class data.** -/
theorem B_two_elements (C : Co2Inputs) (x y : C.TwoCls → SW 2)
    (hconj : ∀ i, ∃ h : xdataB'.eval (XData.wordC (x i) (y i)) ∈ CFSG.Monster.B.KB,
      IsConj (theta ⟨_, h⟩) (C.rep i))
    (hcls : ∀ i, ∀ v ∈ xdataB'.E, xdataB'.eval (XData.wordC (x i) (y i)) * v ∈
      commutatorSet NativeSporadic.B) :
    ∀ g : Carrier .B, (∃ N : ℕ, g ^ (2 ^ N) = 1) → g ∈ commutatorSet (Carrier .B) :=
  two_elements_commutators
    { ι := C.TwoCls
      rep := fun i => C.rep i
      hcover := fun y hy => C.cover_two y hy
      c := fun i => XData.wordC (x i) (y i)
      hconj := hconj
      hcls := hcls }

end CFSG.LeanEval.Ore.Sporadic.Local.BA
