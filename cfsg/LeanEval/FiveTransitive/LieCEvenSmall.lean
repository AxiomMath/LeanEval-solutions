module

public import LeanEval.FiveTransitive.LieCEvenOrb
public import LeanEval.FiveTransitive.LieCEvenArith
public import LeanEval.FiveTransitive.LieBCSp
public import LeanEval.FiveTransitive.LieBCCC
public import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofLieOrder

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Open

private lemma desc4'' (n : ℕ) (hn : 4 ≤ n) :
    n.descFactorial 4 = n * (n - 1) * ((n - 2) * (n - 3)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have e1 : k + 4 - 1 = k + 3 := by omega
  have e2 : k + 4 - 2 = k + 2 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  rw [e1, e2, e3]
  simp [Nat.descFactorial_succ]; ring

/-- **CC, first half.** If a nonidentity element of the socle `N` has at most `c` conjugates in `N`, then
`(n-2)(n-3) ≤ c`, `n = |X|`. -/
theorem SocleSetup.sq_le_of_class {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N) (c : ℕ) (g : N) (hg1 : g ≠ 1)
    (hgc : Nat.card {h : N // IsConj g h} ≤ c) :
    (Fintype.card X - 2) * (Fintype.card X - 3) ≤ c := by
  classical
  have hn : 81 ≤ Fintype.card X := h.card_ge
  have hgP : ((g : P) : Perm X) ≠ 1 := by
    intro h1
    apply hg1
    apply Subtype.ext; apply Subtype.ext; simpa using h1
  have hsupp := FiveTransitive.HighDegreeManningSupport.degree_le_two_mul_support P
    (by omega) h.five h.notAlt (g := ((g : P) : Perm X)) (g : P).2 hgP
  have hmoved : (Finset.univ.filter fun x : X => g • x ≠ x).card =
      ((g : P) : Perm X).support.card := by
    congr 1
  have hm5 : 5 ≤ (Finset.univ.filter fun x : X => g • x ≠ x).card := by
    rw [hmoved]; omega
  have hCC := descFactorial_four_le_card_conj h.four g hm5
  have hmle : (Finset.univ.filter fun x : X => g • x ≠ x).card ≤ Fintype.card X :=
    (Finset.card_filter_le _ _).trans (by simp)
  set n := Fintype.card X with hnn
  set c' := Nat.card {h : N // IsConj g h} with hc
  have h4 : n.descFactorial 4 ≤ c' * (n * (n - 1)) :=
    hCC.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hmle (by omega)))
  have hdesc : n.descFactorial 4 = n * (n - 1) * ((n - 2) * (n - 3)) := desc4'' n (by omega)
  have hpos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hcn : (n - 2) * (n - 3) ≤ c' := by
    rw [hdesc] at h4
    have : n * (n - 1) * ((n - 2) * (n - 3)) ≤ n * (n - 1) * c' := by linarith
    exact Nat.le_of_mul_le_mul_left this hpos
  omega

/-- **Node LIE, `PSp(2n, 2^f)` for `n = 2, 3`** (direct contradiction in the socle setup).  Uses the
`SL₂(q^n) ≤ Sp(2n,q)` orbit bound `q^n ≤ |X|`, the transvection class bound `|X| ≤ q^n + 2`, and the
divisibility `(|X|)_4 ∣ |N|` (4-transitivity of the socle). -/
theorem SocleSetup.not_psp_even_small {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N) {n f : ℕ}
    (hmodel : StatedClassicalModel N .PSp n 2 f) (hn : n = 2 ∨ n = 3) : False := by
  classical
  have hmodel' := hmodel
  obtain ⟨hadm, K, _, hfin, hK, ⟨e⟩⟩ := hmodel'
  have hf : 1 ≤ f := hadm.2.1
  have hn1 : 1 ≤ n := by omega
  have hm81 := h.card_ge
  set m := Fintype.card X with hm
  set q := 2 ^ f with hq
  -- lower bound
  let ρ : N →* Perm X := P.subtype.comp N.subtype
  have hρ : Function.Injective ρ := fun a b hab =>
    Subtype.ext (Subtype.ext (by simpa [ρ] using hab))
  have hlow : q ^ n ≤ m := by
    have := DX.psp_card_ge hmodel ρ hρ
    rwa [Nat.card_eq_fintype_card] at this
  -- upper bound from the class of a transvection
  obtain ⟨g0, hg0, hc0⟩ := SpClass.psp_class (K := K) (n := n) hn1
  have hcls : Nat.card {h' : N // IsConj (e.symm g0) h'} ≤ q ^ (2 * n) := by
    rw [card_conj_equiv', ← hK]; exact hc0
  have hsq := h.sq_le_of_class (q ^ (2 * n)) (e.symm g0) (fun h1 => hg0 (by simpa using h1)) hcls
  have hq2 : 2 ≤ q := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hf
  have hQpos : 0 < q ^ n := by positivity
  have hup : m ≤ q ^ n + 2 := by
    by_contra hcon
    push Not at hcon
    have h1 : (q ^ n + 1) * q ^ n ≤ (m - 2) * (m - 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : q ^ (2 * n) = q ^ n * q ^ n := by rw [two_mul, pow_add]
    nlinarith
  -- divisibility
  have hdN : m.descFactorial 4 ∣ Nat.card N :=
    CFSG.FiveTransitive.descFactorial_dvd_card_of_isMultiplyPretransitive N X 4 (by omega) h.four
  have hcl : StatedLieTag.PSp ∈ CFSG.Blueprint.classicalTags := by decide
  obtain ⟨-, hmul, -⟩ := CFSG.ComponentClassification.CatLeafProof.lieOrderFormulasInput N .PSp n 2 f
    hmodel.1 (Or.inl ⟨hcl, hmodel⟩)
  have hdnum : m.descFactorial 4 ∣ CFSG.ComponentClassification.CatLeaf.lieOrderNumerator .PSp n (2 ^ f) :=
    hdN.trans (Dvd.intro _ hmul)
  simp only [CFSG.ComponentClassification.CatLeaf.lieOrderNumerator] at hdnum
  rcases hn with rfl | rfl
  · rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.prod_pair (by norm_num)] at hdnum
    have hQ : 28 ≤ q ^ 2 := by omega
    refine DX.arith_sp2 (q ^ 2) m hQ hlow hup ?_
    have key : q ^ (2 ^ 2) * ((q ^ (2 * 1) - 1) * (q ^ (2 * 2) - 1)) =
        (q ^ 2) ^ 2 * ((q ^ 2 - 1) * ((q ^ 2) ^ 2 - 1)) := by
      norm_num [← pow_mul]
    rw [← key]; exact hdnum
  · rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide, Finset.prod_insert (by decide),
      Finset.prod_pair (by norm_num)] at hdnum
    have hq8 : 8 ≤ q := by
      by_contra hlt
      push Not at hlt
      have hf2 : f ≤ 2 := by
        by_contra hf3
        push Not at hf3
        have : 2 ^ 3 ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf3
        omega
      have hq4 : q ≤ 4 := by
        have : 2 ^ f ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hf2
        omega
      have : q ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left hq4 3
      omega
    refine DX.arith_sp3 q m hq8 hlow hup ?_
    have key : q ^ (3 ^ 2) * ((q ^ (2 * 1) - 1) * ((q ^ (2 * 2) - 1) * (q ^ (2 * 3) - 1))) =
        q ^ 9 * ((q ^ 2 - 1) * ((q ^ 4 - 1) * (q ^ 6 - 1))) := by
      norm_num
    rw [← key]; exact hdnum

/-- **Node LIE, `PSp(2n, 2^f)`, all `n ≥ 2`** (the characteristic-`2` branch of `SocleSetup.not_psp`):
`n ≥ 4` by the index bound `psp_index_lower_even_ge4` (restriction to `Ω⁺(2n,q)`) and CC;
`n = 2, 3` by `SocleSetup.not_psp_even_small`. -/
theorem SocleSetup.not_psp_even {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N) {n f : ℕ}
    (hmodel : StatedClassicalModel N .PSp n 2 f) : False := by
  have hn : 2 ≤ n := hmodel.1.2.2.1
  by_cases hsmall : n = 2 ∨ n = 3
  · exact h.not_psp_even_small hmodel hsmall
  have hn4 : 4 ≤ n := by omega
  have hmodel' := hmodel
  obtain ⟨hadm, K, _, hfin, hK, ⟨e⟩⟩ := hmodel'
  obtain ⟨g0, hg0, hc0⟩ := SpClass.psp_class (K := K) (n := n) (by omega)
  have hQ : 0 < (2 ^ f) ^ n := by positivity
  refine h.false_of_class_index ((2 ^ f) ^ (2 * n)) ((2 ^ f) ^ n + 3) (e.symm g0)
    (fun h1 => hg0 (by simpa using h1)) ?_
    (fun H hH => DX.psp_index_lower_even_ge4 hmodel hn4 H hH) ?_
  · rw [card_conj_equiv', ← hK]; exact hc0
  · have : (2 ^ f) ^ (2 * n) = (2 ^ f) ^ n * (2 ^ f) ^ n := by rw [two_mul, pow_add]
    rw [this]
    have e1 : (2 ^ f) ^ n + 3 - 2 = (2 ^ f) ^ n + 1 := by omega
    have e2 : (2 ^ f) ^ n + 3 - 3 = (2 ^ f) ^ n := by omega
    rw [e1, e2]
    nlinarith

end CFSG.Applications.LeanEval.FiveTransitive
