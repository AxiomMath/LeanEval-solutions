module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.GroupTheory.Index
public import CFSG.ThirdParty.OddOrder.Isaacs.PermutationGroups.TransvectionGeneration

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.SL2

open Matrix MulAction

variable {K : Type} [Field K]

/-- Upper unitriangular `t₁₂(c)`. -/
@[expose] def tU (c : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![1, c; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Lower unitriangular `t₂₁(c)`. -/
@[expose] def tL (c : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![1, 0; c, 1], by simp [Matrix.det_fin_two]⟩

/-- `diag(μ, μ⁻¹)`. -/
@[expose] def dA (μ : Kˣ) : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![(μ : K), 0; 0, ((μ⁻¹ : Kˣ) : K)], by simp [Matrix.det_fin_two]⟩

theorem tU_add (a b : K) : tU (a + b) = tU a * tU b := by
  apply Subtype.ext
  change _ = (!![1, a; 0, 1] * !![1, b; 0, 1] : Matrix (Fin 2) (Fin 2) K)
  simp [tU, Matrix.mul_fin_two, add_comm]

theorem tU_zero : tU (0 : K) = 1 := by
  apply Subtype.ext
  simp [tU, Matrix.one_fin_two]

theorem dA_mul_tU (μ : Kˣ) (c : K) : dA μ * tU c = tU ((μ : K) ^ 2 * c) * dA μ := by
  apply Subtype.ext
  change (!![(μ : K), 0; 0, ((μ⁻¹ : Kˣ) : K)] * !![1, c; 0, 1] : Matrix (Fin 2) (Fin 2) K) =
    !![1, (μ : K) ^ 2 * c; 0, 1] * !![(μ : K), 0; 0, ((μ⁻¹ : Kˣ) : K)]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  have hμ : (μ : K) ≠ 0 := Units.ne_zero μ
  fin_cases i <;> fin_cases j <;> simp [pow_two, mul_assoc] <;> field_simp

/-- `tU` as a homomorphism from the additive group. -/
@[expose] def tUhom (K : Type) [Field K] : Multiplicative K →* Matrix.SpecialLinearGroup (Fin 2) K where
  toFun c := tU (Multiplicative.toAdd c)
  map_one' := tU_zero
  map_mul' a b := tU_add _ _

section Burn

variable [Fintype K] [DecidableEq K] {X : Type} [Fintype X] [DecidableEq X]
  [MulAction (Matrix.SpecialLinearGroup (Fin 2) K) X]

/-- The set of points fixed by `tU c`. -/
def fixU (K : Type) [Field K] (X : Type) [Fintype X] [DecidableEq X]
    [MulAction (Matrix.SpecialLinearGroup (Fin 2) K) X] (c : K) : Finset X :=
  Finset.univ.filter fun x => tU c • x = x

theorem card_fixU_sq (μ : Kˣ) (c : K) : (fixU K X ((μ : K) ^ 2 * c)).card = (fixU K X c).card := by
  have key : ∀ (μ : Kˣ) (c : K), (fixU K X c).card ≤ (fixU K X ((μ : K) ^ 2 * c)).card := by
    intro μ c
    apply Finset.card_le_card_of_injOn (fun x => dA μ • x)
    · intro x hx
      simp only [fixU, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      rw [← mul_smul, ← dA_mul_tU, mul_smul, hx]
    · intro x _ y _ h
      exact (MulAction.injective (dA μ)) h
  apply le_antisymm
  · have := key μ⁻¹ ((μ : K) ^ 2 * c)
    have e : (((μ⁻¹ : Kˣ) : K)) ^ 2 * ((μ : K) ^ 2 * c) = c := by
      have hμ : (μ : K) ≠ 0 := Units.ne_zero μ
      simp only [Units.val_inv_eq_inv_val]
      field_simp
    rw [e] at this
    exact this
  · exact key μ c

theorem burnside_fixU [Nonempty X] : ∃ o : ℕ, 1 ≤ o ∧ ∑ c : K, (fixU K X c).card = o * Fintype.card K := by
  classical
  letI : MulAction (Multiplicative K) X := MulAction.compHom X (tUhom K)
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Multiplicative K) X
  refine ⟨Fintype.card (Quotient (orbitRel (Multiplicative K) X)), ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr (Nonempty.map (Quotient.mk (orbitRel (Multiplicative K) X)) (inferInstance : Nonempty X))
  · have e : ∀ g : Multiplicative K, Fintype.card (fixedBy X g) = (fixU K X (Multiplicative.toAdd g)).card := by
      intro g
      rw [Fintype.card_subtype]
      rfl
    simp only [e] at h
    rw [Fintype.card_multiplicative] at h
    rw [← h]
    exact (Fintype.sum_equiv Multiplicative.toAdd _ _ (fun g => rfl)).symm

theorem fixU_zero : fixU K X 0 = Finset.univ := by
  ext x; simp [fixU, tU_zero]

theorem tU_fix_of_small [Nonempty X] (hodd : (2 : K) ≠ 0)
    (ht : 2 * Fintype.card X ≤ Fintype.card K) : ∀ (c : K) (x : X), tU c • x = x := by
  classical
  have hchar : ringChar K ≠ 2 := by
    intro h
    apply hodd
    have : (2 : K) = ((2 : ℕ) : K) := by norm_num
    rw [this, ← h]; simp
  set t := Fintype.card X with htdef
  set q := Fintype.card K with hqdef
  obtain ⟨o, ho1, hsum⟩ := burnside_fixU (K := K) (X := X)
  set f : K → ℕ := fun c => (fixU K X c).card with hf
  have hft : ∀ c, f c ≤ t := fun c => Finset.card_le_univ _
  have hf0 : f 0 = t := by simp [hf, fixU_zero, htdef]
  have hfsq : ∀ (μ : Kˣ) (c : K), f ((μ : K) ^ 2 * c) = f c := fun μ c => card_fixU_sq μ c
  -- the quadratic character
  set χ := quadraticChar K with hχ
  have hqodd : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
  have hsum0 : ∑ a : K, χ a = 0 := quadraticChar_sum_zero hchar
  -- classes
  have hdich : ∀ c : K, c ≠ 0 → χ c = 1 ∨ χ c = -1 := fun c hc => quadraticChar_dichotomy hc
  have hsq1 : ∀ c : K, c ≠ 0 → χ c = 1 → ∃ μ : Kˣ, c = (μ : K) ^ 2 := by
    intro c hc h1
    obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare hc).mp h1
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hc hr
    exact ⟨Units.mk0 r hr0, by simp [hr, sq]⟩
  have hq3 : 3 ≤ q := by
    have := Fintype.one_lt_card (α := K)
    omega
  have hχ0 : χ 0 = 0 := MulChar.map_zero χ
  -- values of the character
  have hχvals : ∀ a : K, χ a = (if χ a = 1 then 1 else 0) - (if χ a = -1 then 1 else 0) := by
    intro a
    by_cases ha : a = 0
    · rw [ha, hχ0]; simp
    · rcases hdich a ha with h | h <;> simp [h]
  set P : Finset K := Finset.univ.filter fun a => χ a = 1 with hP
  set M : Finset K := Finset.univ.filter fun a => χ a = -1 with hM
  have hPM : (P.card : ℤ) - M.card = 0 := by
    have h1 : ∑ a : K, χ a = (P.card : ℤ) - M.card := by
      rw [Finset.sum_congr rfl (fun a _ => hχvals a), Finset.sum_sub_distrib]
      simp [hP, hM, Finset.sum_boole]
    rw [← h1]; exact hsum0
  have hPMcard : P.card + M.card + 1 = q := by
    have hdisj : Disjoint P M := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [hP, hM, Finset.mem_filter] at ha hb
      rw [ha.2] at hb; norm_num at hb
    have hunion : P ∪ M = Finset.univ.erase 0 := by
      ext a
      simp only [hP, hM, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      constructor
      · rintro (h | h) <;> (refine ⟨?_, trivial⟩; rintro rfl; rw [hχ0] at h; norm_num at h)
      · rintro ⟨ha, -⟩
        exact hdich a ha
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ _)] at this
    rw [Finset.card_univ] at this
    have hq1 : 1 ≤ q := by omega
    omega
  obtain ⟨m, hm⟩ : ∃ m, P.card = m ∧ M.card = m := ⟨P.card, rfl, by omega⟩
  have hq2m : q = 2 * m + 1 := by omega
  have hMne : M.Nonempty := by
    rw [← Finset.card_pos, hm.2]; omega
  obtain ⟨ε, hεM⟩ := hMne
  have hε : χ ε = -1 := (Finset.mem_filter.mp hεM).2
  have hε0 : ε ≠ 0 := by rintro rfl; rw [hχ0] at hε; norm_num at hε
  have hsq2 : ∀ c : K, c ≠ 0 → χ c = -1 → ∃ μ : Kˣ, c = (μ : K) ^ 2 * ε := by
    intro c hc h1
    have hcε : c * ε ≠ 0 := mul_ne_zero hc hε0
    have hχcε : χ (c * ε) = 1 := by rw [map_mul, h1, hε]; norm_num
    obtain ⟨μ, hμ⟩ := hsq1 _ hcε hχcε
    refine ⟨μ * (Units.mk0 ε hε0)⁻¹, ?_⟩
    have hμ0 : (μ : K) ≠ 0 := Units.ne_zero μ
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
    linear_combination hμ
  have hfdec : ∀ a : K, f a = (if a = 0 then t else 0) + (if χ a = 1 then f 1 else 0) +
      (if χ a = -1 then f ε else 0) := by
    intro a
    by_cases ha : a = 0
    · subst ha; rw [hχ0]; simp [hf0]
    · rcases hdich a ha with h | h
      · obtain ⟨μ, hμ⟩ := hsq1 a ha h
        have : f a = f 1 := by rw [hμ]; simpa using hfsq μ 1
        simp [ha, h, this]
      · obtain ⟨μ, hμ⟩ := hsq2 a ha h
        have : f a = f ε := by rw [hμ]; exact hfsq μ ε
        have h' : ¬ ((-1 : ℤ) = 1) := by norm_num
        simp [ha, h, h', this]
  have hsum' : q * o = t + m * f 1 + m * f ε := by
    have h1 : ∑ a : K, f a = t + P.card * f 1 + M.card * f ε := by
      rw [Finset.sum_congr rfl (fun a _ => hfdec a), Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp [hP, hM, Finset.sum_ite, Finset.sum_const, Finset.filter_eq', Finset.filter_ne']
    rw [hsum, hm.1, hm.2] at h1
    rw [mul_comm]; exact h1
  obtain ⟨s1, hs1⟩ := Nat.exists_eq_add_of_le (hft 1)
  obtain ⟨s2, hs2⟩ := Nat.exists_eq_add_of_le (hft ε)
  have hkey : m * (s1 + s2) + q * o = q * t := by
    rw [hq2m] at hsum' ⊢
    nlinarith [hsum', hs1, hs2]
  have hdvd : q ∣ m * (s1 + s2) := by
    have h1 : q ∣ m * (s1 + s2) + q * o := by rw [hkey]; exact dvd_mul_right _ _
    exact (Nat.dvd_add_left (dvd_mul_right q o)).mp h1
  have hcop : Nat.Coprime q m := by
    rw [hq2m]
    have : Nat.Coprime (2 * m + 1) m := by
      simp [Nat.coprime_comm, Nat.Coprime]
    exact this
  have hdvd2 : q ∣ s1 + s2 := hcop.dvd_of_dvd_mul_left hdvd
  have hs12 : s1 + s2 < q := by
    have : 2 * t ≠ q := by omega
    omega
  have hs0 : s1 + s2 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hs12
  have hf1 : f 1 = t := by omega
  have hfε : f ε = t := by omega
  have hfall : ∀ c, f c = t := by
    intro c
    by_cases hc : c = 0
    · subst hc; exact hf0
    · rcases hdich c hc with h | h
      · obtain ⟨μ, hμ⟩ := hsq1 c hc h
        have : f c = f 1 := by rw [hμ]; simpa using hfsq μ 1
        rw [this, hf1]
      · obtain ⟨μ, hμ⟩ := hsq2 c hc h
        have : f c = f ε := by rw [hμ]; exact hfsq μ ε
        rw [this, hfε]
  intro c x
  have hcard : (fixU K X c).card = Fintype.card X := hfall c
  have hall : fixU K X c = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hx : x ∈ fixU K X c := by rw [hall]; exact Finset.mem_univ x
  simpa [fixU] using hx

theorem tU_fix_of_small_even [Nonempty X] (heven : ringChar K = 2)
    (ht : Fintype.card X < Fintype.card K) : ∀ (c : K) (x : X), tU c • x = x := by
  classical
  set t := Fintype.card X with htdef
  set q := Fintype.card K with hqdef
  obtain ⟨o, ho1, hsum⟩ := burnside_fixU (K := K) (X := X)
  set f : K → ℕ := fun c => (fixU K X c).card with hf
  have hft : ∀ c, f c ≤ t := fun c => Finset.card_le_univ _
  have hf0 : f 0 = t := by simp [hf, fixU_zero, htdef]
  have hfsq : ∀ (μ : Kˣ) (c : K), f ((μ : K) ^ 2 * c) = f c := fun μ c => card_fixU_sq μ c
  -- every nonzero `c` is `μ² · 1`
  have hconst : ∀ c : K, c ≠ 0 → f c = f 1 := by
    intro c hc
    obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two heven c
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hc hr
    have : c = ((Units.mk0 r hr0 : Kˣ) : K) ^ 2 * 1 := by simp [hr, sq]
    rw [this]; exact hfsq _ 1
  have hq1 : 2 ≤ q := Fintype.one_lt_card
  have hsumsplit : ∑ c : K, f c = t + (q - 1) * f 1 := by
    have h1 : ∑ c : K, f c = f 0 + ∑ c ∈ Finset.univ.erase 0, f c :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
    rw [h1, hf0, Finset.sum_congr rfl (fun c hc => hconst c (Finset.ne_of_mem_erase hc)),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul]
  obtain ⟨s1, hs1⟩ := Nat.exists_eq_add_of_le (hft 1)
  have hkey : (q - 1) * s1 + q * o = q * t := by
    have h2 : q * o = t + (q - 1) * f 1 := by rw [mul_comm, ← hsum]; exact hsumsplit
    obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [hq'] at h2 ⊢
    simp only [Nat.add_sub_cancel] at h2 ⊢
    nlinarith [h2, hs1]
  have hdvd : q ∣ (q - 1) * s1 := by
    have h1 : q ∣ (q - 1) * s1 + q * o := by rw [hkey]; exact dvd_mul_right _ _
    exact (Nat.dvd_add_left (dvd_mul_right q o)).mp h1
  have hcop : Nat.Coprime q (q - 1) := by
    obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [hq']; simp
  have hs : q ∣ s1 := hcop.dvd_of_dvd_mul_left hdvd
  have hs0 : s1 = 0 := Nat.eq_zero_of_dvd_of_lt hs (by omega)
  have hf1 : f 1 = t := by omega
  have hfall : ∀ c, f c = t := by
    intro c
    by_cases hc : c = 0
    · subst hc; exact hf0
    · rw [hconst c hc, hf1]
  intro c x
  have hcard : (fixU K X c).card = Fintype.card X := hfall c
  have hall : fixU K X c = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hx : x ∈ fixU K X c := by rw [hall]; exact Finset.mem_univ x
  simpa [fixU] using hx

end Burn

/-- The Weyl element. -/
@[expose] def wS : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

theorem wS_mul_tU (c : K) : wS * tU c = tL (-c) * wS := by
  apply Subtype.ext
  change (!![0, 1; -1, 0] * !![1, c; 0, 1] : Matrix (Fin 2) (Fin 2) K) =
    !![1, 0; -c, 1] * !![0, 1; -1, 0]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem closure_tU_tL : Subgroup.closure ({g | ∃ c : K, g = tU c} ∪ {g | ∃ c : K, g = tL c}) =
    (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K)) := by
  rw [eq_top_iff, ← CFSG.FiveTransitive.OddOrder.Isaacs.Ch08.closure_transvections_eq_top (n := Fin 2) (𝕜 := K)]
  apply Subgroup.closure_mono
  rintro t ⟨i, j, hij, c, ht⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · left; exact ⟨c, Subtype.ext (by rw [ht]; ext a b; fin_cases a <;> fin_cases b <;> simp [tU, Matrix.transvection])⟩
  · right; exact ⟨c, Subtype.ext (by rw [ht]; ext a b; fin_cases a <;> fin_cases b <;> simp [tL, Matrix.transvection])⟩
  · exact absurd rfl hij

/-- **Small index in `SL(2,K)`.** `K` finite of odd order `q`: every proper subgroup has index
`≥ (q+1)/2`, i.e. `q + 1 ≤ 2 · index`. -/
theorem sl2_index_ge [Fintype K] (hodd : (2 : K) ≠ 0) (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K))
    (hH : H ≠ ⊤) : Fintype.card K + 1 ≤ 2 * H.index := by
  classical
  by_contra hlt
  push Not at hlt
  haveI : Finite (Matrix.SpecialLinearGroup (Fin 2) K) := inferInstance
  haveI : Fintype (Matrix.SpecialLinearGroup (Fin 2) K ⧸ H) := Fintype.ofFinite _
  haveI : Nonempty (Matrix.SpecialLinearGroup (Fin 2) K ⧸ H) := ⟨((1 : Matrix.SpecialLinearGroup (Fin 2) K) : _)⟩
  have hX : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) K ⧸ H) = H.index := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  have hq : (Fintype.card K) % 2 = 1 := by
    have hchar : ringChar K ≠ 2 := by
      intro h
      apply hodd
      have : (2 : K) = ((2 : ℕ) : K) := by norm_num
      rw [this, ← h]; simp
    exact FiniteField.odd_card_of_char_ne_two hchar
  have hsmall : 2 * Fintype.card (Matrix.SpecialLinearGroup (Fin 2) K ⧸ H) ≤ Fintype.card K := by
    rw [hX]; omega
  have hU := tU_fix_of_small (K := K) (X := Matrix.SpecialLinearGroup (Fin 2) K ⧸ H) hodd hsmall
  have hcoreU : ∀ c : K, tU c ∈ H.normalCore := by
    intro c
    rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]
    ext x
    exact hU c x
  have hcoreL : ∀ c : K, tL c ∈ H.normalCore := by
    intro c
    have h := (inferInstance : H.normalCore.Normal).conj_mem _ (hcoreU (-c)) wS
    have e : wS * tU (-c) * wS⁻¹ = tL c := by
      rw [wS_mul_tU, mul_inv_cancel_right, neg_neg]
    rwa [e] at h
  have : H.normalCore = ⊤ := by
    rw [eq_top_iff, ← closure_tU_tL, Subgroup.closure_le]
    rintro g (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact hcoreU c
    · exact hcoreL c
  exact hH (eq_top_iff.mpr (this ▸ H.normalCore_le))

section CommAux

open scoped commutatorElement



theorem tU_inv (c : K) : (tU c)⁻¹ = tU (-c) := by
  rw [inv_eq_iff_mul_eq_one, ← tU_add]; simp [tU_zero]

theorem tL_add (a b : K) : tL (a + b) = tL a * tL b := by
  apply Subtype.ext
  change _ = (!![1, 0; a, 1] * !![1, 0; b, 1] : Matrix (Fin 2) (Fin 2) K)
  simp [tL, Matrix.mul_fin_two, add_comm]

theorem tL_zero : tL (0 : K) = 1 := by
  apply Subtype.ext
  simp [tL, Matrix.one_fin_two]

theorem tL_inv (c : K) : (tL c)⁻¹ = tL (-c) := by
  rw [inv_eq_iff_mul_eq_one, ← tL_add]; simp [tL_zero]

/-- If `d` inverts the root elements of the image of `Θ` and `d` and the image lie in `S`, then the
whole image lies in `⁅S,S⁆`. -/
theorem image_le_commutator {G : Type} [Group G] (hK : (2 : K) ≠ 0)
    (Θ : Matrix.SpecialLinearGroup (Fin 2) K →* G) (S : Subgroup G) (d : G) (hd : d ∈ S)
    (hΘ : ∀ γ, Θ γ ∈ S)
    (hU : ∀ c, d * Θ (tU c) * d⁻¹ = Θ (tU (-c))) (hL : ∀ c, d * Θ (tL c) * d⁻¹ = Θ (tL (-c))) :
    ∀ γ, Θ γ ∈ ⁅S, S⁆ := by
  have hU' : ∀ c, Θ (tU c) ∈ ⁅S, S⁆ := by
    intro c
    have : Θ (tU c) = ⁅d, Θ (tU (-(2 : K)⁻¹ * c))⁆ := by
      rw [commutatorElement_def, hU, ← map_inv, tU_inv, ← map_mul, ← tU_add]
      congr 2
      field_simp
      ring
    rw [this]
    exact Subgroup.commutator_mem_commutator hd (hΘ _)
  have hL' : ∀ c, Θ (tL c) ∈ ⁅S, S⁆ := by
    intro c
    have : Θ (tL c) = ⁅d, Θ (tL (-(2 : K)⁻¹ * c))⁆ := by
      rw [commutatorElement_def, hL, ← map_inv, tL_inv, ← map_mul, ← tL_add]
      congr 2
      field_simp
      ring
    rw [this]
    exact Subgroup.commutator_mem_commutator hd (hΘ _)
  intro γ
  have : (⁅S, S⁆.comap Θ) = ⊤ := by
    rw [eq_top_iff, ← closure_tU_tL, Subgroup.closure_le]
    rintro g (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact hU' c
    · exact hL' c
  have h2 : γ ∈ ⁅S, S⁆.comap Θ := by rw [this]; trivial
  exact h2


end CommAux

/-- **Small index in `SL(2,K)`, even characteristic.** Every proper subgroup has index `≥ q`. -/
theorem sl2_index_ge_even [Fintype K] (heven : ringChar K = 2)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K)) (hH : H ≠ ⊤) : Fintype.card K ≤ H.index := by
  classical
  by_contra hlt
  push Not at hlt
  haveI : Finite (Matrix.SpecialLinearGroup (Fin 2) K) := inferInstance
  haveI : Fintype (Matrix.SpecialLinearGroup (Fin 2) K ⧸ H) := Fintype.ofFinite _
  haveI : Nonempty (Matrix.SpecialLinearGroup (Fin 2) K ⧸ H) := ⟨((1 : Matrix.SpecialLinearGroup (Fin 2) K) : _)⟩
  have hX : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) K ⧸ H) = H.index := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  have hsmall : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) K ⧸ H) < Fintype.card K := by
    rw [hX]; exact hlt
  have hU := tU_fix_of_small_even (K := K) (X := Matrix.SpecialLinearGroup (Fin 2) K ⧸ H) heven hsmall
  have hcoreU : ∀ c : K, tU c ∈ H.normalCore := by
    intro c
    rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]
    ext x
    exact hU c x
  have hcoreL : ∀ c : K, tL c ∈ H.normalCore := by
    intro c
    have h := (inferInstance : H.normalCore.Normal).conj_mem _ (hcoreU (-c)) wS
    have e : wS * tU (-c) * wS⁻¹ = tL c := by
      rw [wS_mul_tU, mul_inv_cancel_right, neg_neg]
    rwa [e] at h
  have : H.normalCore = ⊤ := by
    rw [eq_top_iff, ← closure_tU_tL, Subgroup.closure_le]
    rintro g (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact hcoreU c
    · exact hcoreL c
  exact hH (eq_top_iff.mpr (this ▸ H.normalCore_le))

/-- A homomorphism from `SL₂` with root elements in `S` has image in `S`. -/
theorem image_mem_of_gens {G : Type} [Group G] (Θ : Matrix.SpecialLinearGroup (Fin 2) K →* G)
    (S : Subgroup G) (hU : ∀ c, Θ (tU c) ∈ S) (hL : ∀ c, Θ (tL c) ∈ S)
    (γ : Matrix.SpecialLinearGroup (Fin 2) K) : Θ γ ∈ S := by
  have : S.comap Θ = ⊤ := by
    rw [eq_top_iff, ← closure_tU_tL, Subgroup.closure_le]
    rintro g (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact hU c
    · exact hL c
  have h2 : γ ∈ S.comap Θ := by rw [this]; trivial
  exact h2

end CFSG.Applications.LeanEval.FiveTransitive.SL2
