module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinSignOdd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinSignGen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabPlus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabMinus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinPlusEven
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinPlusOdd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinMinusOdd

/-!
# Spin exactness, plus and minus (node `om_lf_spinsign_pm`)

The part `{1, N}` of the centre is covered by the twin long-root `SL₂`'s; the remaining part of the
centre (`ω`, `ℤ/4`) is the separate sub-leaf `spin_sign_plus_gap`/`spin_sign_minus_gap`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.LieType.Universal.Spin CFSG.LieType.Universal.Spin.Twisted CFSG.LieType.Steinberg
open scoped MatrixGroups
open CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed

theorem spin_sign_plus_N : ∃ K₀ L₀ : ℕ, ∀ (n : ℕ) (hn : 5 ≤ n), ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K →
    ∀ γ : Fin L₀ → MulAut (spinGroup (quadPlus n K)), ∃ a : Fin L₀ → spinGroup (quadPlus n K),
      ∀ z ∈ Subgroup.center (spinGroup (quadPlus n K)),
        (z = 1 ∨ z = CliffordAlgebra.spinGroup.negOne _ (quadPlus_ne_zero (by omega : 3 ≤ n))) →
        ∃ y : Fin L₀ → spinGroup (quadPlus n K),
        z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨K₁, M, hM⟩ := NikolovSegal.Quasisimple.LargeField.A1.sl2_autCover
  refine ⟨max K₁ 3, 2 * M, fun n hn K _ _ hK γ => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 4 ≤ m := by omega
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK4 : 4 ≤ Nat.card K := by have := le_max_right K₁ 3; omega
  haveI : NeZero (m + 1) := ⟨by omega⟩
  haveI : Finite (spinGroup (quadPlus (m + 1) K)) :=
    finite_spinGroup_of_ker _ coe_ker_spinMatrix_quadPlus
  choose c hc using fun i : Fin (2 * M) => spinStab_plus m hm hK4 (γ i)
  have hn0 : (⟨0, by omega⟩ : Fin (m + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hQ0 : quadPlus (m + 1) K ≠ 0 := quadPlus_ne_zero (by omega)
  obtain ⟨a, ha⟩ := sign_two_blocks (hM K hK1)
    (fun k => (plusFrame (m + 1) K (by omega)).longSL2 hn0 true (k.val == 0))
    (fun k => CFSG.LieType.Steinberg.SpinFrame.longSL2_injective _ hn0 true (k.val == 0)) γ c
    (fun i k x => hc i ⟨0, by omega⟩ ⟨1, by omega⟩ (by show 0 < m; omega) (by show 1 < m; omega) hn0 true (k.val == 0) x)
    {z | z ∈ Subgroup.center (spinGroup (quadPlus (m + 1) K)) ∧
      (z = 1 ∨ z = CliffordAlgebra.spinGroup.negOne _ hQ0)} (by
      rintro z ⟨-, hz | hz⟩
      · exact ⟨fun _ => 1, fun k => one_mem _, by rw [hz]; simp [prodFin]⟩
      · refine ⟨![(plusFrame (m + 1) K (by omega)).longSL2 hn0 true true (-1),
          (plusFrame (m + 1) K (by omega)).longSL2 hn0 true false (-1)], fun k => ?_, ?_⟩
        · fin_cases k
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        · have := CFSG.ClassicalInvolution.RouteD.TWU.longSL2_neg_one_mul_twin hQ0
            (plusFrame (m + 1) K (by omega)) hn0 true true
          rw [hz]
          simpa [prodFin, List.ofFn_succ] using this.symm)
  exact ⟨a, fun z hz hz' => ha z ⟨hz, hz'⟩⟩

theorem spin_sign_minus_N : ∃ K₀ L₀ : ℕ, ∀ (n : ℕ), 4 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (b c : K) (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0),
    ∀ γ : Fin L₀ → MulAut (spinGroup (quadMinus n K b c)),
      ∃ a : Fin L₀ → spinGroup (quadMinus n K b c),
      ∀ z ∈ Subgroup.center (spinGroup (quadMinus n K b c)),
        (z = 1 ∨ z = CliffordAlgebra.spinGroup.negOne _
          (nondegenerate_quadMinus_of_finite n K hirr).ne_zero) →
        ∃ y : Fin L₀ → spinGroup (quadMinus n K b c),
        z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨K₁, M, hM⟩ := NikolovSegal.Quasisimple.LargeField.A1.sl2_autCover
  refine ⟨max K₁ 3, 2 * M, fun n hn K _ _ hK b c hirr γ => ?_⟩
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK4 : 4 ≤ Nat.card K := by have := le_max_right K₁ 3; omega
  haveI : Finite (spinGroup (quadMinus n K b c)) :=
    finite_spinGroup_of_ker _ (coe_ker_spinMatrix_quadMinus hirr)
  choose cc hc using fun i : Fin (2 * M) => spinStab_minus n hn b c hirr hK4 (γ i)
  have hn0 : (⟨0, by omega⟩ : Fin (n - 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hQ0 : quadMinus n K b c ≠ 0 := (nondegenerate_quadMinus_of_finite n K hirr).ne_zero
  obtain ⟨a, ha⟩ := sign_two_blocks (hM K hK1)
    (fun k => (minusFrame n b c).toHypFrame.longSL2 hn0 true (k.val == 0))
    (fun k => CFSG.LieType.Steinberg.SpinFrame.longSL2_injective _ hn0 true (k.val == 0)) γ cc
    (fun i k x => hc i ⟨0, by omega⟩ ⟨1, by omega⟩ hn0 true (k.val == 0) x)
    {z | z ∈ Subgroup.center (spinGroup (quadMinus n K b c)) ∧
      (z = 1 ∨ z = CliffordAlgebra.spinGroup.negOne _ hQ0)} (by
      rintro z ⟨-, hz | hz⟩
      · exact ⟨fun _ => 1, fun k => one_mem _, by rw [hz]; simp [prodFin]⟩
      · refine ⟨![(minusFrame n b c).toHypFrame.longSL2 hn0 true true (-1),
          (minusFrame n b c).toHypFrame.longSL2 hn0 true false (-1)], fun k => ?_, ?_⟩
        · fin_cases k
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        · have := CFSG.ClassicalInvolution.RouteD.TWU.longSL2_neg_one_mul_twin hQ0
            (minusFrame n b c).toHypFrame hn0 true true
          rw [hz]
          simpa [prodFin, List.ofFn_succ] using this.symm)
  exact ⟨a, fun z hz hz' => ha z ⟨hz, hz'⟩⟩

theorem spin_sign_plus_gap : ∃ K₀ L₁ : ℕ, ∀ (n : ℕ) (hn : 5 ≤ n), ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K →
    ∀ γ : Fin L₁ → MulAut (spinGroup (quadPlus n K)), ∃ a : Fin L₁ → spinGroup (quadPlus n K),
      ∀ z ∈ Subgroup.center (spinGroup (quadPlus n K)),
        z ≠ 1 → z ≠ CliffordAlgebra.spinGroup.negOne _ (quadPlus_ne_zero (by omega : 3 ≤ n)) →
        ∃ y : Fin L₁ → spinGroup (quadPlus n K),
        z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨K₁, L₁, h1⟩ := spin_sign_plus_gap_even
  obtain ⟨K₂, L₂, h2⟩ := spin_sign_plus_gap_odd
  refine ⟨max K₁ K₂, L₁ + L₂, fun n hn K _ _ hK γ => ?_⟩
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK2 : K₂ < Nat.card K := lt_of_le_of_lt (le_max_right _ _) hK
  obtain ⟨a, ha⟩ := sign_combine
    {z | Even n ∧ z ∈ Subgroup.center (spinGroup (quadPlus n K)) ∧ z ≠ 1 ∧
      z ≠ CliffordAlgebra.spinGroup.negOne _ (quadPlus_ne_zero (by omega : 3 ≤ n))}
    {z | Odd n ∧ z ∈ Subgroup.center (spinGroup (quadPlus n K)) ∧ z ≠ 1 ∧
      z ≠ CliffordAlgebra.spinGroup.negOne _ (quadPlus_ne_zero (by omega : 3 ≤ n))}
    (fun γ' => by
      by_cases he : Even n
      · obtain ⟨r, hr⟩ := he
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨a, ha⟩ := h1 m r (by omega) (by omega) K hK1 γ'
        exact ⟨a, fun z hz => ha z hz.2.1 hz.2.2.1 hz.2.2.2⟩
      · exact ⟨fun _ => 1, fun z hz => absurd hz.1 he⟩)
    (fun γ' => by
      by_cases ho : Odd n
      · obtain ⟨a, ha⟩ := h2 n hn ho K hK2 γ'
        exact ⟨a, fun z hz => ha z hz.2.1 hz.2.2.1 hz.2.2.2⟩
      · exact ⟨fun _ => 1, fun z hz => absurd hz.1 ho⟩) γ
  refine ⟨a, fun z hz hz1 hzN => ha z ?_⟩
  rcases Nat.even_or_odd n with he | ho
  · exact Or.inl ⟨he, hz, hz1, hzN⟩
  · exact Or.inr ⟨ho, hz, hz1, hzN⟩

theorem spin_sign_plus' : ∃ K₀ L₀ : ℕ, ∀ (n : ℕ), 5 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K →
    ∀ γ : Fin L₀ → MulAut (spinGroup (quadPlus n K)), ∃ a : Fin L₀ → spinGroup (quadPlus n K),
      ∀ z ∈ Subgroup.center (spinGroup (quadPlus n K)), ∃ y : Fin L₀ → spinGroup (quadPlus n K),
        z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨K₁, L₁, h1⟩ := spin_sign_plus_N
  obtain ⟨K₂, L₂, h2⟩ := spin_sign_plus_gap
  refine ⟨max K₁ K₂, L₁ + L₂, fun n hn K _ _ hK γ => ?_⟩
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK2 : K₂ < Nat.card K := lt_of_le_of_lt (le_max_right _ _) hK
  obtain ⟨a, ha⟩ := sign_combine
    {z | z ∈ Subgroup.center (spinGroup (quadPlus n K)) ∧
      (z = 1 ∨ z = CliffordAlgebra.spinGroup.negOne _ (quadPlus_ne_zero (by omega : 3 ≤ n)))}
    {z | z ∈ Subgroup.center (spinGroup (quadPlus n K)) ∧ z ≠ 1 ∧
      z ≠ CliffordAlgebra.spinGroup.negOne _ (quadPlus_ne_zero (by omega : 3 ≤ n))}
    (fun γ' => by
      obtain ⟨a, ha⟩ := h1 n hn K hK1 γ'
      exact ⟨a, fun z hz => ha z hz.1 hz.2⟩)
    (fun γ' => by
      obtain ⟨a, ha⟩ := h2 n hn K hK2 γ'
      exact ⟨a, fun z hz => ha z hz.1 hz.2.1 hz.2.2⟩) γ
  refine ⟨a, fun z hz => ha z ?_⟩
  by_cases h : z = 1 ∨ z = CliffordAlgebra.spinGroup.negOne _ (quadPlus_ne_zero (by omega : 3 ≤ n))
  · exact Or.inl ⟨hz, h⟩
  · exact Or.inr ⟨hz, not_or.1 h⟩

theorem spin_sign_minus' : ∃ K₀ L₀ : ℕ, ∀ (n : ℕ), 4 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (b c : K), (∀ s : K, s ^ 2 + b * s + c ≠ 0) →
    ∀ γ : Fin L₀ → MulAut (spinGroup (quadMinus n K b c)),
      ∃ a : Fin L₀ → spinGroup (quadMinus n K b c),
      ∀ z ∈ Subgroup.center (spinGroup (quadMinus n K b c)),
        ∃ y : Fin L₀ → spinGroup (quadMinus n K b c),
        z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨K₁, L₁, h1⟩ := spin_sign_minus_N
  obtain ⟨K₂, L₂, h2⟩ := spin_sign_minus_gap
  refine ⟨max K₁ K₂, L₁ + L₂, fun n hn K _ _ hK b c hirr γ => ?_⟩
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK2 : K₂ < Nat.card K := lt_of_le_of_lt (le_max_right _ _) hK
  obtain ⟨a, ha⟩ := sign_combine
    {z | z ∈ Subgroup.center (spinGroup (quadMinus n K b c)) ∧
      (z = 1 ∨ z = CliffordAlgebra.spinGroup.negOne _
        (nondegenerate_quadMinus_of_finite n K hirr).ne_zero)}
    {z | z ∈ Subgroup.center (spinGroup (quadMinus n K b c)) ∧ z ≠ 1 ∧
      z ≠ CliffordAlgebra.spinGroup.negOne _ (nondegenerate_quadMinus_of_finite n K hirr).ne_zero}
    (fun γ' => by
      obtain ⟨a, ha⟩ := h1 n hn K hK1 b c hirr γ'
      exact ⟨a, fun z hz => ha z hz.1 hz.2⟩)
    (fun γ' => by
      obtain ⟨a, ha⟩ := h2 n hn K hK2 b c hirr γ'
      exact ⟨a, fun z hz => ha z hz.1 hz.2.1 hz.2.2⟩) γ
  refine ⟨a, fun z hz => ha z ?_⟩
  by_cases h : z = 1 ∨ z = CliffordAlgebra.spinGroup.negOne _
      (nondegenerate_quadMinus_of_finite n K hirr).ne_zero
  · exact Or.inl ⟨hz, h⟩
  · exact Or.inr ⟨hz, not_or.1 h⟩

end NikolovSegal.Quasisimple.LargeField.O
