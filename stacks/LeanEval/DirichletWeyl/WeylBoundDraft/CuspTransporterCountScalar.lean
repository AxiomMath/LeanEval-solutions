module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

noncomputable section
@[expose] public section
namespace DirichletWeylBound.CuspTransporterCountScalar

/-- Counting four genuinely integral coefficients converts reciprocal-height bounds into a fourth power. -/
theorem card_le {α : Type*} (S : Finset α) (code : α → (Fin 2 × Fin 2 → ℤ))
    (hinj : Function.Injective code) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (ha1 : a ≤ 1)
    (hcode : ∀ g ∈ S, ∀ i, |(code g i : ℝ)| ≤ K/a) :
    (S.card:ℝ) ≤ (2*K+3)^4/a^4 := by
  classical
  let N : ℕ := ⌈K/a⌉₊
  let box := Fintype.piFinset (fun _ : Fin 2 × Fin 2 => Finset.Icc (-(N:ℤ)) (N:ℤ))
  have hN : K/a ≤ (N:ℝ) := Nat.le_ceil _
  have hmaps : Set.MapsTo code S box := by
    intro g hg
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    have h : |(code g i:ℝ)| ≤ (N:ℝ) := (hcode g hg i).trans hN
    have hi : |code g i| ≤ (N:ℤ) := by exact_mod_cast h
    exact abs_le.mp hi
  have hc : S.card ≤ (2*N+1)^4 := by
    have h := Finset.card_le_card_of_injOn code hmaps hinj.injOn
    have hn : (Finset.Icc (-(N:ℤ)) (N:ℤ)).card = 2*N+1 := by
      rw [Int.card_Icc]
      omega
    simpa only [box,Fintype.card_piFinset,hn,Finset.prod_const,Fintype.card_prod,Fintype.card_fin,
      Finset.card_univ,show 2*2=4 by norm_num] using h
  have hn' : (N:ℝ) ≤ K/a+1 := (Nat.ceil_lt_add_one (div_nonneg hK ha.le)).le
  have hn'' : (2*N+1:ℝ) ≤ (2*K+3)/a := by
    apply (le_div_iff₀ ha).mpr
    have hna : (N:ℝ)*a ≤ K+a := by
      have h := mul_le_mul_of_nonneg_right hn' ha.le
      have he : (K/a+1)*a=K+a := by field_simp
      rwa [he] at h
    nlinarith
  calc
    (S.card:ℝ) ≤ (2*(N:ℝ)+1)^4 := by exact_mod_cast hc
    _ ≤ ((2*K+3)/a)^4 := pow_le_pow_left₀ (by positivity) hn'' 4
    _ = _ := div_pow _ _ _

end DirichletWeylBound.CuspTransporterCountScalar
