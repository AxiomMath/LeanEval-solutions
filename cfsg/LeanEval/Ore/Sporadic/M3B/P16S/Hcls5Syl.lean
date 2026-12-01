module

public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Core
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Cases
public import LeanEval.Ore.Sporadic.M3B.Syl.SylCover
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# M-3B P16: the Sylow-5 subgroup `⟨S1, S2⟩ ≅ C₅ × C₅` of `R` and the order-5 class cover
-/

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.M3B.H5

open CFSG.LeanEval.Ore.M3B

theorem fact_5 : (2 * 448345497600 : ℕ).factorization 5 = 2 := by
  have h5 : Nat.Prime 5 := by norm_num
  haveI : Fact (Nat.Prime 5) := ⟨h5⟩
  rw [Nat.factorization_def _ h5]
  have : (2 * 448345497600 : ℕ) = 5 ^ 2 * 35867639808 := by norm_num
  rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow]
  have : padicValNat 5 35867639808 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  omega

noncomputable def PP : Subgroup Γ := Subgroup.closure {S1, S2}

theorem PP_le : PP ≤ rhoH0.range := by
  refine (Subgroup.closure_le _).2 ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact S1_mem
  · exact S2_mem

theorem S12_commute : Commute S1 S2 := S12_comm

theorem mulform (i j k l : ℕ) :
    (S1 ^ i * S2 ^ j) * (S1 ^ k * S2 ^ l) = S1 ^ (i + k) * S2 ^ (j + l) := by
  have h : S2 ^ j * S1 ^ k = S1 ^ k * S2 ^ j := ((S12_commute.pow_pow k j)).eq.symm
  calc (S1 ^ i * S2 ^ j) * (S1 ^ k * S2 ^ l)
      = S1 ^ i * (S2 ^ j * S1 ^ k) * S2 ^ l := by simp only [mul_assoc]
    _ = S1 ^ i * (S1 ^ k * S2 ^ j) * S2 ^ l := by rw [h]
    _ = S1 ^ (i + k) * S2 ^ (j + l) := by rw [pow_add, pow_add]; simp only [mul_assoc]

theorem redS1 (i : ℕ) : S1 ^ i = S1 ^ (i % 5) := by
  conv_lhs => rw [← Nat.div_add_mod i 5, pow_add, pow_mul, S1_pow5, one_pow, one_mul]

theorem redS2 (i : ℕ) : S2 ^ i = S2 ^ (i % 5) := by
  conv_lhs => rw [← Nat.div_add_mod i 5, pow_add, pow_mul, S2_pow5, one_pow, one_mul]

theorem mem_PP {x : Γ} (hx : x ∈ PP) : ∃ i j : ℕ, i < 5 ∧ j < 5 ∧ x = S1 ^ i * S2 ^ j := by
  have key : ∃ i j : ℕ, x = S1 ^ i * S2 ^ j := by
    refine Subgroup.closure_induction (p := fun x _ => ∃ i j : ℕ, x = S1 ^ i * S2 ^ j)
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · rintro a b _ _ ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
      exact ⟨i + k, j + l, mulform i j k l⟩
    · rintro a _ ⟨i, j, rfl⟩
      refine ⟨4 * i, 4 * j, ?_⟩
      refine inv_eq_of_mul_eq_one_right ?_
      rw [mulform]
      have e1 : i + 4 * i = 5 * i := by omega
      have e2 : j + 4 * j = 5 * j := by omega
      rw [e1, e2, pow_mul, pow_mul, S1_pow5, S2_pow5, one_pow, one_pow, one_mul]
  obtain ⟨i, j, rfl⟩ := key
  exact ⟨i % 5, j % 5, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num),
    by rw [redS1 i, redS2 j]⟩

@[expose] def L25 : List Mat12 := (List.range 25).map fun n => MS1 ^ (n / 5) * MS2 ^ (n % 5)

theorem L25_nodup : L25.Nodup := by unfold L25; decide +kernel

theorem PP_mem_form (i j : ℕ) : S1 ^ i * S2 ^ j ∈ PP :=
  Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) i)
    (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) j)

theorem card_PP : Nat.card PP = 25 := by
  apply le_antisymm
  · have hs : Function.Surjective fun p : Fin 5 × Fin 5 =>
        (⟨S1 ^ (p.1 : ℕ) * S2 ^ (p.2 : ℕ), PP_mem_form _ _⟩ : PP) := by
      intro x
      obtain ⟨i, j, hi, hj, hx⟩ := mem_PP x.2
      exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), Subtype.ext hx.symm⟩
    have := Nat.card_le_card_of_surjective _ hs
    simpa [Nat.card_eq_fintype_card] using this
  · have hf : Function.Injective fun n : Fin 25 =>
        (⟨S1 ^ ((n : ℕ) / 5) * S2 ^ ((n : ℕ) % 5), PP_mem_form _ _⟩ : PP) := by
      intro n m h
      have h' := congrArg (fun u : PP => ((u : Γ) : Mat12)) h
      simp only [coe_S12] at h'
      have hn : (n : ℕ) < L25.length := by simp [L25]
      have hm : (m : ℕ) < L25.length := by simp [L25]
      have e : ∀ k : Fin 25, L25[(k : ℕ)]'(by simp [L25]) = MS1 ^ ((k : ℕ) / 5) * MS2 ^ ((k : ℕ) % 5) := by
        intro k
        simp [L25]
      have := (L25_nodup.getElem_inj_iff (i := (n : ℕ)) (j := (m : ℕ)) (hi := hn) (hj := hm)).1
        (by rw [e, e]; exact h')
      exact Fin.ext this
    have := Nat.card_le_card_of_injective _ hf
    simpa [Nat.card_eq_fintype_card] using this

theorem card_PP_sylow : Nat.card PP = 5 ^ (Nat.card rhoH0.range).factorization 5 := by
  rw [card_PP, card_rhoH0_range, fact_5]
  norm_num

theorem cover5 {z : Γ} (hz : z ∈ rhoH0.range) (hord : orderOf z = 5) :
    (∃ K ∈ rhoH0.range, K * z * K⁻¹ = S1) ∨ (∃ K ∈ rhoH0.range, K * z * K⁻¹ = S2) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨g, hgR, hgP⟩ := exists_conj_into_sylow 5 rhoH0.range PP PP_le card_PP_sylow hz
    (k := 1) (by simpa using hord)
  obtain ⟨i, j, hi, hj, he⟩ := mem_PP hgP
  have h0 : ¬ (i = 0 ∧ j = 0) := by
    rintro ⟨rfl, rfl⟩
    have : g⁻¹ * z * g = 1 := by simpa using he
    have hz1 : z = 1 := by
      have := congrArg (fun u => g * u * g⁻¹) this
      simpa [mul_assoc] using this
    rw [hz1, orderOf_one] at hord
    omega
  rcases P_cases i j hi hj h0 with ⟨h, hhR, hh⟩ | ⟨h, hhR, hh⟩
  · left
    refine ⟨(g * h)⁻¹, Subgroup.inv_mem _ (Subgroup.mul_mem _ hgR hhR), ?_⟩
    have : (g * h)⁻¹ * z * (g * h)⁻¹⁻¹ = h⁻¹ * (g⁻¹ * z * g) * h := by group
    rw [this, he, mul_assoc, hh]
    group
  · right
    refine ⟨(g * h)⁻¹, Subgroup.inv_mem _ (Subgroup.mul_mem _ hgR hhR), ?_⟩
    have : (g * h)⁻¹ * z * (g * h)⁻¹⁻¹ = h⁻¹ * (g⁻¹ * z * g) * h := by group
    rw [this, he, mul_assoc, hh]
    group

end CFSG.LeanEval.Ore.M3B.H5

end
