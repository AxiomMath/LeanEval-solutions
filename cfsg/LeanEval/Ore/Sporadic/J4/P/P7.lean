module

public import LeanEval.Ore.Sporadic.J4.P.P7W
public import LeanEval.Ore.Sporadic.J4.P.Gen7C
public import LeanEval.Ore.Sporadic.J4.P.GenD8
public import LeanEval.Ore.Sporadic.Local.Cyclic
public import LeanEval.Ore.Sporadic.J4.Loc.E23

/-!
# J4-P, `p = 7`: every `g ∈ C(x7)` with `x7 ∈ ⟨g⟩` and order prime to 3, 5 is a commutator

Inputs: `|C(x7)| ≤ 840` (`J4Loc.J4_card_centralizer_x7_le`, d61e6fc9) as a hypothesis;
`C_Hj(x7) = 7 × S4` supplies `168 ∣ |C|` (elements `c3`, `r7`, `s7`), and Sylow's congruence with the
witness `n7 · x7 · n7⁻¹ = x7²` forces `|C| = 840`.
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open CFSG.Sporadic.J4 CFSG.LeanEval.Ore.Cyclic

theorem orderOf_t7 : orderOf t7 = 7 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact orderOf_eq_prime t7_pow t7_ne

theorem card_cent_t7 (hle : Nat.card (Subgroup.centralizer ({t7} : Set J)) ≤ 840) :
    Nat.card (Subgroup.centralizer ({t7} : Set J)) = 840 := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  set C := Subgroup.centralizer ({t7} : Set J) with hCdef
  have hdvd7 : 7 ∣ Nat.card C := by
    have h := orderOf_dvd_natCard (⟨t7, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ : C)
    rwa [Subgroup.orderOf_mk, orderOf_t7] at h
  have hdvd3 : 3 ∣ Nat.card C := by
    have hm : c3 ∈ C := Subgroup.mem_centralizer_singleton_iff.2 c3_comm.symm
    have h := orderOf_dvd_natCard (⟨c3, hm⟩ : C)
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rwa [Subgroup.orderOf_mk, orderOf_eq_prime c3_pow c3_ne] at h
  have hdvd8 : 8 ∣ Nat.card C := by
    have hRC : D8sub r7_pow r7_sq_ne s7_sq sr7 ≤ C := D8sub_le_cent r7_pow r7_sq_ne s7_sq sr7 r7_comm s7_comm
    have h := Subgroup.card_dvd_of_le hRC
    rwa [card_D8sub] at h
  have h168 : 168 ∣ Nat.card C := by
    have h21 : 21 ∣ Nat.card C := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hdvd7 hdvd3
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 21 8 by norm_num) h21 hdvd8
  -- Sylow's congruence
  have hJ : Nat.card J = 86775571046077562880 := j4Facts.cardJ
  have hnd : ¬ 7 ^ 2 ∣ Nat.card J := by rw [hJ]; norm_num
  have hx : n7 * t7 * n7⁻¹ = t7 ^ 2 := by rw [mul_inv_eq_iff_eq_mul]; exact n7_conj
  obtain ⟨e, i, he, hord, hcard, hi⟩ :=
    sylow_normalizer_arith (by norm_num : Nat.Prime 7) orderOf_t7 hnd hx
  have hord3 : orderOf (2 : ZMod 7) = 3 := by
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by decide) (by decide)
  rw [show ((2 : ℕ) : ZMod 7) = 2 from rfl, hord3] at hord
  have he6 : e = 3 ∨ e = 6 := by
    have : e ∣ 6 := by simpa using he
    have hd : e ∈ Nat.divisors 6 := Nat.mem_divisors.2 ⟨this, by norm_num⟩
    have : Nat.divisors 6 = {1, 2, 3, 6} := by decide
    rw [this] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    have h3 : 3 ∣ e := hord
    omega
  obtain ⟨o, ho⟩ := h168
  have hpos : 0 < Nat.card C := Nat.card_pos
  rw [hJ] at hcard
  rw [ho] at hle hcard ⊢
  have ho5 : o ≤ 5 := by omega
  have ho1 : 1 ≤ o := by omega
  interval_cases o <;> rcases he6 with rfl | rfl <;> omega

theorem J4_P7 (hle : Nat.card (Subgroup.centralizer ({t7} : Set J)) ≤ 840) :
    ∀ g ∈ Subgroup.centralizer ({t7} : Set J), t7 ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 7 → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  have hn : n7 * t7 * n7⁻¹ = t7 ^ 2 := by rw [mul_inv_eq_iff_eq_mul]; exact n7_conj
  have hW : ∀ a : ℕ, 1 ≤ a → a ≤ 3 → t7 ^ a * (r7 * r7) ∈ commutatorSet J ∧
      t7 ^ a * r7 ∈ commutatorSet J ∧ t7 ^ a * s7 ∈ commutatorSet J ∧
      t7 ^ a * (s7 * r7) ∈ commutatorSet J := by
    intro a h1 h3
    interval_cases a
    · exact ⟨wit_1_r2, wit_1_r, wit_1_s, wit_1_sr⟩
    · exact ⟨wit_2_r2, wit_2_r, wit_2_s, wit_2_sr⟩
    · exact ⟨wit_3_r2, wit_3_r, wit_3_s, wit_3_sr⟩
  exact cent_comm_7 t7_pow hn r7_comm s7_comm r7_pow r7_sq_ne s7_sq sr7 hW orderOf_t7
    (card_cent_t7 hle)

/-- the same for `x7⁻¹` (class 7B) -/
theorem J4_P7_inv (hle : Nat.card (Subgroup.centralizer ({t7} : Set J)) ≤ 840) :
    ∀ g ∈ Subgroup.centralizer ({t7⁻¹} : Set J), t7⁻¹ ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 7 → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  intro g hg htg hodd
  have hcent : Subgroup.centralizer ({t7⁻¹} : Set J) = Subgroup.centralizer ({t7} : Set J) := by
    ext x
    simp only [Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro h
      have := congrArg (fun y => t7 * y * t7) h
      simpa [mul_assoc] using this.symm
    · intro h
      have := congrArg (fun y => t7⁻¹ * y * t7⁻¹) h
      simpa [mul_assoc] using this.symm
  rw [hcent] at hg
  exact J4_P7 hle g hg (by simpa using (Subgroup.inv_mem_iff _).1 htg) hodd

end CFSG.LeanEval.Ore.J4P
