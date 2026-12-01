module

public import LeanEval.Ore.Sporadic.B.Primes.Sym5
public import LeanEval.Ore.Sporadic.B.Primes.Invol
public import LeanEval.Ore.Sporadic.B.Primes.P47
public import CFSG.HardMathSupport.Dickson.BMRows.CensusB11

/-!
# B-P, `p = 11`: the covering piece

The centraliser `C_B(yEleven) = ⟨y⟩ × S₅` and the covering lemma `B11_cover` for elements of order 11.
-/

public section

namespace CFSG.LeanEval.Ore

open Equiv CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Dickson.BMRows
  CFSG.Permutation.SymmetricCoxeter

/-- The corpus `S₅ ↪ C_B(yEleven)` with its Coxeter generators `ψ (s_i) = x_i`
(`x₀,x₁,x₂,x₃ = b11Reg 1, 5, 6, 2`). -/
theorem exists_sym5_gens :
    ∃ ψ : Perm (Fin 5) →* B, Function.Injective ψ ∧ (∀ σ, ψ σ * yEleven = yEleven * ψ σ) ∧
      ψ (swap 0 1) = b11Reg 1 ∧ ψ (swap 1 2) = b11Reg 5 ∧ ψ (swap 2 3) = b11Reg 6 ∧
      ψ (swap 3 4) = b11Reg 2 := by
  have P := b11_parts
  let x : ℕ → B := fun i =>
    if i = 0 then b11Reg 1 else if i = 1 then b11Reg 5 else if i = 2 then b11Reg 6
    else if i = 3 then b11Reg 2 else 1
  have hx : IsCoxeterA 4 x := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
    · interval_cases i
      · exact P.sq₀
      · exact P.sq₁
      · exact P.sq₂
      · exact P.sq₃
    · have hi3 : i < 3 := by omega
      interval_cases i
      · exact P.br₀
      · exact P.br₁
      · exact P.br₂
    · have hi2 : i < 2 := by omega
      interval_cases i
      · have hj2 : 2 ≤ j := by omega
        interval_cases j
        · exact P.c₀₂
        · exact P.c₀₃
      · obtain rfl : j = 3 := by omega
        exact P.c₁₃
  have hxy : ∀ i < 4, x i * yEleven = yEleven * x i := by
    intro i hi
    interval_cases i
    · exact P.y₀
    · exact P.y₁
    · exact P.y₂
    · exact P.y₃
  obtain ⟨ψ, hψ⟩ := exists_hom_perm 4 x hx
  have hs : ∀ i, (hi : i < 4) → ψ (swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = x i := fun i hi => by
    have := hψ i hi
    rwa [adjSwap_of_lt hi] at this
  have h0 := hs 0 (by norm_num)
  have h1 := hs 1 (by norm_num)
  have h2 := hs 2 (by norm_num)
  have h3 := hs 3 (by norm_num)
  have hle : Subgroup.closure (adjSwap 4 '' Set.Iio 4) ≤
      (Subgroup.centralizer ({yEleven} : Set B)).comap ψ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, hψ i hi]
    exact hxy i hi
  have hgen : ∀ σ, ψ σ * yEleven = yEleven * ψ σ := by
    intro σ
    have hσ : σ ∈ (Subgroup.centralizer ({yEleven} : Set B)).comap ψ := by
      apply hle
      rw [closure_adjSwap]
      exact Subgroup.mem_top σ
    exact (Subgroup.mem_centralizer_singleton_iff (G := B)).1 (Subgroup.mem_comap.1 hσ)
  have h02 : ψ (swap 0 1 * swap 2 3) = b11Reg 1 * b11Reg 6 := by
    rw [map_mul]; exact congrArg₂ _ h0 h2
  refine ⟨ψ, injective_of_map_ne_one ψ ?_, hgen, h0, h1, h2, h3⟩
  rw [h02]
  exact P.ne₀₂

section G
variable {G : Type*} [Group G]

/-- `⟨y⟩ ∩ ψ(S₅) = 1` for `y` of order 11 and `ψ` injective (as `gcd(11, 120) = 1`). -/
theorem sym5_pow_ne {y : G} {ψ : Perm (Fin 5) →* G} [Finite G] (hy : orderOf y = 11)
    (hψ : Function.Injective ψ) {c : G} (hc : c ∈ Subgroup.zpowers y) {σ : Perm (Fin 5)}
    (h : c = ψ σ) : c = 1 := by
  have h1 : orderOf c ∣ 11 := hy ▸ orderOf_dvd_of_mem_zpowers hc
  have h2 : orderOf c ∣ 120 := by
    rw [h, orderOf_injective ψ hψ σ]
    exact (orderOf_dvd_natCard σ).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_perm]; norm_num [Nat.factorial])
  have : orderOf c ∣ Nat.gcd 11 120 := Nat.dvd_gcd h1 h2
  rw [show Nat.gcd 11 120 = 1 by norm_num, Nat.dvd_one] at this
  exact orderOf_eq_one_iff.1 this

/-- `C_B(yEleven) = ⟨y⟩ × ψ(S₅)`, from `|C| = 1320`. -/
theorem B11_centralizer_eq [Finite G] {y : G} {ψ : Perm (Fin 5) →* G} (hy : orderOf y = 11)
    (hψ : Function.Injective ψ) (hyψ : ∀ σ, ψ σ * y = y * ψ σ)
    (hC : Nat.card (Subgroup.centralizer ({y} : Set G)) = 1320) {g : G}
    (hg : g ∈ Subgroup.centralizer ({y} : Set G)) :
    ∃ k : ℕ, ∃ σ : Perm (Fin 5), g = y ^ k * ψ σ := by
  have hcy : ∀ c : Subgroup.zpowers y, (c : G) * y = y * c := fun c => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 c.2
    rw [← hk]; exact ((Commute.refl y).zpow_left k).eq
  let f : Subgroup.zpowers y × Perm (Fin 5) → Subgroup.centralizer ({y} : Set G) := fun p =>
    ⟨(p.1 : G) * ψ p.2, Subgroup.mem_centralizer_singleton_iff.2 (by
      rw [mul_assoc, hyψ, ← mul_assoc, hcy, mul_assoc])⟩
  have hf : Function.Injective f := by
    rintro ⟨c, σ⟩ ⟨c', σ'⟩ h
    have h1 : (c : G) * ψ σ = c' * ψ σ' := congrArg Subtype.val h
    have h2 : (c' : G)⁻¹ * c = ψ (σ' * σ⁻¹) := by
      rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, h1, inv_mul_cancel_left]
    have hcc : (c : G) = c' :=
      (inv_mul_eq_one.1 (sym5_pow_ne hy hψ (Subgroup.mul_mem _ (Subgroup.inv_mem _ c'.2) c.2) h2)).symm
    have hcc' : c = c' := Subtype.ext hcc
    subst hcc'
    have : ψ σ = ψ σ' := mul_left_cancel h1
    exact Prod.ext rfl (hψ this)
  have hcard : Nat.card (Subgroup.zpowers y × Perm (Fin 5)) =
      Nat.card (Subgroup.centralizer ({y} : Set G)) := by
    rw [Nat.card_prod, Nat.card_zpowers, hy, hC, Nat.card_eq_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  have hbij := (Function.Injective.bijective_of_nat_card_le hf hcard.ge)
  obtain ⟨⟨c, σ⟩, hcσ⟩ := hbij.2 ⟨g, hg⟩
  have hgc : g = c * ψ σ := (congrArg Subtype.val hcσ).symm
  have hcp : (c : G) ∈ Submonoid.powers y := mem_powers_iff_mem_zpowers.2 c.2
  obtain ⟨k, hk⟩ := hcp
  exact ⟨k, σ, by rw [hgc, ← hk]⟩

/-- In `S₅`, `σ ^ 8 = 1` implies `σ ^ 4 = 1`. -/
theorem pow8_sym5 : ∀ σ : Perm (Fin 5), σ ^ 8 = 1 → σ ^ 4 = 1 := by decide +kernel

/-- `HOdd 11` (unfolded) for `y` of order 11: with `C(y) = ⟨y⟩ × ψ(S₅)`, `n y n⁻¹ = y ^ 2` and the
commutator witnesses `y ψ(s₀)`, `y ψ(c4)`, every such `g` is a commutator. -/
theorem sym5_hodd [Finite G] {y n : G} {ψ : Perm (Fin 5) →* G} (hy : orderOf y = 11)
    (hψ : Function.Injective ψ) (hyψ : ∀ σ, ψ σ * y = y * ψ σ)
    (hC : Nat.card (Subgroup.centralizer ({y} : Set G)) = 1320)
    (hn : n * y * n⁻¹ = y ^ 2) (hnψ : ∀ σ, n * ψ σ = ψ σ * n)
    (w1 : y * ψ (swap 0 1) ∈ commutatorSet G) (w2 : y * ψ c4 ∈ commutatorSet G)
    {g : G} (hg : g ∈ Subgroup.centralizer ({y} : Set G)) (hyg : y ∈ Subgroup.zpowers g)
    (hodd : ∀ q, q.Prime → q ≠ 2 → q < 11 → ¬ q ∣ orderOf g) : g ∈ commutatorSet G := by
  obtain ⟨k, σ, rfl⟩ := B11_centralizer_eq hy hψ hyψ hC hg
  have hcomm : Commute (y ^ k) (ψ σ) := (show Commute y (ψ σ) from (hyψ σ).symm).pow_left k
  have hc1 : orderOf (y ^ k) ∣ 11 := hy ▸ orderOf_pow_dvd k
  have hc2 : orderOf (ψ σ) ∣ 120 := by
    rw [orderOf_injective ψ hψ σ]
    exact (orderOf_dvd_natCard σ).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_perm]; norm_num [Nat.factorial])
  have hcop : Nat.Coprime (orderOf (y ^ k)) (orderOf (ψ σ)) :=
    Nat.Coprime.coprime_dvd_left hc1 (Nat.Coprime.coprime_dvd_right hc2 (by norm_num))
  have hord := hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop
  have h11 : 11 ∣ orderOf (y ^ k * ψ σ) := hy ▸ orderOf_dvd_of_mem_zpowers hyg
  rw [hord] at h11
  have h11' : 11 ∣ orderOf (y ^ k) := by
    rcases (Nat.Prime.dvd_mul (by norm_num)).1 h11 with h | h
    · exact h
    · exact absurd (h.trans hc2) (by norm_num)
  have hk : ¬ 11 ∣ k := by
    intro hk
    have : y ^ k = 1 := by
      obtain ⟨m, rfl⟩ := hk
      have h11y : y ^ 11 = 1 := by rw [← hy]; exact pow_orderOf_eq_one y
      rw [pow_mul, h11y, one_pow]
    rw [this, orderOf_one] at h11'
    omega
  have hσ8 : σ ^ 8 = 1 := by
    have hd : orderOf σ ∣ 8 := by
      have h1 : orderOf σ ∣ orderOf (y ^ k * ψ σ) := by
        rw [hord, ← orderOf_injective ψ hψ σ]; exact Dvd.intro_left _ rfl
      have h3 : ¬ 3 ∣ orderOf σ := fun h => hodd 3 (by norm_num) (by norm_num) (by norm_num) (h.trans h1)
      have h5 : ¬ 5 ∣ orderOf σ := fun h => hodd 5 (by norm_num) (by norm_num) (by norm_num) (h.trans h1)
      have hcp : Nat.Coprime (orderOf σ) 15 := by
        have a3 := (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).2 h3
        have a5 := (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).2 h5
        exact Nat.Coprime.mul_right a3.symm a5.symm
      have h120 : orderOf σ ∣ 8 * 15 := by
        rw [← orderOf_injective ψ hψ σ] ; exact hc2
      exact hcp.dvd_of_dvd_mul_right h120
    exact orderOf_dvd_iff_pow_eq_one.1 hd
  exact sym5_cover y n ψ (p := 11) (a := 2) (by norm_num) hy hn (by norm_num) (by decide)
    hyψ hnψ w1 w2 k σ (Or.inr (pow8_sym5 σ hσ8)) (Or.inr hk)

end G

/-- Piece B-P, `p = 11`: hypothesis 2 of `L0′` for `T 11 = {yEleven}`. Inputs: `n` with
`n y n⁻¹ = y²` centralising `x₀ x₁ x₂ x₃ = b11Reg 1, 5, 6, 2`, and two commutator
witnesses `y x₀`, `y x₀ x₁ x₂`. -/
theorem B11_cover (n : B) (hn : n * yEleven * n⁻¹ = yEleven ^ 2)
    (hn0 : n * b11Reg 1 = b11Reg 1 * n) (hn1 : n * b11Reg 5 = b11Reg 5 * n)
    (hn2 : n * b11Reg 6 = b11Reg 6 * n) (hn3 : n * b11Reg 2 = b11Reg 2 * n)
    (w1 : yEleven * b11Reg 1 ∈ commutatorSet B)
    (w2 : yEleven * (b11Reg 1 * b11Reg 5 * b11Reg 6) ∈ commutatorSet B) :
    (∀ s : B, orderOf s = 11 → IsConj yEleven s) ∧
    ∀ g ∈ Subgroup.centralizer ({yEleven} : Set B), yEleven ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 11 → ¬ q ∣ orderOf g) → g ∈ commutatorSet B := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨ψ, hψ, hyψ, h0, h1, h2, h3⟩ := exists_sym5_gens
  have hy : orderOf yEleven = 11 := orderOf_eq_prime b11_parts.y_pow b11_parts.y_ne
  have hnψ : ∀ σ, n * ψ σ = ψ σ * n := by
    have hle : Subgroup.closure (adjSwap 4 '' Set.Iio 4) ≤ (Subgroup.centralizer {n}).comap ψ := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
      have hi4 : i < 4 := hi
      interval_cases i
      · rw [adjSwap_of_lt (by norm_num)]
        show ψ (swap 0 1) * n = n * ψ (swap 0 1)
        rw [h0]; exact hn0.symm
      · rw [adjSwap_of_lt (by norm_num)]
        show ψ (swap 1 2) * n = n * ψ (swap 1 2)
        rw [h1]; exact hn1.symm
      · rw [adjSwap_of_lt (by norm_num)]
        show ψ (swap 2 3) * n = n * ψ (swap 2 3)
        rw [h2]; exact hn2.symm
      · rw [adjSwap_of_lt (by norm_num)]
        show ψ (swap 3 4) * n = n * ψ (swap 3 4)
        rw [h3]; exact hn3.symm
    intro σ
    have hσ : σ ∈ (Subgroup.centralizer {n}).comap ψ := by
      apply hle; rw [closure_adjSwap]; exact Subgroup.mem_top σ
    exact (Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_comap.1 hσ)).symm
  refine ⟨fun s hs => ?_, fun g hg hyg hodd => ?_⟩
  · obtain ⟨m, hm, hc⟩ := exists_conj_pow_mem (p := 11) (by norm_num) (by rw [card_B]; decide +kernel)
      (by rw [card_B]; decide +kernel) hy hn [1] (by decide) hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    simpa using hc
  · refine sym5_hodd (n := n) hy hψ hyψ (CFSG.HardMathSupport.Dickson.BMRows.card_centralizer_eleven_B_eq _ hy)
      hn hnψ ?_ ?_ hg hyg hodd
    · rw [h0]; exact w1
    · have : ψ c4 = b11Reg 1 * b11Reg 5 * b11Reg 6 := by
        rw [show c4 = swap 0 1 * swap 1 2 * swap 2 3 from rfl, map_mul, map_mul, h0, h1, h2]
      rw [this]; exact w2

end CFSG.LeanEval.Ore
