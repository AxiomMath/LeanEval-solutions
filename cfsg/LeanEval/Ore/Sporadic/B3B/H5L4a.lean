module

public import LeanEval.Ore.Sporadic.B3B.H5Ord

/-!
# H5a: L1 + L4 for elements whose model image has order prime to `3`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

variable {G : Type*} [Group G] [Finite G]

/-- the three residual `3'`-classes -/
@[expose] def hrep : Fin 3 → S := ![h12t, h24n, h60c]

/-- H3a, the `3'`-layer, as a hypothesis -/
@[expose] def ThreePrimeLayer : Prop :=
  ∀ X : Mod, Nat.Coprime (orderOf X) 3 → X ≠ 1 →
    Covered X ∨ ∃ m : Mod, m * X * m⁻¹ ∈ ({⟨0, h12t⟩, ⟨0, h24n⟩, ⟨0, h60c⟩} : Set Mod)

/-- the six `3'`-witnesses (two signs for each class) -/
structure W3Data (D : ConjData G) where
  w : Fin 3 → Bool → G
  w_comm : ∀ c σ, w c σ ∈ commutatorSet G
  w_acts : ∀ c σ, D.Acts (w c σ) ⟨0, hrep c⟩
  w_pow : ∀ c σ, (w c σ) ^ orderOf (⟨0, hrep c⟩ : Mod) =
    D.t ^ ((if σ then (1 : ℤ) else -1) * (orderOf (⟨0, hrep c⟩ : Mod) : ℤ))

namespace Setup

variable {D : ConjData G} (hD : Setup D)

include hD

theorem not_psi_one {g : G} (hg : g ∈ D.Act) (h3 : ¬ ∃ k, orderOf g = 3 ^ k) : D.psi g ≠ 1 := by
  intro h1
  obtain ⟨k, hk⟩ := hD.pow_of_ker hg h1
  apply h3
  have : orderOf g ∣ 3 := by
    rw [← D.orderOf_t]
    rw [hk]; exact orderOf_dvd_of_pow_eq_one (by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow])
  rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

theorem L4_threePrime (E : E1Data D) (W : W3Data D) (tp : ThreePrimeLayer) {g : G} (hg : g ∈ D.Act)
    (ht : D.t ∈ Subgroup.zpowers g) (h3 : ¬ ∃ k, orderOf g = 3 ^ k)
    (hcop : Nat.Coprime (orderOf (D.psi g)) 3) : g ∈ commutatorSet G := by
  rcases tp (D.psi g) hcop (hD.not_psi_one hg h3) with hcov | ⟨m, hm⟩
  · exact hD.L3 E hg hcov
  obtain ⟨c1, hc1, hc1m⟩ := hD.psi_surj m
  set g' : G := c1 * g * c1⁻¹ with hg'
  have hg'A : g' ∈ D.Act := D.Act.mul_mem (D.Act.mul_mem hc1 hg) (D.Act.inv_mem hc1)
  have hpg' : D.psi g' = m * D.psi g * m⁻¹ := by rw [hg', D.psi_conj hg hc1, hc1m]
  obtain ⟨c, hc⟩ : ∃ c : Fin 3, D.psi g' = ⟨0, hrep c⟩ := by
    rw [hpg']
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h
    · exact ⟨0, by simpa [hrep] using h⟩
    · exact ⟨1, by simpa [hrep] using h⟩
    · exact ⟨2, by simpa [hrep] using h⟩
  -- the order `M` of the model image
  set M : ℕ := orderOf (D.psi g') with hM
  have hMcop : Nat.Coprime M 3 := by
    rw [hM, hpg']
    have : orderOf (m * D.psi g * m⁻¹) = orderOf (D.psi g) := by
      have := orderOf_injective (MulAut.conj m).toMonoidHom (MulAut.conj m).injective (D.psi g)
      simpa [MulAut.conj_apply] using this
    rw [this]; exact hcop
  have ht' : D.t ∈ Subgroup.zpowers g' := by
    obtain ⟨n, hn⟩ := ht
    refine ⟨n, ?_⟩
    have e : (c1 * g * c1⁻¹) ^ n = c1 * g ^ n * c1⁻¹ := by
      have := conj_zpow (a := c1) (b := g) (i := n)
      simpa using this
    show g' ^ n = D.t
    rw [hg', e]
    have hn' : g ^ n = D.t := hn
    rw [hn']
    have := hD.t_central hc1
    rw [this]; group
  -- `g'^M = t^δ`
  obtain ⟨δ, hδ⟩ := hD.pow_psi_mem hg'A
  have hδ' : D.t ^ δ = g' ^ M := hδ
  have hδ3 : ¬ (3 : ℤ) ∣ δ := by
    intro h
    have h1 : g' ^ M = 1 := by
      rw [← hδ', ← orderOf_dvd_iff_zpow_eq_one, D.orderOf_t]; exact_mod_cast h
    have h2 : orderOf g' ∣ M := orderOf_dvd_of_pow_eq_one h1
    have h3' : 3 ∣ orderOf g' := by
      rw [← D.orderOf_t]; exact orderOf_dvd_of_mem_zpowers ht'
    have : 3 ∣ M := dvd_trans h3' h2
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 hMcop.symm this
  -- choose the sign
  set σ : Bool := decide (δ % 3 = (M : ℤ) % 3) with hσ
  have hσδ : (3 : ℤ) ∣ δ - (if σ then (1 : ℤ) else -1) * M := by
    have hM3 : (M : ℤ) % 3 = 1 ∨ (M : ℤ) % 3 = 2 := by
      have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 hMcop.symm
      omega
    have hd3 : δ % 3 = 1 ∨ δ % 3 = 2 := by omega
    by_cases h : δ % 3 = (M : ℤ) % 3
    · have : σ = true := by simp [hσ, h]
      rw [this]; simp; omega
    · have : σ = false := by simp [hσ, h]
      rw [this]; simp; omega
  set w : G := W.w c σ with hw
  have hwA : w ∈ D.Act := ⟨_, W.w_acts c σ⟩
  have hpw : D.psi w = D.psi g' := by rw [D.psi_eq (W.w_acts c σ), hc]
  have hMw : M = orderOf (⟨0, hrep c⟩ : Mod) := by rw [hM, hc]
  -- `g' = w t^k`
  have hker : D.psi (w⁻¹ * g') = 1 := by
    rw [D.psi_mul (D.Act.inv_mem hwA) hg'A, D.psi_inv hwA, hpw]; group
  obtain ⟨k, hk⟩ := hD.pow_of_ker (D.Act.mul_mem (D.Act.inv_mem hwA) hg'A) hker
  have hg'w : g' = w * D.t ^ k := by
    have : g' = w * (w⁻¹ * g') := by group
    rw [this, hk]
  have htw : Commute w D.t := (hD.t_central hwA)
  have hpowk : (w * D.t ^ k) ^ M = w ^ M * D.t ^ (k * M) := by
    rw [(Commute.zpow_right htw k).mul_pow]
    congr 1
    rw [← zpow_natCast (D.t ^ k) M, ← zpow_mul]
  have hwM : w ^ M = D.t ^ ((if σ then (1 : ℤ) else -1) * (M : ℤ)) := by
    rw [hw, hMw]; exact W.w_pow c σ
  have h4 : D.t ^ (k * M) = 1 := by
    have e : D.t ^ δ = D.t ^ ((if σ then (1 : ℤ) else -1) * (M : ℤ)) * D.t ^ (k * M) := by
      rw [hδ', hg'w, hpowk, hwM]
    have e2 : D.t ^ (δ - (if σ then (1 : ℤ) else -1) * (M : ℤ)) = D.t ^ (k * M) := by
      rw [zpow_sub, e]; group
    rw [← e2, ← orderOf_dvd_iff_zpow_eq_one, D.orderOf_t]; exact_mod_cast hσδ
  have hk3 : (3 : ℤ) ∣ k := by
    rw [← orderOf_dvd_iff_zpow_eq_one, D.orderOf_t] at h4
    have h5 : (3 : ℤ) ∣ k * M := by exact_mod_cast h4
    have hM3 : ¬ (3 : ℤ) ∣ (M : ℤ) := by
      have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 hMcop.symm
      exact_mod_cast this
    exact (Int.prime_three.dvd_or_dvd h5).resolve_right hM3
  have htk : D.t ^ k = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, D.orderOf_t]; exact_mod_cast hk3
  have hg'eq : g' = w := by rw [hg'w, htk, mul_one]
  have hmem : g' ∈ commutatorSet G := by rw [hg'eq]; exact W.w_comm c σ
  have := commutatorSet_conj c1⁻¹ hmem
  simpa [hg', mul_assoc] using this

end Setup

end CFSG.LeanEval.Ore.B3B
