module

public import LeanEval.Ore.Sporadic.LyR3.W33Gen
public import LeanEval.Ore.Sporadic.Local.Sylow

/-!
# Order 33: the generic assembly

`z` of order 3 with an inverting element `s`, `M = C(z)` of order `2694384000 = 2^7·3^7·5^3·7·11` in which
every element of order 11 has centraliser of order `≤ 33`. Then every `g` of order 33 with `g ^ 11 = z` is a
commutator.
-/

public section

namespace CFSG.LeanEval.Ore.LyR3.W33

open Subgroup

theorem conj_comm_of_inv {G : Type*} [Group G] {z s σ : G} (hs : s * z * s⁻¹ = z⁻¹)
    (hσ : z * σ = σ * z) : z * (s * σ * s⁻¹) = (s * σ * s⁻¹) * z := by
  have hs' : s * z⁻¹ * s⁻¹ = z := by
    calc s * z⁻¹ * s⁻¹ = (s * z * s⁻¹)⁻¹ := by group
      _ = z := by rw [hs, inv_inv]
  have h1 : s⁻¹ * z * s = z⁻¹ := by
    calc s⁻¹ * z * s = s⁻¹ * (s * z⁻¹ * s⁻¹) * s := by rw [hs']
      _ = z⁻¹ := by group
  have hinv : z⁻¹ * σ = σ * z⁻¹ := by
    have := (Commute.inv_left (show Commute z σ from hσ)).eq
    exact this
  calc z * (s * σ * s⁻¹) = s * ((s⁻¹ * z * s) * σ) * s⁻¹ := by group
    _ = s * (z⁻¹ * σ) * s⁻¹ := by rw [h1]
    _ = s * (σ * z⁻¹) * s⁻¹ := by rw [hinv]
    _ = (s * σ * s⁻¹) * (s * z⁻¹ * s⁻¹) := by group
    _ = (s * σ * s⁻¹) * z := by rw [hs']

theorem w33_gen {G : Type*} [Group G] [Finite G] {z s : G} (hz : orderOf z = 3)
    (hs : s * z * s⁻¹ = z⁻¹)
    (hM : Nat.card ↥(centralizer ({z} : Set G)) = 2694384000)
    (hcent : ∀ σ : ↥(centralizer ({z} : Set G)), orderOf σ = 11 →
      Nat.card ↥(centralizer ({σ} : Set ↥(centralizer ({z} : Set G)))) ≤ 33)
    {g : G} (hg : orderOf g = 33) (hgz : g ^ 11 = z) : g ∈ commutatorSet G := by
  classical
  have hz3 : z ^ 3 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
  have hσz : z * g ^ 12 = g ^ 12 * z := by
    rw [← hgz]; exact (Commute.pow_pow_self g 11 12).eq
  have hσo : orderOf (g ^ 12) = 11 := by
    rw [orderOf_pow' _ (by norm_num), hg]; norm_num
  have hσM : g ^ 12 ∈ centralizer ({z} : Set G) := mem_centralizer_singleton_iff.2 hσz.symm
  set σ : ↥(centralizer ({z} : Set G)) := ⟨g ^ 12, hσM⟩ with hσdef
  have hσo' : orderOf σ = 11 := by rw [hσdef, Subgroup.orderOf_mk]; exact hσo
  have hτz : z * (s * g ^ 12 * s⁻¹) = (s * g ^ 12 * s⁻¹) * z := conj_comm_of_inv hs hσz
  have hτM : s * g ^ 12 * s⁻¹ ∈ centralizer ({z} : Set G) := mem_centralizer_singleton_iff.2 hτz.symm
  set τ : ↥(centralizer ({z} : Set G)) := ⟨s * g ^ 12 * s⁻¹, hτM⟩ with hτdef
  have hτo : orderOf τ = 11 := by
    rw [hτdef, Subgroup.orderOf_mk]
    have := (MulAut.conj s).orderOf_eq (g ^ 12)
    rw [MulAut.conj_apply] at this
    rw [this, hσo]
  have hdvd : 11 ∣ Nat.card ↥(centralizer ({z} : Set G)) := by rw [hM]; norm_num
  have hnd : ¬ 11 ^ 2 ∣ Nat.card ↥(centralizer ({z} : Set G)) := by rw [hM]; norm_num
  obtain ⟨x, k, hk0, hk11, hx⟩ := exists_conj_eq_pow (by norm_num : Nat.Prime 11) hdvd hnd hσo' hτo
  have hxz : z * (x : G) = (x : G) * z := (mem_centralizer_singleton_iff.1 x.2).symm
  have hxG : (x : G) * (s * g ^ 12 * s⁻¹) * (x : G)⁻¹ = (g ^ 12) ^ k := by
    have := congrArg Subtype.val hx
    simpa [hτdef, hσdef] using this
  have hb1z : ((x : G) * s) * z * ((x : G) * s)⁻¹ = z⁻¹ := by
    have : (x : G) * z⁻¹ * (x : G)⁻¹ = z⁻¹ := by
      have h : (x : G) * z * (x : G)⁻¹ = z := by rw [← hxz]; group
      calc (x : G) * z⁻¹ * (x : G)⁻¹ = ((x : G) * z * (x : G)⁻¹)⁻¹ := by group
        _ = z⁻¹ := by rw [h]
    calc ((x : G) * s) * z * ((x : G) * s)⁻¹ = (x : G) * (s * z * s⁻¹) * (x : G)⁻¹ := by group
      _ = z⁻¹ := by rw [hs]; exact this
  have hb1σ : ((x : G) * s) * g ^ 12 * ((x : G) * s)⁻¹ = (g ^ 12) ^ k := by
    rw [← hxG]; group
  -- an element acting as a nontrivial power on `⟨g ^ 12⟩` and inverting `z`
  have key : ∃ (b : G) (kk : ℕ), kk % 11 ≠ 1 ∧ b * g ^ 12 * b⁻¹ = (g ^ 12) ^ kk ∧
      b * z * b⁻¹ = z⁻¹ := by
    by_cases hk1 : k % 11 = 1
    · have hk1' : k = 1 := by omega
      have hgM : g ∈ centralizer ({z} : Set G) := by
        rw [mem_centralizer_singleton_iff, ← hgz]; exact (Commute.self_pow g 11).eq
      have hgσ : (⟨g, hgM⟩ : ↥(centralizer ({z} : Set G))) ∈
          centralizer ({σ} : Set ↥(centralizer ({z} : Set G))) := by
        rw [mem_centralizer_singleton_iff]
        apply Subtype.ext
        show g * g ^ 12 = g ^ 12 * g
        exact (Commute.self_pow g 12).eq
      have hdv33 : 33 ∣ Nat.card ↥(centralizer ({σ} : Set ↥(centralizer ({z} : Set G)))) := by
        have := Subgroup.orderOf_dvd_natCard _ hgσ
        rwa [Subgroup.orderOf_mk, hg] at this
      have hC33 : Nat.card ↥(centralizer ({σ} : Set ↥(centralizer ({z} : Set G)))) = 33 :=
        le_antisymm (hcent σ hσo') (Nat.le_of_dvd Nat.card_pos hdv33)
      obtain ⟨n, kk, hn, hkk⟩ := exists_normalizer_nontriv hσo' hnd hC33 hM
      refine ⟨(n : G) * ((x : G) * s), kk, hkk, ?_, ?_⟩
      · have hnG : (n : G) * g ^ 12 * (n : G)⁻¹ = (g ^ 12) ^ kk := by
          have := congrArg Subtype.val hn
          simpa [hσdef] using this
        have h2 : ((x : G) * s) * g ^ 12 * ((x : G) * s)⁻¹ = g ^ 12 := by
          rw [hb1σ, hk1', pow_one]
        calc (n : G) * ((x : G) * s) * g ^ 12 * ((n : G) * ((x : G) * s))⁻¹
            = (n : G) * (((x : G) * s) * g ^ 12 * ((x : G) * s)⁻¹) * (n : G)⁻¹ := by group
          _ = (g ^ 12) ^ kk := by rw [h2]; exact hnG
      · have hnz : z * (n : G) = (n : G) * z := (mem_centralizer_singleton_iff.1 n.2).symm
        have h : (n : G) * z⁻¹ * (n : G)⁻¹ = z⁻¹ := by
          have h' : (n : G) * z * (n : G)⁻¹ = z := by rw [← hnz]; group
          calc (n : G) * z⁻¹ * (n : G)⁻¹ = ((n : G) * z * (n : G)⁻¹)⁻¹ := by group
            _ = z⁻¹ := by rw [h']
        calc (n : G) * ((x : G) * s) * z * ((n : G) * ((x : G) * s))⁻¹
            = (n : G) * (((x : G) * s) * z * ((x : G) * s)⁻¹) * (n : G)⁻¹ := by group
          _ = z⁻¹ := by rw [hb1z]; exact h
    · exact ⟨(x : G) * s, k, hk1, hb1σ, hb1z⟩
  obtain ⟨b, kk, hkk, hbσ, hbz⟩ := key
  have hgeq : g = g ^ 12 * z⁻¹ := by rw [← hgz]; group
  have hconj : b * g * b⁻¹ = g ^ (12 * kk + 44) := by
    have h1 : b * g * b⁻¹ = (b * g ^ 12 * b⁻¹) * (b * z⁻¹ * b⁻¹) := by
      conv_lhs => rw [hgeq]
      group
    have h2 : b * z⁻¹ * b⁻¹ = z := by
      calc b * z⁻¹ * b⁻¹ = (b * z * b⁻¹)⁻¹ := by group
        _ = z := by rw [hbz, inv_inv]
    have h44 : g ^ 44 = z := by
      rw [show 44 = 11 * 4 by norm_num, pow_mul, hgz, show (4 : ℕ) = 3 + 1 by norm_num, pow_succ, hz3,
        one_mul]
    rw [h1, hbσ, h2, pow_add, pow_mul, h44]
  have hcop3 : Nat.Coprime (12 * kk + 44 - 1) 3 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 (by omega))
  have hcop11 : Nat.Coprime (12 * kk + 44 - 1) 11 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 (by omega))
  refine mem_commutatorSet_of_conj_pow (κ := 12 * kk + 44) (b := b) ?_ ?_ (by omega) hconj
  · rw [hg]; norm_num
  · rw [hg]; exact Nat.Coprime.mul_right hcop3 hcop11

end CFSG.LeanEval.Ore.LyR3.W33
