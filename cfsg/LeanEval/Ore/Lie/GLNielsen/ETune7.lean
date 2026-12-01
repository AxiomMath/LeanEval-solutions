module

public import LeanEval.Ore.Lie.GLNielsen.ETune6

/-!
# Injectivity of `Lone`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {s : ℕ} [NeZero s]
  {U : Matrix (Fin s) (Fin s) K} {m : ℕ}

theorem Lone_injective (hU : ∀ i j : Fin s, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0)
    (hm : 0 < m) (hms : m < s) : Function.Injective (Lone U m hms) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ζ hζ
  have hN := regUp_N0f (m := m) hU hd
  have hz : ∀ σ : Fin s, ¬ (σ.val + 1 < m) → ζ σ = 0 := by
    intro σ hσ
    have := congrFun hζ σ
    simpa [Lone, hσ] using this
  by_contra hne
  have hm2 : 2 ≤ m := by
    by_contra h
    apply hne
    funext σ
    exact hz σ (by omega)
  set N := N0f U m with hNdef
  have hsupp : SuppLT (m - 1) ζ := fun i hi => hz i (by omega)
  have hex : ∃ a, (N ^ (a + 1)) *ᵥ ζ = 0 := by
    refine ⟨m - 2, ?_⟩
    have := hN.suppLT_pow hsupp (m - 1)
    rw [Nat.sub_self] at this
    have e : m - 2 + 1 = m - 1 := by omega
    rw [e]; exact suppLT_zero_iff.1 this
  set ℓ := Nat.find hex with hℓdef
  have hℓ : (N ^ (ℓ + 1)) *ᵥ ζ = 0 := Nat.find_spec hex
  have hℓle : ℓ ≤ m - 2 := Nat.find_min' hex (by
    have := hN.suppLT_pow hsupp (m - 1)
    rw [Nat.sub_self] at this
    have e : m - 2 + 1 = m - 1 := by omega
    rw [e]; exact suppLT_zero_iff.1 this)
  have hu0 : (N ^ ℓ) *ᵥ ζ ≠ 0 := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · rw [h0]; simpa using hne
    · obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
      rw [hℓ']
      exact fun h => Nat.find_min hex (show ℓ' < ℓ by omega) h
  have hztζ : zt m ζ = ζ := by
    funext i
    by_cases h : i.val + 1 < m
    · simp [zt, h]
    · simp [zt, h, hz i h]
  have hσ : ℓ < s := by omega
  have key := congrFun hζ ⟨ℓ, hσ⟩
  simp only [Lone, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at key
  rw [if_pos (show ℓ + 1 < m by omega), hztζ] at key
  have hk : 1 ≤ s - m := by omega
  rw [Finset.sum_eq_single (s - m - 1)] at key
  · have e : s - m + ℓ - 1 - (s - m - 1) = ℓ := by omega
    rw [e] at key
    have hc : kap N (s - m - 1) ⟨m, hms⟩ ≠ 0 := by
      have := kap_lead hN (s - m - 1) (by omega)
      have e2 : (⟨s - 1 - (s - m - 1), by omega⟩ : Fin s) = ⟨m, hms⟩ := Fin.ext (by simp only; omega)
      rw [e2] at this; exact this
    have hker : N *ᵥ ((N ^ ℓ) *ᵥ ζ) = 0 := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']; exact hℓ
    exact mul_ne_zero hc (rfix_dot_of_ker hU hd hm hu0 hker) key
  · intro b hb hne'
    have hb' := Finset.mem_range.1 hb
    by_cases hbk : s - m ≤ b
    · rw [kap_apply_m_eq_zero hN hm hms hbk, zero_mul]
    · have : (N ^ (s - m + ℓ - 1 - b)) *ᵥ ζ = 0 := by
        have e : s - m + ℓ - 1 - b = (s - m + ℓ - 1 - b - (ℓ + 1)) + (ℓ + 1) := by omega
        rw [e, pow_add, ← Matrix.mulVec_mulVec, hℓ, Matrix.mulVec_zero]
      rw [this, dotProduct_zero, mul_zero]
  · intro h
    exfalso; apply h
    exact Finset.mem_range.2 (by omega)

end CFSG.LeanEval.Ore.GLNielsen
