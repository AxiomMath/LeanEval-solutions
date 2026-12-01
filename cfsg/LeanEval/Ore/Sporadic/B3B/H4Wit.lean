module

public import LeanEval.Ore.Sporadic.B3B.H4Twist

/-!
# H4 (model side): the `W3` and `W9` witnesses from commutator pairs in `Mod`

* `W9_of_pairs`: if every `W ∈ Wset` is a commutator `⁅A, B⁆` in `Mod`, then `W9Data D` (for any `D`).
* `W3_of_pairs`: if every `⟨0, hrep c⟩` is a commutator `⁅A, B⁆` in `Mod` with `B.A` fixing some `z₀` with `Om B.u z₀ ≠ 0`,
  and `⟨0, hrep c⟩` has order prime to `3`, then (given `Setup D`) `W3Data D`.
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.B3B.H4

open scoped Matrix commutatorElement

variable {G : Type*} [Group G] [Finite G] {D : ConjData G}

theorem acts_comm {a b : G} {A B : Mod} (ha : D.Acts a A) (hb : D.Acts b B) : D.Acts ⁅a, b⁆ ⁅A, B⁆ := by
  simp only [commutatorElement_def]
  exact ((ha.mul hb).mul ha.inv).mul hb.inv

noncomputable def W9_of_pairs (h : ∀ W ∈ Wset, ∃ A B : Mod, ⁅A, B⁆ = W) : W9Data D := by
  refine ⟨fun W hW => ?_⟩
  obtain ⟨A, B, hAB⟩ := h W hW
  obtain ⟨a, ha⟩ := D.exists_acts_all A
  obtain ⟨b, hb⟩ := D.exists_acts_all B
  exact ⟨⁅a, b⁆, ⟨a, b, rfl⟩, hAB ▸ acts_comm ha hb⟩

theorem acts_t_pow (n : ℕ) : D.Acts (D.t ^ n) 1 := by
  induction n with
  | zero => rw [pow_zero]; exact D.acts_one
  | succ n ih =>
    have := ih.mul D.t_acts
    rw [mul_one] at this
    rw [pow_succ]; exact this

theorem solve_lin3 : ∀ m : ZMod 3, m ≠ 0 → ∀ k r : ZMod 3, ∃ c : ZMod 3, c * m + k = r := by decide

noncomputable def W3_of_pairs (hD : Setup D)
    (hP : ∀ c : Fin 3, ∃ A B : Mod, ⁅A, B⁆ = ⟨0, hrep c⟩ ∧
      ∃ z₀ : V, act B.A z₀ = z₀ ∧ Om B.u z₀ ≠ 0)
    (hord : ∀ c : Fin 3, Nat.Coprime (orderOf (⟨0, hrep c⟩ : Mod)) 3) : W3Data D := by
  have key : ∀ (c : Fin 3) (σ : Bool), ∃ w : G, w ∈ commutatorSet G ∧ D.Acts w ⟨0, hrep c⟩ ∧
      w ^ orderOf (⟨0, hrep c⟩ : Mod) =
        D.t ^ ((if σ then (1 : ℤ) else -1) * (orderOf (⟨0, hrep c⟩ : Mod) : ℤ)) := by
    intro c σ
    obtain ⟨A, B, hAB, z₀, hz, hom⟩ := hP c
    obtain ⟨a, ha⟩ := D.exists_acts_all A
    obtain ⟨b, hb⟩ := D.exists_acts_all B
    set W : Mod := ⟨0, hrep c⟩ with hW
    set M : ℕ := orderOf W with hM
    have hw0 : D.Acts ⁅a, b⁆ W := hAB ▸ acts_comm ha hb
    have hw0A : ⁅a, b⁆ ∈ D.Act := ⟨W, hw0⟩
    -- `w0 ^ M ∈ ⟨t⟩`
    have hk : D.psi (⁅a, b⁆ ^ M) = 1 := by
      rw [D.psi_pow hw0A, D.psi_eq hw0, hM, pow_orderOf_eq_one]
    obtain ⟨k, hk'⟩ := hD.pow_of_ker (D.Act.pow_mem hw0A M) hk
    have hM3 : (M : ZMod 3) ≠ 0 := by
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 (hord c).symm h
    obtain ⟨c₀, hc₀⟩ := solve_lin3 _ hM3 (k : ZMod 3) (((if σ then (1 : ℤ) else -1 : ℤ) : ZMod 3) * M)
    refine ⟨D.t ^ (c₀.val) * ⁅a, b⁆, ?_, ?_, ?_⟩
    · have := comm_all_lifts D ha hb hz hom (c₀.val : ℤ)
      rwa [zpow_natCast] at this
    · have h1 := (acts_t_pow (D := D) c₀.val).mul hw0
      rwa [one_mul] at h1
    · have hcomm : Commute (D.t ^ c₀.val) ⁅a, b⁆ :=
        (Commute.pow_left (hD.t_central hw0A).symm _)
      rw [hcomm.mul_pow, hk', ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
      rw [D.t_zpow_eq, D.t_zpow_eq (((if σ then (1 : ℤ) else -1) * (M : ℤ)))]
      congr 1
      congr 1
      push_cast
      rw [ZMod.natCast_zmod_val]
      push_cast at hc₀ ⊢
      linear_combination hc₀
  choose w hw1 hw2 hw3 using key
  exact ⟨w, hw1, hw2, hw3⟩

end CFSG.LeanEval.Ore.B3B.H4
