module

public import LeanEval.Ore.Sporadic.B3B.H5Prin
public import LeanEval.Ore.Sporadic.B3B.NineA9

/-!
# H5a: elements whose model image has `3`-part of order `≥ 9` and a nontrivial `3'`-part
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

/-- the further facts about `S` (order-9 elements) -/
structure SFacts : Prop where
  s3 : ∀ A : S, (∃ n : ℕ, A ^ (3 ^ n) = 1) → A ^ 9 = 1
  s1 : ∀ A : S, A ^ 9 = 1 → A ^ 3 ≠ 1 → ∃ d : S, d * A * d⁻¹ = A9 ∨ d * A * d⁻¹ = A9⁻¹
  s2 : ∀ A B : S, A ^ 9 = 1 → A ^ 3 ≠ 1 → B * A = A * B → Nat.Coprime (orderOf B) 3 → B ≠ 1 →
    B = negOne

theorem heis_cube_all (z : Heis frmA) : z ^ 3 = 1 := by
  have h3 : (3 : ZMod 3) = 0 := three_eq
  refine Heis.ext ?_ ?_
  · funext i
    simp only [pow_succ, pow_zero, one_mul, Heis.mul_def, Heis.one_def, Pi.add_apply]
    show 0 + z.v i + z.v i + z.v i = 0
    linear_combination (z.v i) * h3
  · simp only [pow_succ, pow_zero, one_mul, Heis.mul_def, Heis.one_def, frmA_B, Om_add_left, Om_self,
      Om_zero_left]
    linear_combination (z.a) * h3

theorem pow_tr_one (w : V) (n : ℕ) : (⟨w, 1⟩ : Mod) ^ n = ⟨(n : ZMod 3) • w, 1⟩ := by
  induction n with
  | zero => apply Mod.ext' <;> simp [Mod.one_def]
  | succ n ih =>
    rw [pow_succ, ih]
    apply Mod.ext'
    · simp [Mod.mul_def, act_one, add_smul]
    · simp [Mod.mul_def]

theorem Mod_pow_A (Y : Mod) (n : ℕ) : (Y ^ n).A = Y.A ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, Mod.mul_def, ih]

theorem act_negOne (v : V) : act negOne v = -v := by
  unfold act
  rw [negOne_val, Matrix.neg_mulVec, Matrix.one_mulVec]

variable {G : Type*} [Group G] [Finite G]

/-- the word for the order-9 element -/
structure S9Data (D : ConjData G) where
  s9 : G
  acts : D.Acts s9 ⟨0, A9⟩
  pow9 : s9 ^ 9 = 1

namespace Setup

variable {D : ConjData G} (hD : Setup D)

include hD

theorem pow9_of_tr {h : G} (hh : h ∈ D.Act) (v : V) (hv : D.psi (h ^ 3) = ⟨v, 1⟩) : h ^ 9 = 1 := by
  have hy : h ^ 3 ∈ D.Act := D.Act.pow_mem hh 3
  have hp : D.psi (D.φ ⟨v, 0⟩) = D.psi (h ^ 3) := by rw [D.psi_phi, hv]
  obtain ⟨j, hj⟩ := hD.lift_unique (hD.phi_mem_Act _) hy hp
  have e : h ^ 3 = D.φ (⟨v, 0⟩ * Heis.cen (j : ZMod 3)) := by
    rw [hj, map_mul, ConjData.phi_cen, ← ConjData.t_zpow_eq]
  have : h ^ 9 = (h ^ 3) ^ 3 := by rw [← pow_mul]
  rw [this, e, ← map_pow D.φ, heis_cube_all, map_one]

/-- elements `s` with `ψ s = ⟨0,A9^±⟩` have `ψ`-fibre of exponent 9 -/
theorem pow9_of_acts {s : G} (hs : D.Acts s ⟨0, A9⟩) (h9 : s ^ 9 = 1) {h : G} (hh : h ∈ D.Act)
    (hp : D.psi h = ⟨0, A9⟩) : h ^ 9 = 1 := by
  obtain ⟨j, hj⟩ := hD.lift_unique ⟨_, hs⟩ hh (by rw [D.psi_eq hs, hp])
  have htj : Commute s (D.t ^ j) := Commute.zpow_right (hD.t_central ⟨_, hs⟩) j
  have : (D.t ^ j) ^ 9 = 1 := by
    have h3 : (D.t ^ j) ^ 3 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, D.t_cube, one_zpow]
    calc (D.t ^ j) ^ 9 = ((D.t ^ j) ^ 3) ^ 3 := by rw [← pow_mul]
      _ = 1 := by rw [h3, one_pow]
  rw [hj, htj.mul_pow, h9, this, mul_one]

end Setup

end CFSG.LeanEval.Ore.B3B
