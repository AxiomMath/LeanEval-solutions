module

public import LeanEval.Ore.Lie.GLNielsen.ETune2

/-!
# The coefficients `ρ_t` of the perturbed matrix
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {s : ℕ} [NeZero s]

/-- `v` vanishes at all indices `≥ q` -/
@[expose] def SuppLT (q : ℕ) (v : Fin s → K) : Prop := ∀ i : Fin s, q ≤ i.val → v i = 0

variable {N : Matrix (Fin s) (Fin s) K}

theorem suppLT_zero_iff {v : Fin s → K} : SuppLT 0 v ↔ v = 0 :=
  ⟨fun h => funext fun i => h i (Nat.zero_le _), fun h i _ => by rw [h]; rfl⟩

theorem RegUp.suppLT_mulVec (hN : RegUp N) {q : ℕ} {v : Fin s → K} (hv : SuppLT (q + 1) v) :
    SuppLT q (N *ᵥ v) := by
  cases q with
  | zero =>
    rw [suppLT_zero_iff]
    exact hN.mulVec_eq_zero (fun i hi => hv i (by omega))
  | succ q => exact hN.supp_succ (fun i hi => hv i (by omega))

theorem RegUp.suppLT_pow (hN : RegUp N) {q : ℕ} {v : Fin s → K} (hv : SuppLT q v) :
    ∀ c : ℕ, SuppLT (q - c) ((N ^ c) *ᵥ v) := by
  intro c
  induction c with
  | zero => simpa using hv
  | succ c ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    by_cases h : q - c = 0
    · have : (N ^ c) *ᵥ v = 0 := suppLT_zero_iff.1 (by rwa [h] at ih)
      rw [this, Matrix.mulVec_zero]; intro i _; rfl
    · have e : q - c = (q - (c + 1)) + 1 := by omega
      rw [e] at ih
      exact hN.suppLT_mulVec ih

theorem dotProduct_evm (m : ℕ) (hm : m < s) (w : Fin s → K) :
    evm K s m ⬝ᵥ w = w ⟨m, hm⟩ := by
  simp only [dotProduct, evm]
  rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin s)]
  · simp
  · intro j _ hj
    have : j.val ≠ m := fun h => hj (Fin.ext h)
    simp [this]
  · simp

end CFSG.LeanEval.Ore.GLNielsen
