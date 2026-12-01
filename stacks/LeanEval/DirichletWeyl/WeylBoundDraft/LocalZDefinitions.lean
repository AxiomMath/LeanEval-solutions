module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumFourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.LocalZ

open Complex CompleteCharacterSumFourier

abbrev Index := (ℕ × ℕ) × (ℕ × ℕ)

def exponents (n : Index) : Fin 4 → ℕ := ![n.1.1,n.1.2,n.2.1,n.2.2]

/-- The exact exponent restriction (p^a₁,p^d)=1 in the local Euler series. -/
def Allowed (n : Index) : Prop := n.1.1 = 0 ∨ n.2.2 = 0

instance (n : Index) : Decidable (Allowed n) := inferInstanceAs (Decidable (_ ∨ _))

theorem allowed_iff_coprime {p : ℕ} (hp : p.Prime) (n : Index) :
    Allowed n ↔ (p^n.1.1).Coprime (p^n.2.2) := by
  by_cases ha : n.1.1 = 0
  · simp [Allowed,ha]
  by_cases hd : n.2.2 = 0
  · simp [Allowed,hd]
  simp [Allowed,ha,hd,Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero ha),
    Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hd),Nat.coprime_self,hp.ne_one]

/-- A unimodular twist times the exact prime-power complex Dirichlet weight. -/
noncomputable def factor (p : ℕ) (η : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  η n * (p : ℂ)^(-(n : ℂ)*s)

noncomputable def weight (p : ℕ) (η : Fin 4 → ℕ → ℂ) (s : Fin 4 → ℂ) (n : Index) : ℂ :=
  factor p (η 0) (s 0) n.1.1 * factor p (η 1) (s 1) n.1.2 *
  factor p (η 2) (s 2) n.2.1 * factor p (η 3) (s 3) n.2.2

/-- Actual Section7 local summand, with the genuine Hhat coefficient. -/
noncomputable def term {p : ℕ} [NeZero p] (k : ℕ)
    (ψ χ : DirichletCharacter ℂ (p^k)) (η : Fin 4 → ℕ → ℂ) (s : Fin 4 → ℂ) (n : Index) : ℂ :=
  if Allowed n then Hhat ψ χ ((p : ZMod (p^k))^n.1.1) ((p : ZMod (p^k))^n.1.2)
    ((p : ZMod (p^k))^n.2.1) (p^n.2.2) * weight p η s n else 0

noncomputable def series {p : ℕ} [NeZero p] (k : ℕ)
    (ψ χ : DirichletCharacter ℂ (p^k)) (η : Fin 4 → ℕ → ℂ) (s : Fin 4 → ℂ) : ℂ :=
  ∑' n : Index, term k ψ χ η s n

end DirichletWeylBound.LocalZ
