module

public import LeanEval.Ore.Lie.GLCore.BaseTbl

/-!
# `base_three_odd`: table checker

For `A ∈ SL₃(𝔽₃)` (up to rational canonical form) a list of witness factorisations `A = B * E`
(`B`, `E⁻¹` of characteristic polynomial `(X²+X-1)(X+1)`) whose side conditions jointly cover every
`(c0, r0)`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial CFSG.LeanEval.Ore CFSG.LeanEval.Ore.RCF

/-- decode a matrix from a flat row-major list -/
@[expose] def matF (n : ℕ) (l : List ℕ) : Matrix (Fin n) (Fin n) F3 :=
  Matrix.of fun i j => ((l.getD (i * n + j) 0 : ℕ) : F3)

/-- decode a vector -/
@[expose] def vecF (n : ℕ) (l : List ℕ) : Fin n → F3 := fun i => ((l.getD i 0 : ℕ) : F3)

structure Wit where
  B : List ℕ
  Bi : List ℕ
  v : List ℕ
  K1 : List ℕ
  w : List ℕ
  K2 : List ℕ
  u : List ℕ
  s : List ℕ
  p1 : List ℕ
  p2 : List ℕ

inductive OEntry
  | skip
  | rk1 (u v : List ℕ)
  | good (Ai : List ℕ) (ws : List Wit)

@[expose] def fCoef : List ℤ := [-1, 0, 2, 1]
@[expose] def phiCoef : List ℤ := [-1, 1, 1]

@[expose] def witOK (Ai : Matrix (Fin 3) (Fin 3) F3) (w : Wit) : Bool :=
  decide (matF 3 w.B * matF 3 w.Bi = 1 ∧ evalM (matF 3 w.B) fCoef = 0 ∧
    evalM (Ai * matF 3 w.B) fCoef = 0 ∧
    krylovMat (matF 3 w.B) (vecF 3 w.v) * matF 3 w.K1 = 1 ∧
    krylovMat (Ai * matF 3 w.B) (vecF 3 w.w) * matF 3 w.K2 = 1 ∧
    evalM (matF 3 w.B) phiCoef = vecMulVec (vecF 3 w.u) (vecF 3 w.s) ∧
    evalM (Ai * matF 3 w.B) phiCoef *ᵥ vecF 3 w.p1 = 0 ∧
    evalM (Ai * matF 3 w.B) phiCoef *ᵥ vecF 3 w.p2 = 0)

@[expose] def condW (w : Wit) (c0 r0 : Fin 3 → F3) : Bool :=
  (([0, 1, 2] : List F3).all fun k => decide (c0 ≠ k • vecF 3 w.u)) &&
    decide (r0 ⬝ᵥ vecF 3 w.p1 ≠ 0 ∨ r0 ⬝ᵥ vecF 3 w.p2 ≠ 0)

@[expose] def vecs3 : List (Fin 3 → F3) := (allListsO 3).map fun l => fun i => l.getD i 0

@[expose] def coverOK (ws : List Wit) : Bool :=
  vecs3.all fun c0 => vecs3.all fun r0 =>
    decide (c0 = 0) || decide (r0 = 0) || ws.any fun w => condW w c0 r0

@[expose] def validO (L : List (List F3)) : OEntry → Bool
  | .skip => decide ((bdMat L 3).det ≠ 1)
  | .rk1 u v => decide (bdMat L 3 ≠ 1 ∧ bdMat L 3 - 1 = vecMulVec (vecF 3 u) (vecF 3 v))
  | .good Ai ws => decide (bdMat L 3 * matF 3 Ai = 1) && ws.all (witOK (matF 3 Ai)) && coverOK ws

@[expose] def checkAllO : List (List (List F3)) → List OEntry → Bool
  | [], [] => true
  | L :: Ls, t :: ts => validO L t && checkAllO Ls ts
  | _, _ => false

theorem checkAllO_sound : ∀ (Ls : List (List (List F3))) (ts : List OEntry),
    checkAllO Ls ts = true → ∀ L ∈ Ls, ∃ t, validO L t = true
  | [], [], _, L, hL => by simp at hL
  | [], _ :: _, h, _, _ => by simp [checkAllO] at h
  | _ :: _, [], h, _, _ => by simp [checkAllO] at h
  | L' :: Ls, t :: ts, h, L, hL => by
    simp only [checkAllO, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hL with rfl | hL
    · exact ⟨t, h.1⟩
    · exact checkAllO_sound Ls ts h.2 L hL

theorem mem_vecs3 (c : Fin 3 → F3) : c ∈ vecs3 := by
  simp only [vecs3, List.mem_map]
  refine ⟨[c 0, c 1, c 2], ?_, ?_⟩
  · have := mem_allListsO [c 0, c 1, c 2]
    simpa using this
  · funext i; fin_cases i <;> rfl

end CFSG.LeanEval.Ore.GLCore
