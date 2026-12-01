module

public import LeanEval.Ore.Sporadic.B3B.H5Psi
public import LeanEval.Ore.Sporadic.B3B.NineS

/-!
# H4 (model side): words in `n₀, n₁, φ(Heis)` and their action

A word `w : List ℕ` (letters `0,1` = `n₀, n₁`, `2,3` = their inverses) evaluates to `wG D w : G` and acts as
`wM D w : Mod`; whatever the vectors `D.v i` are, `liftE D X w` (a correction by `φ⟨X.u - (wM D w).u, 0⟩`) acts as
`X` as soon as the `S`-part of `w` is `X.A`.
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

variable {G : Type*} [Group G]

/-- the letter `n_i` or `n_i⁻¹` -/
@[expose] def nlet (D : ConjData G) : ℕ → G
  | 0 => D.n 0
  | 1 => D.n 1
  | 2 => (D.n 0)⁻¹
  | _ => (D.n 1)⁻¹

/-- its model image -/
@[expose] def mlet (D : ConjData G) : ℕ → Mod
  | 0 => ⟨D.v 0, gL0⟩
  | 1 => ⟨D.v 1, gL1⟩
  | 2 => (⟨D.v 0, gL0⟩ : Mod)⁻¹
  | _ => (⟨D.v 1, gL1⟩ : Mod)⁻¹

@[expose] def wG (D : ConjData G) (w : List ℕ) : G := (w.map (nlet D)).prod
@[expose] def wM (D : ConjData G) (w : List ℕ) : Mod := (w.map (mlet D)).prod

theorem acts_nlet (D : ConjData G) (l : ℕ) : D.Acts (nlet D l) (mlet D l) := by
  match l with
  | 0 => exact D.nacts 0
  | 1 => exact D.nacts 1
  | 2 => exact ConjData.Acts.inv (D.nacts 0)
  | l + 3 => exact ConjData.Acts.inv (D.nacts 1)

theorem acts_wG (D : ConjData G) (w : List ℕ) : D.Acts (wG D w) (wM D w) := by
  induction w with
  | nil => exact D.acts_one
  | cons l w ih =>
    simp only [wG, wM, List.map_cons, List.prod_cons] at ih ⊢
    exact ConjData.Acts.mul (acts_nlet D l) ih

theorem wM_A (D : ConjData G) (w : List ℕ) : (wM D w).A = wordS w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [wM, wordS, List.map_cons, List.prod_cons] at ih ⊢
    show (mlet D l).A * (List.map (mlet D) w).prod.A = _
    rw [ih]
    congr 1
    match l with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | l + 3 => rfl

/-- the lift of `X` along the word `w`: correct the translation part by `φ⟨δ, 0⟩` -/
@[expose] def liftE (D : ConjData G) (X : Mod) (w : List ℕ) : G :=
  D.φ ⟨X.u - (wM D w).u, 0⟩ * wG D w

theorem acts_liftE (D : ConjData G) {X : Mod} {w : List ℕ} (hw : wordS w = X.A) :
    D.Acts (liftE D X w) X := by
  have h := ConjData.Acts.mul (D.acts_phi ⟨X.u - (wM D w).u, 0⟩) (acts_wG D w)
  have e : (⟨X.u - (wM D w).u, 1⟩ : Mod) * wM D w = X := by
    apply Mod.ext'
    · simp [Mod.mul_def, act_one]
    · simp [Mod.mul_def, wM_A, hw]
  rw [e] at h
  exact h

end CFSG.LeanEval.Ore.B3B.H3a
