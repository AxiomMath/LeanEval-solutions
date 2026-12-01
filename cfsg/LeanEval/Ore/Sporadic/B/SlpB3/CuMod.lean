module

public import LeanEval.Ore.Sporadic.B.SlpB3.Fact
public import LeanEval.Ore.Sporadic.B3B.H5Cube

/-!
# Cube words: the `Mod`-side computation

`s_i = φ(u_i) · (word in m₀, m₁)` acts on `φ(Heis)` as `⟨0, rep_i⟩`.
-/

public section

namespace CFSG.LeanEval.Ore.SlpB3

open CFSG.LeanEval.Ore.B3B CFSG.Blueprint.NativeSporadic

section gen

variable {G : Type*} [Group G] (D : ConjData G)

/-- letters `0,1,2,3 ↦ n₀, n₁, n₀⁻¹, n₁⁻¹` in `G` -/
@[expose] def ltrB : ℕ → G
  | 0 => D.n 0
  | 1 => D.n 1
  | 2 => (D.n 0)⁻¹
  | _ => (D.n 1)⁻¹

/-- the same letters in `Mod` -/
@[expose] def ltrM : ℕ → Mod
  | 0 => ⟨D.v 0, genS 0⟩
  | 1 => ⟨D.v 1, genS 1⟩
  | 2 => (⟨D.v 0, genS 0⟩ : Mod)⁻¹
  | _ => (⟨D.v 1, genS 1⟩ : Mod)⁻¹

theorem acts_ltr (l : ℕ) : D.Acts (ltrB D l) (ltrM D l) := by
  match l with
  | 0 => exact D.nacts 0
  | 1 => exact D.nacts 1
  | 2 => exact ConjData.Acts.inv (D.nacts 0)
  | _ + 3 => exact ConjData.Acts.inv (D.nacts 1)

/-- left-to-right word evaluation -/
@[expose] def wordB (c : G) (w : List ℕ) : G := w.foldl (fun a l => a * ltrB D l) c
@[expose] def wordM (c : Mod) (w : List ℕ) : Mod := w.foldl (fun a l => a * ltrM D l) c

theorem acts_word {c : G} {X : Mod} (h : D.Acts c X) (w : List ℕ) :
    D.Acts (wordB D c w) (wordM D X w) := by
  induction w generalizing c X with
  | nil => exact h
  | cons l w ih => exact ih (ConjData.Acts.mul h (acts_ltr D l))

/-- the cube word `φ(u) · w` -/
@[expose] def sWord (u : V) (w : List ℕ) : G := wordB D (D.φ ⟨u, 0⟩) w

theorem acts_sWord (u : V) (w : List ℕ) : D.Acts (sWord D u w) (wordM D ⟨u, 1⟩ w) :=
  acts_word D (D.acts_phi ⟨u, 0⟩) w

/-- digit-side vector of a letter -/
@[expose] def vLd (v : Fin 2 → V) : ℕ → V
  | 0 => v 0
  | 1 => v 1
  | 2 => -(toMat GD0i).mulVec (v 0)
  | _ => -(toMat GD1i).mulVec (v 1)

/-- one step of the digit-side computation of `wordM` -/
@[expose] def stepM (v : Fin 2 → V) (p : V × Dg) (l : ℕ) : V × Dg :=
  (p.1 + (toMat p.2).mulVec (vLd v l), mulD p.2 (packRows (gdig l)))

theorem act_eq_toMat {X : Dg} {A : S} (h : RepS X A) (w : V) : act A w = (toMat X).mulVec w := by
  unfold act; rw [h.2]

theorem ltrM_eq (l : ℕ) : ltrM D l = ⟨vLd D.v l, letter l⟩ := by
  match l with
  | 0 => rfl
  | 1 => rfl
  | 2 => 
    show (⟨D.v 0, gL0⟩ : Mod)⁻¹ = _
    rw [Mod.inv_def, act_eq_toMat RepS_gL0i]; rfl
  | _ + 3 =>
    show (⟨D.v 1, gL1⟩ : Mod)⁻¹ = _
    rw [Mod.inv_def, act_eq_toMat RepS_gL1i]; rfl

theorem wordM_eval (w : List ℕ) : ∀ {X : Dg} {A : S} (v : V), RepS X A →
    wordM D ⟨v, A⟩ w = ⟨(w.foldl (stepM D.v) (v, X)).1, A * wordS w⟩ ∧
      RepS (w.foldl (stepM D.v) (v, X)).2 (A * wordS w) := by
  induction w with
  | nil => intro X A v h; simpa [wordM, wordS] using h
  | cons l w ih =>
    intro X A v h
    have h1 : RepS (stepM D.v (v, X) l).2 (A * letter l) :=
      RepS_mul h (RepS_letter l)
    have := ih (stepM D.v (v, X) l).1 h1
    have e : wordM D ⟨v, A⟩ (l :: w) = wordM D ⟨(stepM D.v (v, X) l).1, A * letter l⟩ w := by
      simp only [wordM, List.foldl_cons]
      rw [ltrM_eq, Mod.mul_def]
      simp only [stepM, act_eq_toMat h]
    simp only [wordS, List.map_cons, List.prod_cons] at this ⊢
    rw [e]
    simpa [mul_assoc, List.foldl_cons] using this

end gen

@[expose] def u0 : V := ![2, 2, 1, 2, 0, 0, 2, 2]
@[expose] def u2 : V := ![0, 2, 1, 0, 0, 2, 1, 0]
@[expose] def u3 : V := ![2, 2, 2, 2, 1, 1, 1, 1]

theorem fold0 : (repW0.foldl (stepM vB) (u0, idD)).1 = 0 := by decide +kernel
theorem fold2 : (repW2.foldl (stepM vB) (u2, idD)).1 = 0 := by decide +kernel
theorem fold3 : (repW3.foldl (stepM vB) (u3, idD)).1 = 0 := by decide +kernel

theorem conjB_v : conjB.v = vB := rfl

theorem mod_of {u : V} {w : List ℕ} (h : (w.foldl (stepM vB) (u, idD)).1 = 0) :
    wordM conjB ⟨u, 1⟩ w = ⟨0, wordS w⟩ := by
  have := (wordM_eval conjB w u RepS_one).1
  rw [one_mul, conjB_v, h] at this
  exact this

theorem acts0 : conjB.Acts (sWord conjB u0 repW0) ⟨0, rep0⟩ := by
  have := acts_sWord conjB u0 repW0
  rwa [mod_of fold0] at this
theorem acts2 : conjB.Acts (sWord conjB u2 repW2) ⟨0, rep2⟩ := by
  have := acts_sWord conjB u2 repW2
  rwa [mod_of fold2] at this
theorem acts3 : conjB.Acts (sWord conjB u3 repW3) ⟨0, rep3⟩ := by
  have := acts_sWord conjB u3 repW3
  rwa [mod_of fold3] at this

end CFSG.LeanEval.Ore.SlpB3
