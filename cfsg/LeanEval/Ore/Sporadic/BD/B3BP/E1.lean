module

public import LeanEval.Ore.Sporadic.BD.B3BP.Conj
public import LeanEval.Ore.Sporadic.B.SlpB3.JFact
public import LeanEval.Ore.Sporadic.BD.ZBClass

/-!
# B-3B: the involution lift `j0w` (piece `E1`)

The element `j0` of the stabiliser is lifted along the words `j0Word` to `j0w ∈ B`, shown to be an
involution of matrix rank `2048` (so conjugate to the class `zB` of 2B), proving `E1Stmt D0`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.BD.B3B

open CFSG.LeanEval.Ore.B3B CFSG.Blueprint.NativeSporadic CFSG.LeanEval.Ore.SlpB3
  CFSG.Monster.B CFSG.Monster.B.Pinned

/-- the vector `w` with `φ⟨w,1⟩ = x₃² x₅² x₆² x₇² t²` -/
@[expose] def j0Vec : V := ![0, 0, 0, 2, 0, 2, 2, 2]

/-- the word in `m₀, m₁` with image `j̄₀` in `S` -/
@[expose] def j0Word : List (Fin 2) :=
  [0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0]

/-- Extensionality for `Mod` elements via the vector and matrix components. -/
theorem mod_ext' (a b : Mod) (hu : a.u = b.u)
    (hA : ((a.A : S) : GL (Fin 8) (ZMod 3)).1 = ((b.A : S) : GL (Fin 8) (ZMod 3)).1) : a = b := by
  cases a; cases b
  simp only at hu hA
  subst hu
  have : (_ : S) = _ := Subtype.ext (Units.ext hA)
  rw [this]

/-- The element `⟨j0Vec, 1⟩ · (word product)` equals `j0` (kernel-checked). -/
theorem j0_mod_eq :
    (⟨j0Vec, 1⟩ : Mod) *
      (j0Word.map (fun i => (⟨vB i, genS i⟩ : Mod))).prod = j0 := by
  refine mod_ext' _ _ ?_ ?_
  · decide +kernel
  · decide +kernel

/-- `D0.Acts` is compatible with products along a word in `m₀, m₁`. -/
theorem acts_word (l : List (Fin 2)) :
    D0.Acts (l.map D0.n).prod (l.map (fun i => (⟨D0.v i, genS i⟩ : Mod))).prod := by
  induction l with
  | nil => simpa using D0.acts_one
  | cons i l ih => simpa using (D0.acts_n i).mul ih

/-- The `D0.φ`-image of `⟨j0Vec, 1⟩`. -/
theorem phi_j0Vec : D0.φ ⟨j0Vec, 1⟩ = x3B ^ 2 * x5B ^ 2 * x6B ^ 2 * x7B ^ 2 * tB ^ 2 := by
  unfold D0 conjB
  rw [conjDataOfRel_phi_apply]
  have e0 : (j0Vec 0).val = 0 := by decide
  have e1 : (j0Vec 1).val = 0 := by decide
  have e2 : (j0Vec 2).val = 0 := by decide
  have e3 : (j0Vec 3).val = 2 := by decide
  have e4 : (j0Vec 4).val = 0 := by decide
  have e5 : (j0Vec 5).val = 2 := by decide
  have e6 : (j0Vec 6).val = 2 := by decide
  have e7 : (j0Vec 7).val = 2 := by decide
  have et : (1 + qC j0Vec).val = 2 := by decide
  simp [e0, e1, e2, e3, e4, e5, e6, e7, et, xB]

/-- the lift `j0w` of `j0` -/
@[expose] noncomputable def j0w : B := D0.φ ⟨j0Vec, 1⟩ * (j0Word.map D0.n).prod

/-- `j0w` is the explicit matrix element `j0wB`. -/
theorem j0w_eq : j0w = j0wB := by
  unfold j0w j0wB
  rw [phi_j0Vec]
  simp only [j0Word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl

/-- `D0.v` is the explicit vector pair `vB`. -/
theorem D0_v : D0.v = vB := rfl

/-- `j0w` acts as `j0`. -/
theorem j0w_acts : D0.Acts j0w j0 := by
  have h := (D0.acts_phi ⟨j0Vec, 1⟩).mul (acts_word j0Word)
  rw [D0_v, j0_mod_eq] at h
  exact h

/-- `j0wB ^ 2 = 1`. -/
theorem j0wB_sq : j0wB ^ 2 = 1 := by
  refine bMat_injective ?_
  rw [map_pow, map_one, bMat_j0wB, sq]
  exact e_Jsq

/-- `rank (j0wB - 1) = 2048`. -/
theorem j0wB_rank : Matrix.rank ((j0wB).val.val - 1) = 2048 := by
  change Matrix.rank (bMat j0wB - 1) = _
  rw [bMat_j0wB]; exact rank_J

/-- `j0wB ≠ 1`. -/
theorem j0wB_ne_one : j0wB ≠ 1 := by
  intro h
  have := j0wB_rank
  rw [h] at this
  simp at this

/-- `j0wB` is conjugate to `zB` (class 2B). -/
theorem j0wB_isConj : IsConj j0wB Sporadic.Local.BA.zB :=
  CFSG.LeanEval.Ore.BD.isConj_zB_of_babyInv_one
    (CFSG.Monster.Existence.babyInv_one_of_rank_2048
      (orderOf_eq_prime j0wB_sq j0wB_ne_one) j0wB_rank)

/-- B-3B piece `E1Stmt` for the data `D0` (`BD/B3BP/Conj.lean`) -/
theorem E1_D0 : E1Stmt D0 :=
  ⟨j0w, j0w_acts, j0w_eq ▸ j0wB_isConj⟩

end CFSG.LeanEval.Ore.BD.B3B
