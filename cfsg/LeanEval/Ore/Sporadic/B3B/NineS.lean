module

public import LeanEval.Ore.Sporadic.B3B.NineCode

/-!
# 9-layer: digit-list representatives of elements of `S`, generator words
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

@[expose] def GD0 : Dg := [[1, 0, 0, 2, 1, 0, 0, 2], [0, 2, 2, 0, 0, 2, 2, 0], [1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 2, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [0, 1, 1, 0, 0, 2, 2, 0], [0, 0, 0, 0, 2, 0, 0, 2], [0, 0, 0, 0, 0, 2, 1, 0]]
@[expose] def GD0i : Dg := [[1, 0, 2, 0, 2, 0, 0, 0], [0, 2, 0, 2, 0, 1, 0, 0], [0, 2, 0, 1, 0, 1, 0, 0], [2, 0, 2, 0, 1, 0, 0, 0], [1, 0, 0, 0, 1, 0, 1, 0], [0, 2, 0, 0, 0, 2, 0, 1], [0, 2, 0, 0, 0, 2, 0, 2], [2, 0, 0, 0, 2, 0, 1, 0]]
@[expose] def GD1 : Dg := [[0, 1, 1, 2, 2, 1, 0, 1], [0, 2, 1, 2, 1, 2, 0, 1], [2, 2, 1, 0, 1, 0, 1, 1], [2, 2, 2, 0, 1, 0, 2, 2], [1, 1, 0, 1, 0, 2, 1, 1], [2, 2, 0, 1, 0, 1, 1, 1], [1, 0, 1, 2, 1, 2, 2, 0], [1, 0, 2, 1, 1, 2, 1, 0]]
@[expose] def GD1i : Dg := [[0, 0, 1, 1, 1, 2, 2, 2], [2, 1, 2, 2, 2, 1, 0, 0], [1, 1, 2, 1, 0, 0, 2, 1], [1, 1, 0, 0, 2, 2, 2, 1], [2, 1, 2, 2, 0, 0, 2, 2], [2, 1, 0, 0, 1, 2, 2, 2], [0, 0, 2, 1, 1, 1, 1, 2], [2, 2, 1, 2, 2, 2, 0, 0]]
@[expose] def idD : Dg := [[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]]

/-- letters `0,1,2,3` ↦ `gS0, gS1, gS0⁻¹, gS1⁻¹` -/
@[expose] def gdig : Nat → Dg
  | 0 => GD0
  | 1 => GD1
  | 2 => GD0i
  | _ => GD1i

/-- `X` represents the element `A` of `S` -/
@[expose] def RepS (X : Dg) (A : S) : Prop := WF X ∧ toMat X = ((A : GL (Fin 8) (ZMod 3)) : Mat8)

@[expose] def gL0 : S := ⟨gS0, Subgroup.subset_closure (by simp)⟩
@[expose] def gL1 : S := ⟨gS1, Subgroup.subset_closure (by simp)⟩

@[expose] def letter : Nat → S
  | 0 => gL0
  | 1 => gL1
  | 2 => gL0⁻¹
  | _ => gL1⁻¹

theorem RepS_one : RepS idD 1 := by
  refine ⟨by decide +kernel, ?_⟩
  show toMat idD = 1
  decide +kernel

theorem RepS_gL0 : RepS GD0 gL0 := ⟨by decide +kernel, by
  show toMat GD0 = ((gS0 : GL (Fin 8) (ZMod 3)) : Mat8)
  decide +kernel⟩
theorem RepS_gL1 : RepS GD1 gL1 := ⟨by decide +kernel, by
  show toMat GD1 = ((gS1 : GL (Fin 8) (ZMod 3)) : Mat8)
  decide +kernel⟩
theorem RepS_gL0i : RepS GD0i gL0⁻¹ := ⟨by decide +kernel, by
  show toMat GD0i = ((gS0⁻¹ : GL (Fin 8) (ZMod 3)) : Mat8)
  decide +kernel⟩
theorem RepS_gL1i : RepS GD1i gL1⁻¹ := ⟨by decide +kernel, by
  show toMat GD1i = ((gS1⁻¹ : GL (Fin 8) (ZMod 3)) : Mat8)
  decide +kernel⟩

theorem RepS_letter (n : Nat) : RepS (gdig n) (letter n) := by
  match n with
  | 0 => exact RepS_gL0
  | 1 => exact RepS_gL1
  | 2 => exact RepS_gL0i
  | n + 3 => exact RepS_gL1i

theorem RepS_mul {X Y : Dg} {A B : S} (hX : RepS X A) (hY : RepS Y B) :
    RepS (mulD X (packRows Y)) (A * B) := by
  obtain ⟨h1, h2⟩ := mulD_sound hX.1 hY.1
  refine ⟨h1, ?_⟩
  rw [h2, hX.2, hY.2]
  simp

theorem RepS_conj {G X H : Dg} {g A h : S} (hG : RepS G g) (hX : RepS X A) (hH : RepS H h) :
    RepS (convD G (packRows H) X) (g * A * h) := by
  obtain ⟨h1, h2⟩ := convD_sound hG.1 hX.1 hH.1
  refine ⟨h1, ?_⟩
  rw [h2, hG.2, hX.2, hH.2]
  simp

/-- evaluate a word by right multiplication of letters -/
@[expose] def evalW (X : Dg) (w : List Nat) : Dg :=
  w.foldl (fun X l => mulD X (packRows (gdig l))) X

@[expose] def wordS (w : List Nat) : S := (w.map letter).prod

theorem RepS_evalW (w : List Nat) : ∀ {X : Dg} {A : S}, RepS X A → RepS (evalW X w) (A * wordS w) := by
  induction w with
  | nil => intro X A h; simpa [evalW, wordS] using h
  | cons l w ih =>
    intro X A h
    have := ih (RepS_mul h (RepS_letter l))
    simpa [evalW, wordS, mul_assoc] using this

theorem RepS_word (w : List Nat) : RepS (evalW idD w) (wordS w) := by
  simpa using RepS_evalW w RepS_one

theorem toMat_inj {X Y : Dg} (hX : WF X) (hY : WF Y) (h : toMat X = toMat Y) : X = Y := by
  obtain ⟨f, hf, rfl⟩ := WF_ofF_eq hX
  obtain ⟨g, hg, rfl⟩ := WF_ofF_eq hY
  rw [toMat_ofF, toMat_ofF] at h
  congr 1
  funext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.of_apply] at this
  have h2 := congrArg ZMod.val this
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hf i j), Nat.mod_eq_of_lt (hg i j)] at h2
  exact h2

theorem RepS_unique {X : Dg} {A B : S} (hA : RepS X A) (hB : RepS X B) : A = B := by
  apply Subtype.ext
  apply Units.ext
  rw [← hA.2, ← hB.2]

theorem RepS_dg_unique {X Y : Dg} {A : S} (hX : RepS X A) (hY : RepS Y A) : X = Y :=
  toMat_inj hX.1 hY.1 (by rw [hX.2, hY.2])


end CFSG.LeanEval.Ore.B3B
