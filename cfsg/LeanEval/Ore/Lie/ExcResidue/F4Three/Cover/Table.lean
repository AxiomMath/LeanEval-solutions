module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.Cover.Defs
public import LeanEval.Ore.Lie.ExcResidue.F4Three.Cover.Data

@[expose] public section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

def m3 (l : List ℕ) (k : ℕ) : Matrix (Fin 3) (Fin 3) F3 :=
  Matrix.of fun i j => ((l.getD (k + 3 * i.val + j.val) 0 : ℕ) : F3)

def m2 (l : List ℕ) (k : ℕ) : Matrix (Fin 2) (Fin 2) F3 :=
  Matrix.of fun i j => ((l.getD (k + 2 * i.val + j.val) 0 : ℕ) : F3)

/-- The `s`-th source. -/
def srcL (s : ℕ) : LGrp :=
  let l := srcTab.getD s []
  mkL (m3 l 1) (m2 l 10) (m2 l 14)

/-- The partner option of the `s`-th source. -/
def srcOpt (s : ℕ) : Bool := (srcTab.getD s []).headD 0 == 1

/-- The four sources. -/
def srcF4a : List LGrp := (List.range 4).map srcL

def corePQ (n : ℕ) : LGrp × LGrp :=
  let l := coreTab.getD n []
  (mkL (m3 l 1) (m2 l 10) (m2 l 14), mkL (m3 l 18) (m2 l 27) (m2 l 31))

def coreSrc (n : ℕ) : ℕ := (coreTab.getD n []).headD 0

/-- The 12 classes of `SL₃(3)` under conjugation by `GL₃(3)`. -/
def rep3 (i : ℕ) : Matrix (Fin 3) (Fin 3) F3 :=
  if i < 9 then !![0, 0, 1; 1, 0, -((i % 3 : ℕ) : F3); 0, 1, ((i / 3 : ℕ) : F3)]
  else if i = 9 then 1 else if i = 10 then !![2, 0, 0; 0, 2, 0; 0, 0, 1]
  else !![1, 1, 0; 0, 1, 0; 0, 0, 1]

/-- The 5 classes of `SL₂(3)` under conjugation by `GL₂(3)`. -/
def rep2 (j : ℕ) : Matrix (Fin 2) (Fin 2) F3 :=
  if j < 3 then !![0, -1; 1, (j : F3)] else if j = 3 then 1 else !![2, 0; 0, 2]

def rep3S (i : ℕ) : Matrix.SpecialLinearGroup (Fin 3) F3 :=
  if h : (rep3 i).det = 1 then ⟨rep3 i, h⟩ else 1

def rep2S (j : ℕ) : Matrix.SpecialLinearGroup (Fin 2) F3 :=
  if h : (rep2 j).det = 1 then ⟨rep2 j, h⟩ else 1

theorem core_ok : ∀ i : Fin 12, ∀ j : Fin 5,
    coreSrc (5 * i.val + j.val) < 4 ∧
    incG1 (rep3S i.val, rep2S j.val) =
      (corePQ (5 * i.val + j.val)).1 * srcL (coreSrc (5 * i.val + j.val)) *
        (corePQ (5 * i.val + j.val)).1⁻¹ *
      ((corePQ (5 * i.val + j.val)).2 *
        partner (srcOpt (coreSrc (5 * i.val + j.val))) (srcL (coreSrc (5 * i.val + j.val))) *
        (corePQ (5 * i.val + j.val)).2⁻¹) := by
  decide +kernel

end CFSG.LeanEval.Ore.ExcResidue.F4Three
