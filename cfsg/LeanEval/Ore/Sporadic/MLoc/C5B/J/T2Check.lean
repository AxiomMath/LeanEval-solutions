module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Table
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.T2Data

/-!
# C5B-J: kernel checks for the Sylow 2-subgroup `L` of `Γ`

`rows` (256 rows `(M, parent, generator)`) lists the matrices of `L = ⟨Gw⟩`, closed under left multiplication
by the matrices `GM` of the generator words and their inverses; the class tables `invData`, `sqData`
(conjugating words into the targets `-I`, `v'`, `v''`) are verified.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B.T2

open JSetup

@[expose] def wm (W : List ℕ) : List (List ℕ) := wordMat MA0 MAi0 MB0 MBi0 W

/-- the target matrices of the tags: 0 `I`, 1 `w` (`-I`), 2 `v'`, 3 `v''`, 4 `v' w` -/
@[expose] def target : ℕ → List (List ℕ)
  | 0 => idM
  | 1 => wm Ww
  | 2 => wm Wvp
  | 3 => wm Wvpp
  | _ => wm (Wvp ++ Ww)

@[expose] def Lat (i : ℕ) : List (List ℕ) := mat rows i

@[expose] def rowOK (i : ℕ) : Bool :=
  if i = 0 then Lat 0 == idM
  else
    let p := rows.getD i rowD
    decide (p.2.1 < i) && decide (p.2.2 < 2 * Gw.length) &&
      Lat i == mmul (GM.getD p.2.2 []) (Lat p.2.1)

@[expose] def clRow (i : ℕ) : Bool :=
  (List.range (2 * Gw.length)).all fun k =>
    decide ((Tab.getD k []).getD i 0 < 256) &&
      Lat ((Tab.getD k []).getD i 0) == mmul (GM.getD k []) (Lat i)

@[expose] def wfRow (i : ℕ) : Bool := decide (WFM (Lat i))

@[expose] def invOK (i : ℕ) : Bool :=
  if mpow (Lat i) 2 == idM then
    let p := invData.getD i (9, [])
    decide (p.1 < 4) && mmul (wm (invWord p.2)) (mmul (Lat i) (wm p.2)) == target p.1
  else true

@[expose] def sqOK (i : ℕ) : Bool :=
  if mpow (Lat i) 2 == idM then true
  else if mpow (Lat i) 4 == idM then
    let p := sqData.getD i (9, [])
    (decide (p.1 = 1) || decide (p.1 = 2)) &&
      mmul (wm (invWord p.2)) (mmul (mpow (Lat i) 2) (wm p.2)) == target p.1
  else true

theorem rows_length : rows.length = 256 := by decide +kernel
theorem GM_eq : GM = (List.range (2 * Gw.length)).map fun k => wm (genWord Gw k) := by decide +kernel
theorem rows_nodup : (rows.map (·.1)).Nodup := by decide +kernel
theorem rowOK_all : (List.range 256).all rowOK = true := by decide +kernel
theorem clRow_all : (List.range 256).all clRow = true := by decide +kernel
theorem wfRow_all : (List.range 256).all wfRow = true := by decide +kernel
theorem invOK_all : (List.range 256).all invOK = true := by decide +kernel
theorem sqOK_all : (List.range 256).all sqOK = true := by decide +kernel

end CFSG.LeanEval.Ore.M.C5B.T2
