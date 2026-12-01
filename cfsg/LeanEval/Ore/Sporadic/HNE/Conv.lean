module

public import LeanEval.Ore.Sporadic.HNW.Engine
public import LeanEval.Ore.Sporadic.HNE.Pack

/-!
# From the engine's packed matrices (`HNW.PR`) to the column packing of `MatCert`
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.KS.SporSch.LyM

/-- column `k` of an entry array, packed in base `D` (entries reduced mod 5) -/
@[expose] def convCol (D d : ℕ) (X : Array (Array ℕ)) (k : ℕ) : ℕ :=
  codeL D (List.ofFn fun i : Fin d => (X[i.1]!)[k]! % 5)

/-- column packing of an entry array -/
@[expose] def convM (D d : ℕ) (X : Array (Array ℕ)) : ℕ :=
  codeL (D ^ d) (List.ofFn fun k : Fin d => convCol D d X k)

theorem cM_toMat (D d : ℕ) (X : Array (Array ℕ)) : cM D (toMat 5 d X) = convM D d X := by
  unfold cM convM convCol cV
  congr 2

theorem cM_matJ_of_PR {X : Nat} {g : JH} (h : PR X g) (D : ℕ) :
    cM D (matJ g) = convM D 133 (unpackL 133 13 1729 X) := by
  rw [← h.2, cM_toMat]

/-- entry `(i, j)` of a packed engine matrix (`w` bits per entry, row stride `S`) -/
@[expose] def entN (S w X i j : ℕ) : ℕ := X / 2 ^ (S * i + w * j) % 2 ^ w

/-- kernel-friendly version of `convM ∘ unpackL`: no arrays -/
@[expose] def convMN (D d S w X : ℕ) : ℕ :=
  codeL (D ^ d) (List.ofFn fun k : Fin d =>
    codeL D (List.ofFn fun i : Fin d => entN S w X i k % 5))

theorem convM_unpack (D d S w X : ℕ) :
    convM D d (unpackL d w S X) = convMN D d S w X := by
  unfold convM convMN convCol entN
  congr 2
  funext k
  congr 2
  funext i
  rw [unpackL_get i.2 k.2]

theorem cM_matJ_of_PR' {X : Nat} {g : JH} (h : PR X g) (D : ℕ) :
    cM D (matJ g) = convMN D 133 1729 13 X := by
  rw [cM_matJ_of_PR h D, convM_unpack]

end CFSG.LeanEval.Ore.HNE
