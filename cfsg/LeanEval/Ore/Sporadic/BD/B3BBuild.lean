module

public import LeanEval.Ore.Sporadic.BD.B3BFinal2
public import LeanEval.Ore.Sporadic.BD.Two
public import LeanEval.Ore.Sporadic.B3B.H5Push

/-!
# B-3B: `H5_exists` from named certificate pieces

`H5_exists_of`: the `H5Data B` with `E.zB = zB` from `ConjData`, `CubeData`, `S9Data`, `W3Data`,
`W9Data`, the `E1` witness and `hC`, each stated as a precise `Prop` (an SLP certificate in the
4370-dimensional `GF(2)` model delivers each).  `H5_exists_of_push` is the transport variant from the
`M`-side data `H5DataK K` along `π : K →* B` with kernel of exponent 2.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.B3B

open CFSG.Blueprint.NativeSporadic CFSG.LeanEval.Ore.B3B

/-- piece `ConjData`: an embedding of `3^{1+8}` into `B` (8 basis images, `n₀`, `n₁`) -/
@[expose] def ConjStmt : Prop := Nonempty (ConjData B)

/-- piece `hC`: the centraliser bound for `t = φ(cen 1)` -/
@[expose] def HCStmt (D : ConjData B) : Prop :=
  Nat.card (Subgroup.centralizer ({D.t} : Set B)) ≤ 65303470080

/-- piece `E1Data`: a lift `j0w` of `j0` conjugate to `zB` -/
@[expose] def E1Stmt (D : ConjData B) : Prop :=
  ∃ j0w : B, D.Acts j0w j0 ∧ IsConj j0w Sporadic.Local.BA.zB

/-- piece `CubeData` -/
@[expose] def CubeStmt (D : ConjData B) : Prop := Nonempty (CubeData D)
/-- piece `S9Data` -/
@[expose] def S9Stmt (D : ConjData B) : Prop := Nonempty (S9Data D)
/-- piece `W3Data` -/
@[expose] def W3Stmt (D : ConjData B) : Prop := Nonempty (W3Data D)
/-- piece `W9Data` -/
@[expose] def W9Stmt (D : ConjData B) : Prop := Nonempty (W9Data D)

/-- **`H5_exists_of`**: the `H5Data B` from the pieces, relative to a given `ConjData` -/
theorem H5_exists_of (D : ConjData B) (hC : HCStmt D) (hE : E1Stmt D) (hCu : CubeStmt D)
    (hS : S9Stmt D) (hW3 : W3Stmt D) (hW9 : W9Stmt D) :
    ∃ H : H5Data B, H.E.zB = Sporadic.Local.BA.zB := by
  obtain ⟨j, hj, hjc⟩ := hE
  obtain ⟨Cu⟩ := hCu; obtain ⟨S9⟩ := hS; obtain ⟨W3⟩ := hW3; obtain ⟨W9⟩ := hW9
  exact ⟨{ D := D, hC := hC
           E := { zB := Sporadic.Local.BA.zB
                  zB_sq := by simpa [sq] using Sporadic.Local.BA.zB_mul_self
                  hE1 := hE1_zB
                  j0w := j, j0_acts := hj, j0_conj := hjc }
           Cu := Cu, S9 := S9, W3 := W3, W9 := W9 }, rfl⟩

/-- all pieces at once: a `ConjData` with the remaining pieces over it -/
@[expose] def AllStmt : Prop :=
  ∃ D : ConjData B, HCStmt D ∧ E1Stmt D ∧ CubeStmt D ∧ S9Stmt D ∧ W3Stmt D ∧ W9Stmt D

/-- If the packaged hypotheses `AllStmt` hold, then there is a `H5Data` structure on `B` whose
central involution is `zB`. -/
theorem H5_exists_of_all (h : AllStmt) :
    ∃ H : H5Data B, H.E.zB = Sporadic.Local.BA.zB := by
  obtain ⟨D, a, b, c, d, e, f⟩ := h
  exact H5_exists_of D a b c d e f

/-- transport from the `M` side: `H5DataK K`, `π : K →* B` with kernel of exponent 2,
`hC` on the `B` side and the image of `j0w` conjugate to `zB` -/
theorem H5_exists_of_push {K : Type*} [Group K] [Finite K] (H : H5DataK K) (π : K →* B)
    (hπ : ∀ k, π k = 1 → k ^ 2 = 1)
    (hC : Nat.card (Subgroup.centralizer ({π H.D.t} : Set B)) ≤ 65303470080)
    (hj0 : IsConj (π H.j0w) Sporadic.Local.BA.zB) :
    ∃ H' : H5Data B, H'.E.zB = Sporadic.Local.BA.zB :=
  ⟨H5Data_of_push H π hπ hC _ (by simpa [sq] using Sporadic.Local.BA.zB_mul_self) hE1_zB hj0, rfl⟩

end CFSG.LeanEval.Ore.BD.B3B
