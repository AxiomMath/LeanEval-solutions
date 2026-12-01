module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedDefs
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Morphism
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFamilyDivisors
public import StacksFrontier.AlgebraicGeometry.RegularSectionSequence.Basic

set_option maxSynthPendingDepth 3

/-!
# Affine pieces of the hyperplane family: definitions

For `V ≤ nvCover s j` (the open where `s j` generates `L`), `L|_V` is trivialised by `s j|_V` and
`s i|_V = (s i / s j) • s j|_V` where the ratio `gᵢ := s i / s j ∈ Γ(Z, V)` (`ratio`,
`Stacks.ProjectiveFromSections`) has `g_j = 1`.  If `V` is affine, `Spec Γ(Z,V) ≅ V`, and the
hyperplane section `∑ ℓᵢ sᵢ` is `(∑ ℓᵢ gᵢ) • s j|_V`; its zero scheme on `V` is
`Spec (Γ(Z,V)/(∑ ℓᵢ gᵢ))`.

The pieces `P1`–`P6` are stated and proved in `ReducedPiecesCover` (P1–P3), `ReducedPiecesUnramified`
(P4), `ReducedPiecesZero` (P5), `ReducedPiecesGeneric` (P6).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.ProjectiveFromSections

universe u

namespace KLOS

variable {k : Type u} [Field k] {N : ℕ} {Z : Scheme.{u}} {L : Z.Modules}

/-- The ring `Γ(Z, V)` as a `k`-algebra through `f : Z ⟶ Spec k`. -/
def PieceRing (f : Z ⟶ Spec (.of k)) (V : Z.Opens) : Type u := Γ(Z, V)

instance (f : Z ⟶ Spec (.of k)) (V : Z.Opens) : CommRing (PieceRing f V) :=
  inferInstanceAs (CommRing Γ(Z, V))

instance (f : Z ⟶ Spec (.of k)) (V : Z.Opens) : Algebra k (PieceRing f V) :=
  RingHom.toAlgebra
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ Z.presheaf.map (homOfLE le_top).op).hom

variable [Stacks.Ample.IsInvertibleModule Z L]

/-- The ratio `s i / s j` on `V ≤ nvCover s j`, as an element of `PieceRing f V`. -/
def pieceRatio (f : Z ⟶ Spec (.of k)) (s : Fin (N + 1) → Γ(L, ⊤)) (j : Fin (N + 1))
    {V : Z.Opens} (hV : V ≤ nvCover s j) (i : Fin (N + 1)) : PieceRing f V :=
  resO hV (ratio s j i)

theorem pieceRatio_self (f : Z ⟶ Spec (.of k)) (s : Fin (N + 1) → Γ(L, ⊤)) (j : Fin (N + 1))
    {V : Z.Opens} (hV : V ≤ nvCover s j) : pieceRatio f s j hV j = 1 := by
  rw [pieceRatio, ratio_self]
  exact resO_one hV

end KLOS

end
