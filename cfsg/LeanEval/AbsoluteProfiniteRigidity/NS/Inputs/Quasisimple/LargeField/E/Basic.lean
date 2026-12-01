module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Frame
public import CFSG.LieType.Chevalley.OrdinaryEFieldGraphQuotient
public import CFSG.LieType.Chevalley.RootPairCommonField
public import CFSG.LieType.Chevalley.BruhatDecomposition

/-!
# Node family `lf-E`: definitions

Model group `S = adjointGroup τ K ≤ GL(RootModule τ K)` for `τ ∈ {E6, E7, E8}` (simple, trivial centre;
`CFSG.TauCetiBridge.chevalleyBridgesAll`).  Corpus: `exists_conj_mul_exactNormalAut`:
every automorphism of `S` is `conj g * exactNormalAut τ K a σ ε` (`g ∈ S`), where
`adjX k t ↦ adjX (π k) (a (π k) * σ t)`, `adjY k t ↦ adjY (π k) ((a (π k))⁻¹ * σ t)`, `π = exactPerm τ ε`.

Strategy (no layers, no structure constants): `S` is a bounded product of conjugates `w P w⁻¹` of
*simple* root subgroups `P = X_k, Y_k` (Bruhat); each simple root subgroup is covered by
`StdCover` using a one–parameter torus correction and `sur_a`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.E

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField

/-- The tags of the exceptional types `E6, E7, E8`. -/
@[expose] def IsE (τ : Tag) : Prop := τ = .E6 ∨ τ = .E7 ∨ τ = .E8

/-- Standard automorphisms: diagonal × field × graph (`exactNormalAut`). -/
@[expose] def stdE (τ : Tag) (K : Type) [Field K] : Set (MulAut (adjointGroup τ K)) :=
  {γ | ∃ (a : Fin τ.rank → Kˣ) (σ : K ≃+* K) (ε : ℕ), γ = exactNormalAut τ K a σ ε}

theorem stdE_form {τ : Tag} (hτ : IsE τ) {K : Type} [Field K] [Finite K]
    (β : MulAut (adjointGroup τ K)) :
    ∃ g : adjointGroup τ K, ∃ γ ∈ stdE τ K, β = MulAut.conj g * γ := by
  obtain ⟨g, a, σ, ε, h⟩ := exists_conj_mul_exactNormalAut hτ β
  exact ⟨g, _, ⟨a, σ, (ε : ℕ), rfl⟩, h⟩

/-- A simple root element: `adjX k t` (`sg = false`) or `adjY k t` (`sg = true`). -/
@[expose] def rootElt (τ : Tag) (K : Type) [Field K] (sg : Bool) (k : Fin τ.rank) (t : K) :
    adjointGroup τ K :=
  if sg then adjY τ K k t else adjX τ K k t

/-- Product of `n` conjugated simple root elements (a *pattern*). -/
@[expose] def patProd (τ : Tag) (K : Type) [Field K] {n : ℕ} (k : Fin n → Fin τ.rank)
    (sg : Fin n → Bool) (g : Fin n → adjointGroup τ K) (t : Fin n → K) : adjointGroup τ K :=
  prodFin fun j => g j * rootElt τ K (sg j) (k j) (t j) * (g j)⁻¹

end NikolovSegal.Quasisimple.LargeField.E
