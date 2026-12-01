module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Topology
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.PencilProofs.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.PencilProofs.Spread
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueField
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingConsequences

set_option maxSynthPendingDepth 3

/-!
# Scheme-level pencil statements (nodes N3, N4)

* `IsRatio σ σ' τ`: the rational function `τ ∈ K(X)` is the ratio `σ'/σ` of two sections of `L`
  (`σ` nonvanishing at the generic point), in the form used by `KLOS.Bertini.ImageDimGE`.
* `pencil_spread` (**N3**): if `RatFunc k → K(X)`, `T ↦ σ'/σ`, makes `k(T)` algebraically closed in
  `K(X)`, then for all but finitely many `c ∈ k` the fibre `Z(σ' - cσ) ∖ Z(σ)` is irreducible.
  Proof: `X ∖ Z(σ) → 𝔸¹`, `x ↦ σ'/σ` is of finite type with integral source and dominant;
  its generic fibre is geometrically irreducible by
  `Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot` and
  `geometricallyIrreducible_fiber_iff_isGeometricallyIrreducible_residueField`; apply
  `AlgebraicGeometry.geometricallyIrreducibleAfterShrinking` (Stacks 0559); a nonempty open of
  `𝔸¹_k` contains all closed points `T = c` but finitely many, and the fibre at `T = c` is
  `Z(σ' - cσ) ∖ Z(σ)` (the section `σ` trivialises `L` off `Z(σ)`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Jouanolou

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- `τ ∈ K(X)` is the ratio `σ'/σ` of two global sections of `L`: there are an open `U` containing
the generic point and `g ∈ Γ(X, U)` with `g • σ|_U = σ'|_U` whose germ is `τ`. -/
def IsRatio [IrreducibleSpace X] (σ σ' : Γ(L, ⊤)) (τ : X.functionField) : Prop :=
  ∃ (U : X.Opens) (hU : genericPoint X ∈ U) (g : Γ(X, U)),
    g • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op σ =
      L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op σ' ∧
    X.presheaf.germ U (genericPoint X) hU g = τ

/-- **Node N3.** -/
theorem pencil_spread [IsIntegral X] [LocallyOfFiniteType f] [QuasiCompact f]
    (V : LinSys f L) (σ σ' : V) (hσ : genericPoint X ∉ locus σ) :
    letI := KLOS.functionFieldAlgebra f
    ∀ [Algebra (RatFunc k) X.functionField] [IsScalarTower k (RatFunc k) X.functionField],
      IsRatio (L := L) (sec σ) (sec σ') (algebraMap (RatFunc k) X.functionField RatFunc.X) →
      algebraicClosure (RatFunc k) X.functionField = ⊥ →
      ∃ S : Set k, S.Finite ∧ ∀ c : k, c ∉ S → IsIrreducible (locus (σ' - c • σ) \ locus σ) := by
  letI := KLOS.functionFieldAlgebra f
  intro _ _ hratio hclosed
  obtain ⟨U, hU, g, hUeq, hUc, hgerm, hzero⟩ :=
    PencilProofs.exists_ratio_function f V σ σ' hσ _ hratio
  obtain ⟨S, hS, hirr⟩ := PencilProofs.spread_of_ratio f U hU hUc g (hgerm ▸ rfl) hclosed
  exact ⟨S, hS, fun c hc => (hzero c) ▸ hirr c hc⟩

end KLOS.Bertini.Jouanolou

end
