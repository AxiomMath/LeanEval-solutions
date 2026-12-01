module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeA
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeBC
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeU
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeO
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeE
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeFG
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeTw
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeSR

/-! # Groups of Lie type (node `pw-lie-asm`)

The families cover every index (`cases` on `TauCeti.LieTypeIndex`); `LieGoodOutside.or` combines them;
the finite exceptional set `E` of indices has bounded carrier orders, absorbed in `B`.
-/

public section

namespace NikolovSegal.PowerWidth

theorem lie_powWidth (q : ℕ) (hq : 0 < q) : ∃ B h : ℕ, ∀ d : TauCeti.ValidLieTypeIndex,
    B < Nat.card d.Group → PowWidthLE d.Group q h := by
  classical
  obtain ⟨h1, H1⟩ := typeA_powWidth q hq
  obtain ⟨h2, H2⟩ := typeBC_powWidth q hq
  obtain ⟨h3, H3⟩ := typeU_powWidth q hq
  obtain ⟨h4, H4⟩ := typeO_powWidth q hq
  obtain ⟨h5, H5⟩ := typeE_powWidth q hq
  obtain ⟨h6, H6⟩ := typeFG_powWidth q hq
  obtain ⟨h7, H7⟩ := typeTw_powWidth q hq
  obtain ⟨h8, H8⟩ := typeSR_powWidth q hq
  obtain ⟨E, hE, HE⟩ := (((((((H1.or H2).or H3).or H4).or H5).or H6).or H7).or H8)
  have hS : {d : TauCeti.ValidLieTypeIndex | d.1 ∈ E}.Finite :=
    hE.preimage Subtype.val_injective.injOn
  refine ⟨hS.toFinset.sup fun d => Nat.card d.Group,
    max (max (max (max (max (max (max h1 h2) h3) h4) h5) h6) h7) h8, fun d hd => ?_⟩
  have hdE : d.1 ∉ E := by
    intro hdE
    have : Nat.card d.Group ≤ hS.toFinset.sup fun d => Nat.card d.Group :=
      Finset.le_sup (f := fun d : TauCeti.ValidLieTypeIndex => Nat.card d.Group)
        (hS.mem_toFinset.2 hdE)
    omega
  refine HE d ?_ hdE
  obtain ⟨i, hi⟩ := d
  cases i with
  | B r q' => by_cases hp : q'.p = 2 <;> simp [hp]
  | _ => simp

end NikolovSegal.PowerWidth
