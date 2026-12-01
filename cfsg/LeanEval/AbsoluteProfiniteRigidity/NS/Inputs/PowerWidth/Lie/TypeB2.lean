module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeBC

/-! # `B₂(q)`, `q` odd (`≅ PSp₄(q)`; node `pw-lie-b2`, owner: the TypeBC worker, reuse `Lie/TypeBC/*`).
Bridge: `typeB2GroupEquivStatedProj` (see `Width/CarrierC.lean`). Used by `Lie/TypeO.lean`. -/

public section

namespace NikolovSegal.PowerWidth

open TauCeti CFSG.Open

theorem typeB2odd_powWidth (q : ℕ) (hq : 0 < q) : ∃ h : ℕ, LieGoodOutside q h
    (fun i => ∃ q', i = .B 2 q' ∧ q'.p ≠ 2) := by
  obtain ⟨m₀, K₀, h, H⟩ := sp_powWidth q hq
  have hfin : {q' : PrimePower | q'.card ≤ K₀ 2}.Finite := Quasisimple.LieOut.finite_primePower _
  refine ⟨h, (fun q' : PrimePower => LieTypeIndex.B 2 q') '' {q' | q'.card ≤ K₀ 2},
    hfin.image _, fun d hF hdE => ?_⟩
  obtain ⟨q', hd, -⟩ := hF
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hnot : ¬ q'.card ≤ K₀ 2 := fun h1 => hdE ⟨q', h1, rfl⟩
  haveI : Fact q'.p.Prime := ⟨q'.prime_p⟩
  let k := GaloisField q'.p q'.exponent
  haveI : Fintype k := Fintype.ofFinite k
  have hk : Nat.card k = q'.card := by
    rw [GaloisField.card q'.p q'.exponent q'.exponent_pos.ne', PrimePower.card_def]
  have hsp : PowWidthLE (StatedSp 2 k) q h :=
    H 2 k le_rfl (Or.inr (Or.inr (by rw [← Nat.card_eq_fintype_card, hk]; omega)))
  have hq' : PowWidthLE (StatedProj (StatedSp 2 k)) q h := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact (hsp g).map (QuotientGroup.mk' _)
  obtain ⟨e⟩ := CFSG.Adapters.CatalogueFieldBridges.nonempty_mulEquiv_lie_B2_of_statedProj hv hk
  exact PowWidthLE.of_mulEquiv e hq'

end NikolovSegal.PowerWidth
