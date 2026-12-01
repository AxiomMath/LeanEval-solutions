module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeBC.Sp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Lie
public import CFSG.Adapters.CatalogueFieldBridges.Symplectic

/-! # Types C, and B in characteristic 2 (symplectic) (node `pw-lie-c`; see `tasks/pw-lie-c.md`)

The carriers are `PSp_{2r}(K)` (`B_2`: `PSp_4(K)`); `Lie/TypeBC/Sp.lean` bounds `Sp_{2r}(K)`. -/

public section

namespace NikolovSegal.PowerWidth

open TauCeti CFSG.Open

/-- The bridge: a carrier of type `C_r` or `B_r` (char 2) is a quotient of `Sp_{2r}(k)` for every
finite field `k` of the right order; `r ≥ 2`. -/
theorem powWidthLE_carrier_of_sp {q : ℕ} {h : ℕ} (d : ValidLieTypeIndex) (r : ℕ) (q' : PrimePower)
    (hd : d.1 = .C r q' ∨ (d.1 = .B r q' ∧ q'.p = 2))
    (H : ∀ (k : Type) [Field k] [Fintype k], Nat.card k = q'.card → 2 ≤ r → ringChar k = q'.p →
      PowWidthLE (StatedSp r k) q h) : PowWidthLE d.Group q h := by
  obtain ⟨d, hv⟩ := d
  haveI : Fact q'.p.Prime := ⟨q'.prime_p⟩
  let k := GaloisField q'.p q'.exponent
  haveI : Fintype k := Fintype.ofFinite k
  have hk : Nat.card k = q'.card := by
    rw [GaloisField.card q'.p q'.exponent q'.exponent_pos.ne', PrimePower.card_def]
  have hch : ringChar k = q'.p := ringChar.eq k q'.p
  have hr2 : 2 ≤ r := by
    have := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1)
    rcases hd with hd | ⟨hd, -⟩ <;> simp only at hd <;> rw [hd] at this <;> omega
  have hsp := H k hk hr2 hch
  have hq : PowWidthLE (StatedProj (StatedSp r k)) q h := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact (hsp g).map (QuotientGroup.mk' _)
  rcases hd with hd | ⟨hd, hp⟩
  · simp only at hd
    subst hd
    obtain ⟨e⟩ := CFSG.Adapters.CatalogueFieldBridges.nonempty_mulEquiv_lie_C_of_statedProj hv hk
    exact PowWidthLE.of_mulEquiv e hq
  · simp only at hd
    subst hd
    obtain rfl | h3 : r = 2 ∨ 3 ≤ r := by omega
    · obtain ⟨e⟩ := CFSG.Adapters.CatalogueFieldBridges.nonempty_mulEquiv_lie_B2_of_statedProj hv hk
      exact PowWidthLE.of_mulEquiv e hq
    · obtain ⟨e⟩ :=
        CFSG.Adapters.CatalogueFieldBridges.nonempty_mulEquiv_lie_B_of_statedProj hv hp h3 hk
      exact PowWidthLE.of_mulEquiv e hq

theorem typeBC_powWidth (q : ℕ) (hq : 0 < q) : ∃ h : ℕ, LieGoodOutside q h
    (fun i => (∃ r q', i = .C r q') ∨ (∃ r q', i = .B r q' ∧ q'.p = 2)) := by
  obtain ⟨m₀, K₀, h, H⟩ := sp_powWidth q hq
  set KK := (Finset.range m₀).sup K₀ with hKK
  let T : Set (ℕ × PrimePower) := Set.Iio m₀ ×ˢ {q' | q'.card ≤ KK}
  have hT : T.Finite := (Set.finite_Iio m₀).prod (Quasisimple.LieOut.finite_primePower KK)
  refine ⟨h, (fun x : ℕ × PrimePower => LieTypeIndex.C x.1 x.2) '' T ∪
    (fun x : ℕ × PrimePower => LieTypeIndex.B x.1 x.2) '' T, (hT.image _).union (hT.image _),
    fun d hF hdE => ?_⟩
  have key : ∀ (r : ℕ) (q' : PrimePower), (r < m₀ → q'.card ≤ KK → False) →
      ∀ (k : Type) [Field k] [Fintype k], Nat.card k = q'.card → 2 ≤ r → ringChar k = q'.p →
        PowWidthLE (StatedSp r k) q h := by
    intro r q' hnot k _ _ hk h2 hch
    apply H r k h2
    by_cases hr0 : m₀ ≤ r
    · exact Or.inl hr0
    · right; right
      have h1 : KK < q'.card := by
        by_contra hle
        exact hnot (by omega) (by omega)
      have h2' : K₀ r ≤ KK := Finset.le_sup (f := K₀) (Finset.mem_range.2 (by omega))
      rw [← Nat.card_eq_fintype_card, hk]
      omega
  rcases hF with ⟨r, q', hr⟩ | ⟨r, q', hr, hp⟩
  · refine powWidthLE_carrier_of_sp d r q' (Or.inl hr) (key r q' fun h1 h2 => hdE ?_)
    exact Or.inl ⟨(r, q'), ⟨h1, h2⟩, hr.symm⟩
  · refine powWidthLE_carrier_of_sp d r q' (Or.inr ⟨hr, hp⟩) (key r q' fun h1 h2 => hdE ?_)
    exact Or.inr ⟨(r, q'), ⟨h1, h2⟩, hr.symm⟩

end NikolovSegal.PowerWidth
