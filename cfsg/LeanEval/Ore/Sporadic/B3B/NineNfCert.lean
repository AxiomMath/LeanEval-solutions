module

public import LeanEval.Ore.Sporadic.B3B.NineNfSound
public import LeanEval.Ore.Sporadic.B3B.NineCert2

/-!
# 9-layer: normal forms for all `B` in a Cayley-certified subgroup `Q`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

@[expose] def nfDflt : NFB := ⟨0, [], [], [], [], [], []⟩

/-- the normal-form check at tree index `idx` (skipped for the identity) -/
@[expose] def nfAt (sD : Dg) (t : PT) (L : List NFB) (idx : Nat) : Bool :=
  certX t idx == idD || nfOk sD (certX t idx) (L.getD idx nfDflt)

theorem nf_of_cert {s : S} {sD : Dg} (hs : RepS sD s) {t : PT} {L : List NFB} {N : ℕ}
    (hall : ∀ i < N, nfAt sD t L i = true) {Qs : Set S} (hQ : ∀ z ∈ Qs, ∃ i < N, RepS (certX t i) z) :
    ∀ B ∈ Qs, B ≠ 1 → ∀ u : V, act B u = u → u + act s u + act s (act s u) = 0 →
      ∃ x : V, act B x = x ∧ GoodP Wset ⟨u + x - act s x, s⟩ ⟨u + x - act s x, s * B⟩ := by
  intro B hB hB1 u hBu hNu
  obtain ⟨i, hi, hrep⟩ := hQ B hB
  have h := hall i hi
  unfold nfAt at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd (RepS_unique hrep (h ▸ RepS_one)) hB1
  · exact nfOk_sound hs hrep h u hBu hNu

end CFSG.LeanEval.Ore.B3B
