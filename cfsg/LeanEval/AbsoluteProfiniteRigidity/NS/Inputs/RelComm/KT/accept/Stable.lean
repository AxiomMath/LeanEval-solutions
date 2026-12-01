module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Final

/-! # Stable term of the lower central iteration (NS12 Lemma `basiccomm`, line 1) -/

@[expose] public section

namespace NikolovSegal.RelComm.AcceptSeries

universe u

open KeyThm

theorem cIter_card_stable {G : Type u} [Group G] [Finite G] (H : Subgroup G) [H.Normal] :
    ⁅H1 H, (⊤ : Subgroup G)⁆ = H1 H := by
  unfold H1
  set n := Nat.card G with hn
  have hstab : ∃ k ≤ n, cIter (k + 1) H = cIter k H := by
    by_contra hcon
    push Not at hcon
    have key : ∀ k ≤ n + 1, Nat.card (cIter k H) + k ≤ n := by
      intro k
      induction k with
      | zero => intro _; exact Subgroup.card_subgroup_dvd_card _ |> Nat.le_of_dvd Nat.card_pos
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hlt : cIter (k + 1) H < cIter k H :=
          lt_of_le_of_ne (cIter_succ_le k H) (hcon k (by omega))
        have := Subgroup.card_lt_of_lt hlt
        omega
    have := key (n + 1) le_rfl
    omega
  obtain ⟨k, hk, hkk⟩ := hstab
  have hall : ∀ m, cIter (k + m) H = cIter k H := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← add_assoc, cIter_succ', ih, ← cIter_succ', hkk]
  have h1 := hall (n - k)
  have h2 := hall (n - k + 1)
  rw [show k + (n - k) = n by omega] at h1
  rw [show k + (n - k + 1) = n + 1 by omega] at h2
  rw [← cIter_succ', h2, h1]

end NikolovSegal.RelComm.AcceptSeries
