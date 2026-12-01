module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Claim

/-!
# Chunked witness tables over all `3^k` tuples (certified executable model, WP3)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

/-- The `n`-th tuple of `k` digits in `ZMod 3`, little endian. -/
@[expose] def digs : ℕ → ℕ → List (ZMod 3)
  | 0, _ => []
  | k + 1, n => ((n % 3 : ℕ) : ZMod 3) :: digs k (n / 3)

theorem exists_digs : ∀ (cs : List (ZMod 3)), ∃ n < 3 ^ cs.length, digs cs.length n = cs := by
  intro cs
  induction cs with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons c cs ih =>
    obtain ⟨n', hn', hd⟩ := ih
    refine ⟨c.val + 3 * n', ?_, ?_⟩
    · have := ZMod.val_lt c
      rw [List.length_cons, pow_succ]; nlinarith
    · have h1 : (c.val + 3 * n') % 3 = c.val := by
        have := ZMod.val_lt c; omega
      have h2 : (c.val + 3 * n') / 3 = n' := by
        have := ZMod.val_lt c; omega
      simp only [List.length_cons, digs, h1, h2, ZMod.natCast_zmod_val, hd]

/-- Is one of the first `cm` digits nonzero? -/
@[expose] def nzb (cm : ℕ) (cs : List (ZMod 3)) : Bool := (cs.take cm).any fun c => decide (c ≠ 0)

section generic

variable {α : Type} (f : ℕ → α → Bool) (d0 : α)

@[expose] def okChunk (lo : ℕ) (W : List α) : Bool :=
  (List.range W.length).all fun t => f (lo + t) (W.getD t d0)

@[expose] def okParts : ℕ → List (List α) → Bool
  | _, [] => true
  | lo, W :: Ws => okChunk f d0 lo W && okParts (lo + W.length) Ws

theorem okParts_spec (Ws : List (List α)) :
    ∀ lo, okParts f d0 lo Ws = true → ∀ n < Ws.flatten.length,
      f (lo + n) (Ws.flatten.getD n d0) = true := by
  induction Ws with
  | nil => intro lo _ n hn; simp at hn
  | cons W Ws ih =>
    intro lo h n hn
    simp only [okParts, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [List.flatten_cons] at hn ⊢
    by_cases hW : n < W.length
    · simp only [okChunk, List.all_eq_true, List.mem_range] at h1
      rw [List.getD_append _ _ _ _ hW]
      exact h1 n hW
    · have hn' : n - W.length < Ws.flatten.length := by
        simp only [List.length_append] at hn; omega
      have := ih (lo + W.length) h2 (n - W.length) hn'
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [show lo + W.length + (n - W.length) = lo + n by omega] at this
      exact this

end generic

variable {τ : Tag}

/-- Static data of one level `m`: number of factors, number of level-`m` factors, global indices. -/
structure MData where
  k : ℕ
  cm : ℕ
  idxs : List ℕ

/-- The per-tuple check. -/
@[expose] def tupleCheck (O : FOps τ 3) (PX : PXData τ) (N m : ℕ) (md : MData)
    (n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  !(nzb md.cm (digs md.k n)) || verifyW O PX N m md.idxs (digs md.k n) w

theorem claim_of_parts (O : FOps τ 3) (PX : PXData τ) {N : ℕ} (hN : N = NL τ) (hPX : PX.ok O N)
    (m : ℕ) (md : MData) (hg : ∀ g ∈ md.idxs, g < PX.codes.length)
    (Ws : List (List (ℕ × ℕ × ℕ × ℕ))) (hlen : Ws.flatten.length = 3 ^ md.k)
    (hok : okParts (tupleCheck O PX N m md) (0, 0, 0, 0) 0 Ws = true)
    (cs : List (ZMod 3)) (hcs : cs.length = md.k) (hnz : nzb md.cm cs = true) :
    ∃ i : Fin τ.rank, ∃ w : ZMod 3, w ≠ 0 ∧ ∃ a b : Label τ, a ≠ b ∧
      Label.weight a < Label.weight b + (m : ℤ) ∧
      ((yUnit τ (ZMod 3) i w * Uprod (md.idxs.map PX.alpha) cs * (yUnit τ (ZMod 3) i w)⁻¹ :
        (Module.End (ZMod 3) (RootModule τ (ZMod 3)))ˣ) : Module.End (ZMod 3) (RootModule τ (ZMod 3)))
        (Finsupp.single b 1) a ≠ 0 := by
  obtain ⟨n, hn, hd⟩ := exists_digs cs
  rw [hcs] at hn hd
  have := okParts_spec _ _ Ws 0 hok n (hlen ▸ hn)
  simp only [zero_add, tupleCheck, hd, hnz, Bool.not_true, Bool.false_or] at this
  exact verifyW_sound O PX hN hPX md.idxs hg cs _ this

end CFSG.LeanEval.Ore.ExcResidue.RM
