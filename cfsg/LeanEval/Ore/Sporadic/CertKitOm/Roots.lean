module

public import LeanEval.Ore.Sporadic.CertKitOm.Data

/-!
# CertKitOm: splitting `pairOK` over the root candidates (for memory-limited kernel checks)
-/

public section

namespace CFSG.LeanEval.Ore.CertKitOm

theorem mem_chunk {α : Type*} (L : List α) (B i : ℕ) (hB : 0 < B) (hi : i < L.length) :
    L[i] ∈ (L.drop (i / B * B)).take B := by
  rw [List.mem_iff_getElem]
  have h1 : i / B * B + i % B = i := by
    have := Nat.div_add_mod i B; rw [mul_comm] at this; omega
  have h2 : i % B < B := Nat.mod_lt _ hB
  refine ⟨i % B, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.getElem_take, List.getElem_drop]; congr 1

namespace CertData

variable (D : CertData)

/-- The root terms `lo ≤ index < lo + B` of the pair search all vanish. -/
@[expose] def pairRootsOK (j k lo B : ℕ) : Bool :=
  (((D.cfgK j k).Ts 0).drop lo |>.take B).all fun t =>
    !((D.cfgK j k).condK 0 D.E.idC t) || ((D.cfgK j k).sub (D.m - 1) 1 (D.E.mc D.E.idC t) == 0)

theorem pairRootsOK_split (j k lo a b : ℕ) (h1 : D.pairRootsOK j k lo a = true)
    (h2 : D.pairRootsOK j k (lo + a) b = true) : D.pairRootsOK j k (lo) (a + b) = true := by
  unfold pairRootsOK at *
  rw [List.take_add, List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rw [List.drop_drop]
  exact h2

theorem pairRootsOK_chunks (j k lo B : ℕ) (hB : 0 < B) :
    ∀ s, (∀ i < s, D.pairRootsOK j k (lo + i * B) B = true) → D.pairRootsOK j k lo (s * B) = true := by
  intro s
  induction s with
  | zero => intro _; simp [pairRootsOK]
  | succ s ih =>
    intro h
    rw [Nat.succ_mul]
    exact pairRootsOK_split D j k lo (s * B) B (ih fun i hi => h i (by omega))
      (by have := h s (by omega); rwa [Nat.add_comm lo (s * B)] at this ⊢)

theorem pairOK_of_roots (j k B R : ℕ) (hB : 0 < B) (hm : 1 ≤ D.m)
    (hlen : ((D.cfgK j k).Ts 0).length ≤ R * B)
    (h : ∀ r < R, D.pairRootsOK j k (r * B) B = true) : D.pairOK j k = true := by
  have hall : ∀ t ∈ (D.cfgK j k).Ts 0,
      ((D.cfgK j k).condK 0 D.E.idC t = false) ∨
        (D.cfgK j k).sub (D.m - 1) 1 (D.E.mc D.E.idC t) = 0 := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := List.getElem_of_mem ht
    have hr : i / B < R := by
      rw [Nat.div_lt_iff_lt_mul hB]; omega
    have h1 := h (i / B) hr
    unfold pairRootsOK at h1
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
    have := h1 t (by rw [← hti]; exact mem_chunk _ B i hB hi)
    exact this
  have key : ∀ r, D.m = r + 1 → ∀ x, (D.cfgK j k).sub D.m 0 x =
      (((D.cfgK j k).Ts 0).map fun t =>
        if (D.cfgK j k).condK 0 x t then (D.cfgK j k).sub r 1 (D.E.mc x t) else 0).sum := by
    intro r hr x
    have : (D.cfgK j k).sub D.m 0 x = (D.cfgK j k).sub (r + 1) 0 x :=
      congrArg (fun a => (D.cfgK j k).sub a 0 x) hr
    rw [this]; rfl
  have hm1 : D.m = (D.m - 1) + 1 := by omega
  unfold pairOK
  rw [key (D.m - 1) hm1, beq_iff_eq, List.sum_eq_zero_iff]
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  rcases hall t ht with h2 | h2
  · simp [h2]
  · simp [h2]

end CertData

end CFSG.LeanEval.Ore.CertKitOm
