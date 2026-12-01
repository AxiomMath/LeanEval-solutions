module

public import LeanEval.Ore.Lie.GaussAbstract.Iter
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Reversing the pivot order of a rank-two `GaussCore`

`GaussAbstract.iterate` treats the relative simple roots in the order `0, 1, …`; only the steps
`j < k` need the dirt bound `bad j k`, and the last root needs only `3 < |A j|`.  For a rank-two core
`C` the reversed core `C.swap2 bad'` has the same groups and root elements, with `j` replaced by
`Fin.rev j`, and the torus filtration `Hge 0 = C.Hge 0 ⊇ range (C.tor 0) ⊇ ⊥`.

Used for ³D₄(q): pivoting on the short orbit (`F_{q³}`) first and the long root (`F_q`) last
brings the threshold from `q ≥ 5` down to `q ≥ 4`.
-/

public section

namespace CFSG.LeanEval.Ore.GaussAbstract

variable {G : Type*} [Group G] {A : Fin 2 → Type} [∀ j, Field (A j)]

/-- the coroot torus map as a hom -/
@[expose] def GaussCore.torHom {n : ℕ} {A : Fin n → Type} [∀ j, Field (A j)] (C : GaussCore G n A)
    (j : Fin n) : (A j)ˣ →* G :=
  MonoidHom.mk' (C.tor j) (C.tor_mul j)

/-- torus filtration of the reversed core -/
@[expose] def GaussCore.swapHge (C : GaussCore G 2 A) (m : ℕ) : Subgroup G :=
  if m = 0 then C.Hge 0 else if m = 1 then (C.torHom 0).range else ⊥

theorem GaussCore.tor_mem_range (C : GaussCore G 2 A) (s : (A 0)ˣ) :
    C.tor 0 s ∈ (C.torHom 0).range :=
  ⟨s, rfl⟩

theorem GaussCore.range_le_hge0 (C : GaussCore G 2 A) : (C.torHom 0).range ≤ C.Hge 0 := by
  rintro _ ⟨s, rfl⟩
  exact C.tor_mem_hge 0 s

/-- **The reversed rank-two core** (pivot on `1` first, then `0`), with new avoidance counts `bad'`. -/
@[expose] def GaussCore.swap2 (C : GaussCore G 2 A) (bad' : Fin 2 → Fin 2 → ℕ) :
    GaussCore G 2 (fun j => A (Fin.rev j)) where
  Pos := C.Pos
  Neg := C.Neg
  Tor := C.Tor
  Adj := C.Adj
  Levi j := C.Levi (Fin.rev j)
  Rad j := C.Rad (Fin.rev j)
  NegRad j := C.NegRad (Fin.rev j)
  Hge := C.swapHge
  x j := C.x (Fin.rev j)
  y j := C.y (Fin.rev j)
  tor j := C.tor (Fin.rev j)
  bad := bad'
  x_add j := C.x_add (Fin.rev j)
  y_add j := C.y_add (Fin.rev j)
  x_zero j := C.x_zero (Fin.rev j)
  y_zero j := C.y_zero (Fin.rev j)
  tor_mul j := C.tor_mul (Fin.rev j)
  tor_one j := C.tor_one (Fin.rev j)
  x_mem_pos j := C.x_mem_pos (Fin.rev j)
  y_mem_neg j := C.y_mem_neg (Fin.rev j)
  x_mem_levi j := C.x_mem_levi (Fin.rev j)
  y_mem_levi j := C.y_mem_levi (Fin.rev j)
  tor_mem_tor j := C.tor_mem_tor (Fin.rev j)
  tor_mem_hge j t := by
    fin_cases j
    · exact C.hge_anti (Nat.zero_le 1) (C.tor_mem_hge 1 t)
    · exact C.tor_mem_range t
  tor_le_levi j := C.tor_le_levi (Fin.rev j)
  x_mem_adj j := C.x_mem_adj (Fin.rev j)
  y_mem_adj j := C.y_mem_adj (Fin.rev j)
  rank_one j := C.rank_one (Fin.rev j)
  rad_le_pos j := C.rad_le_pos (Fin.rev j)
  negrad_le_neg j := C.negrad_le_neg (Fin.rev j)
  conj_rad j := C.conj_rad (Fin.rev j)
  conj_negrad j := C.conj_negrad (Fin.rev j)
  x_mem_rad hkj c := C.x_mem_rad (Fin.rev_injective.ne hkj) c
  pos_decomp j := C.pos_decomp (Fin.rev j)
  neg_decomp j := C.neg_decomp (Fin.rev j)
  tor_comm := C.tor_comm
  tor_conj j := C.tor_conj (Fin.rev j)
  hge_le_tor m := by
    unfold GaussCore.swapHge
    split_ifs
    · exact C.hge_le_tor 0
    · rintro _ ⟨s, rfl⟩
      exact C.tor_mem_tor 0 s
    · exact bot_le
  hge_anti {m m'} h := by
    unfold GaussCore.swapHge
    split_ifs <;> first | exact le_rfl | exact bot_le | exact C.range_le_hge0 | omega
  hge_top := by simp [GaussCore.swapHge]
  hge_decomp j {t} ht := by
    fin_cases j
    · simp only [GaussCore.swapHge, if_pos] at ht
      obtain ⟨s0, T1, hT1, rfl⟩ := C.hge_decomp 0 ht
      obtain ⟨s1, T2, hT2, rfl⟩ := C.hge_decomp 1 hT1
      have hT2' : T2 ∈ C.Hge 2 := hT2
      rw [C.hge_top, Subgroup.mem_bot] at hT2'
      subst hT2'
      refine ⟨s1, C.tor 0 s0, ?_, ?_⟩
      · simp only [GaussCore.swapHge]
        exact C.tor_mem_range s0
      · rw [mul_one]
        exact C.tor_comm (C.tor_mem_tor 0 s0) (C.tor_mem_tor 1 s1)
    · simp only [GaussCore.swapHge] at ht
      obtain ⟨s, rfl⟩ := ht
      exact ⟨s, 1, by simp [GaussCore.swapHge], (mul_one _).symm⟩

/-- `Inv 0` transfers from `C` to the reversed core (all coordinates are read off as before). -/
theorem GaussCore.inv0_swap2 (C : GaussCore G 2 A) (bad' : Fin 2 → Fin 2 → ℕ) {V T U : G}
    (h : Inv C 0 V T U) : Inv (C.swap2 bad') 0 V T U := by
  obtain ⟨hV, hT, hU, hC⟩ := h
  refine ⟨hV, ?_, hU, fun k _ => ?_⟩
  · change T ∈ C.swapHge 0
    simpa [GaussCore.swapHge] using hT
  · exact hC (Fin.rev k) (Nat.zero_le _)

end CFSG.LeanEval.Ore.GaussAbstract
