module

public import LeanEval.Ore.Sporadic.Fi23.BigWit

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables

/-- `F` is the set of fixed points of the `e`-th power of the permutation of `cs` -/
@[expose] def fxChk (cs : List PA) (e : ℕ) (F : List ℕ) : Bool :=
  decide F.Nodup && F.all (fun y => decide (y < 31671)) &&
    (List.range 31671).all fun y =>
      decide (y ∈ F) == decide ((fun z => Fi23Tab.fast.path.ev cs z)^[e] y = y)

@[expose] def fxAllB (cs : List PA) (L : List (ℕ × List ℕ)) : Bool := L.all fun p => fxChk cs p.1 p.2

theorem fxChk_sound {cs : List PA} {e : ℕ} {F : List ℕ} (hv : Fi23Tab.fast.path.Valid cs)
    (h : fxChk cs e F = true) :
    F.Nodup ∧ (∀ y ∈ F, y < 31671) ∧ (∀ y < 31671, (y ∈ F ↔ app (Fi23Tab.fast.path.perm cs ^ e) y = y)) := by
  unfold fxChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun y hy => by simpa using h2 y hy, fun y hy => ?_⟩
  have := h3 y (List.mem_range.2 hy)
  rw [← iter_ev ⟨hv, rfl⟩ e y hy]
  simpa using this

theorem fxAll_sound {cs : List PA} {L : List (ℕ × List ℕ)} (hv : Fi23Tab.fast.path.Valid cs)
    (h : fxAllB cs L = true) :
    ∀ fp ∈ L.map (fun p => (p.2, p.2)), ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 31671) ∧
      (∀ y ∈ fp.2, y < 31671) ∧
      (∀ y < 31671, (y ∈ fp.1 ↔ app (Fi23Tab.fast.path.perm cs ^ e) y = y)) ∧
      (∀ y < 31671, (y ∈ fp.2 ↔ app (Fi23Tab.fast.path.perm cs ^ e) y = y)) := by
  intro fp hfp
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hfp
  have := fxChk_sound hv (List.all_eq_true.1 h p hp)
  exact ⟨p.1, this.1, this.1, this.2.1, this.2.1, this.2.2, this.2.2⟩

end CFSG.LeanEval.Ore.Fi23S.Asm
