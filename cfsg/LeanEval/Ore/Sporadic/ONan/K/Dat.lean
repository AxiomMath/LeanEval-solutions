module

public import LeanEval.Ore.Sporadic.ONan.K.Idx
public import LeanEval.Ore.Sporadic.ONan.K.Abs2
public import CFSG.Certificates.Kernel.Spor.RawOrbHead

/-!
# O'Nan, class certificate of `L3(7):2`: the embedding of the 5586-point orbit

`Pre` holds the packed data: the vector indices `x_i` of the `n` points (`18` bits each), the images
of the points under the generators `a' = gw wA`, `b' = gw wB` (`13` bits each), and the words.
The Boolean checks `ptsOK, injOK, tabOK, actOK, rootOK` are evaluated by the kernel
(`decide +kernel`); `emb` turns them into an injective map `Fin n → Fin nLines` that `a', b'` act
on through the permutations `A, B`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.ONK

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw
open CFSG.Sporadic.ON CFSG.Sporadic.ON.Native CFSG.F3.Native CFSG.Sporadic.Fi23.Native
open CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm.Native
open Equiv

/-- digit `i` of `w`-bit packed data -/
@[expose] noncomputable def rd (w N i : ℕ) : ℕ := pg w (mask w) N i

structure Pre where
  n : ℕ
  XS : ℕ
  TA : ℕ
  TB : ℕ
  wA : List ℕ
  wB : List ℕ

namespace Pre

variable (P : Pre)

@[expose] noncomputable def xs (i : ℕ) : ℕ := rd 18 P.XS i

@[expose] noncomputable def ptsOK : Bool := (List.range P.n).all fun i => decide (P.xs i < 245520)

@[expose] noncomputable def tabOK (T : ℕ) : Bool := (List.range P.n).all fun i => decide (rd 13 T i < P.n)

@[expose] noncomputable def injAux : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | i, k + 1, m => !m.testBit (lv (P.xs i)) && injAux (i + 1) k (m ||| (1 <<< lv (P.xs i)))

@[expose] noncomputable def injOK : Bool := P.injAux 0 P.n 0

@[expose] noncomputable def actOK (w : List ℕ) (T : ℕ) : Bool :=
  (List.range P.n).all fun i => decide (lv (wap w (P.xs i)) = lv (P.xs (rd 13 T i)))

end Pre

@[expose] noncomputable def rootOK (w : List ℕ) : Bool := decide (lv (wap w 0) = lv 0)

theorem injAux_sound (P : Pre) : ∀ (k i m : ℕ), P.injAux i k m = true →
    (∀ j < k, ¬ m.testBit (lv (P.xs (i + j)))) ∧
    ∀ j < k, ∀ j' < k, lv (P.xs (i + j)) = lv (P.xs (i + j')) → j = j' := by
  intro k
  induction k with
  | zero => intro i m _; exact ⟨fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  | succ k ih =>
    intro i m h
    simp only [Pre.injAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := ih (i + 1) _ h2
    have h1' : ¬ m.testBit (lv (P.xs i)) := by simpa using h1
    -- the later points avoid the line of `x_i`
    have hne : ∀ j < k, lv (P.xs (i + 1 + j)) ≠ lv (P.xs i) := by
      intro j hj he
      have := ih1 j hj
      apply this
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [he]
    refine ⟨fun j hj => ?_, fun j hj j' hj' he => ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hjp
      · simpa using h1'
      · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
        have := ih1 j0 (by omega)
        intro hc
        apply this
        rw [Nat.testBit_or]
        simp only [Bool.or_eq_true]
        left
        rw [show i + 1 + j0 = i + (j0 + 1) by omega]; exact hc
    · rcases Nat.eq_zero_or_pos j with rfl | hjp <;> rcases Nat.eq_zero_or_pos j' with rfl | hjp'
      · rfl
      · obtain ⟨j0, rfl⟩ : ∃ j0, j' = j0 + 1 := ⟨j' - 1, by omega⟩
        exfalso
        apply hne j0 (by omega)
        rw [show i + 1 + j0 = i + (j0 + 1) by omega]; simpa using he.symm
      · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
        exfalso
        apply hne j0 (by omega)
        rw [show i + 1 + j0 = i + (j0 + 1) by omega]; simpa using he
      · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
        obtain ⟨j1, rfl⟩ : ∃ j1, j' = j1 + 1 := ⟨j' - 1, by omega⟩
        have := ih2 j0 (by omega) j1 (by omega) (by
          rw [show i + 1 + j0 = i + (j0 + 1) by omega, show i + 1 + j1 = i + (j1 + 1) by omega]; exact he)
        omega

end CFSG.LeanEval.Ore.ONK
