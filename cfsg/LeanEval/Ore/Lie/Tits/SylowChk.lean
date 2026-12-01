module

public import LeanEval.Ore.Lie.Tits.FinSub
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Tits group: Sylow subgroup checkers

Generic Boolean checkers (`comm_all`, `fix_all`) for a finite subgroup given by a table of
words: every element is a commutator, and every nontrivial element has the prescribed number
of fixed points on the 1755 points.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Tits.Sylow

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KS.SporSch CFSG.KC.BfsPin
open CFSG.Sporadic.Schreier.Tits CFSG.Monster.B.Co2.Native CFSG.Certificates.Native
open CFSG.Monster.B.Co2
open CertificateChecks.KernelSpor CertificateChecks.KernelSporSch
open CertificateChecks.KernelSporSch.TitsInv CertificateChecks.KernelSporSch.TitsHelp
open CertificateChecks.KernelSporSch.TitsAbel
open CFSG.LeanEval.Ore.Tits.Kern

/-- number of `i < n` with `f i`. -/
@[expose] noncomputable def cntK (n : Nat) (f : Nat → Bool) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nat_lit 0)
    (fun i ih => Nat.add ih (Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 1) (f i))) n

theorem cntK_eq (f : Nat → Bool) (n : Nat) :
    cntK n f = ((Finset.range n).filter (fun i => f i = true)).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cntK n f + (Bool.rec (motive := fun _ => Nat) 0 1 (f n)) = _
    rw [ih, Finset.range_add_one, Finset.filter_insert]
    cases hf : f n
    · simp [hf]
    · simp only [hf, if_true]
      rw [Finset.card_insert_of_notMem (by simp)]

theorem card_fix_of_cnt {σ : Equiv.Perm (Fin 1755)} {X : Nat} {c : Nat}
    (hc : canonK 1755 11 (mask 11) (1755 * 11) X = true)
    (hσ : Rep 1755 (unpack 1755 11 X) σ)
    (h : Nat.beq (cntK 1755 (fun p => Nat.beq (pgR X p) p)) c = true) :
    Nat.card {p : Fin 1755 // σ p = p} = c := by
  rw [← Nat.eq_of_beq_eq_true h, cntK_eq]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : ((Finset.range 1755).filter (fun i => Nat.beq (pgR X i) i = true)).card =
      ((Finset.univ : Finset (Fin 1755)).filter (fun p => σ p = p)).card := by
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)⟩ ) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hir, hif⟩ := Finset.mem_filter.1 hi
      have hi' := Finset.mem_range.1 hir
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      apply Fin.ext
      have e := Nat.eq_of_beq_eq_true hif
      rw [pgR_eq, ← unpack_getT hi'] at e
      exact (hσ ⟨i, hi'⟩).symm.trans e
    · intro a b _ _ hab
      exact congrArg Fin.val hab
    · intro p hp
      have hp' := (Finset.mem_filter.1 hp).2
      refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 p.2, ?_⟩, Fin.ext rfl⟩
      have e : pgR X p = p := by rw [pgR_eq, ← unpack_getT p.2, hσ p, hp']
      rw [e]
      exact Nat.beq_refl _
  exact this.symm

theorem comm_all {k : Nat} {W : List (List Int)} {XL M I : List Nat} {Wa Wb : List (List Int)}
    (h : finSubOK k W XL M I = true)
    (hcomm : allN k (fun i => commP (nthN XL i) (nthW Wa i) (nthW Wb i)) = true) :
    ∀ i < k, ∃ x ∈ titsD, ∃ y ∈ titsD,
      wordIn 13 titsT (nthW W i) = x * y * x⁻¹ * y⁻¹ := by
  intro i hi
  obtain ⟨hc, hr⟩ := finSub_rep h hi
  exact commP_sound hc (allN_spec hcomm i hi) hr

theorem fix_all {k : Nat} {W : List (List Int)} {XL M I : List Nat} {c : Nat}
    (h : finSubOK k W XL M I = true)
    (hfix : allN k (fun i => Bool.rec (motive := fun _ => Bool)
      (Nat.beq (cntK 1755 (fun p => Nat.beq (pgR (nthN XL i) p) p)) c) true (Nat.beq i 0)) = true) :
    ∀ i < k, i ≠ 0 →
      Nat.card {p : Fin 1755 // (wordIn 13 titsT (nthW W i)) p = p} = c := by
  intro i hi hi0
  obtain ⟨hc, hr⟩ := finSub_rep h hi
  have := allN_spec hfix i hi
  have hb : Nat.beq i 0 = false := by
    cases hh : Nat.beq i 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hh) hi0
  rw [hb] at this
  exact card_fix_of_cnt hc hr this

end CFSG.LeanEval.Ore.Tits.Sylow
