module

public import LeanEval.Ore.Lie.Tits.Kern
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Tits group: packed commutator predicate

Soundness of the packed (bit-compressed) version of the commutator check from `Tits.Kern`:
`commP_sound`, `predP_spec`, and `mem_commSet_of_perm'`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Tits.Kern

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KS.SporSch CFSG.KC.BfsPin
open CFSG.Sporadic.Schreier.Tits CFSG.Monster.B.Co2.Native CFSG.Certificates.Native
open CFSG.Monster.B.Co2
open CertificateChecks.KernelSpor CertificateChecks.KernelSporSch
open CertificateChecks.KernelSporSch.TitsInv CertificateChecks.KernelSporSch.TitsHelp

open CertificateChecks.KernelSporSch.TitsAbel in
/-- `Y ∘ B ∘ A = A ∘ B` for the words `wa wb` and a packed element `Y`. -/
@[expose] noncomputable def commP (Y : Nat) (wa wb : List Int) : Bool :=
  bAnd(bAnd(okWd wa, okWd wb), Nat.beq (pc (pc Y (wK wb)) (wK wa)) (pc (wK wa) (wK wb)))

open CertificateChecks.KernelSporSch.TitsAbel in
theorem commP_sound {Y : Nat} (cY : canonK 1755 11 (mask 11) (1755 * 11) Y = true)
    {wa wb : List Int} (h : commP Y wa wb = true) {σ : Equiv.Perm (Fin 1755)}
    (hσ : Rep 1755 (unpack 1755 11 Y) σ) :
    ∃ a ∈ titsD, ∃ b ∈ titsD, σ = a * b * a⁻¹ * b⁻¹ := by
  unfold commP at h
  obtain ⟨hh, he⟩ := (bAnd_iff _ _).1 h
  obtain ⟨hA, hB⟩ := (bAnd_iff _ _).1 hh
  obtain ⟨hA1, hA2⟩ := (bAnd_iff _ _).1 hA
  obtain ⟨hB1, hB2⟩ := (bAnd_iff _ _).1 hB
  have lA := (wordEqK_sound ⟨bD13.1, bD13.2.1⟩ bD13.2.2 hA1).2
  have lB := (wordEqK_sound ⟨bD13.1, bD13.2.1⟩ bD13.2.2 hB1).2
  have eA := wa_eq hA1
  have eB := wa_eq hB1
  have rA : Rep 1755 (unpack 1755 11 (wK wa)) (wordIn 13 titsT wa) := eA ▸ rep_wordArr_titsT lA
  have rB : Rep 1755 (unpack 1755 11 (wK wb)) (wordIn 13 titsT wb) := eB ▸ rep_wordArr_titsT lB
  clear eA eB hA1 hB1 h hh hA hB
  generalize wK wa = Aw at *
  generalize wK wb = Bw at *
  have e := Nat.eq_of_beq_eq_true he
  have e2 := congrArg (unpack 1755 11) e
  rw [← cu (cc cY hB2) hA2, ← cu cY hB2, ← cu hA2 hB2] at e2
  have h1 : Rep 1755 (compA 1755 (compA 1755 (unpack 1755 11 Y) (unpack 1755 11 Bw))
      (unpack 1755 11 Aw)) (σ * wordIn 13 titsT wb * wordIn 13 titsT wa) :=
    rep_compA (rep_compA hσ rB) rA
  have h2 : Rep 1755 (compA 1755 (unpack 1755 11 Aw) (unpack 1755 11 Bw))
      (wordIn 13 titsT wa * wordIn 13 titsT wb) := rep_compA rA rB
  rw [e2] at h1
  have hmul : σ * wordIn 13 titsT wb * wordIn 13 titsT wa =
      wordIn 13 titsT wa * wordIn 13 titsT wb := Rep.unique h1 h2
  refine ⟨_, wordIn_titsT_mem_titsD wa, _, wordIn_titsT_mem_titsD wb, ?_⟩
  have : σ = wordIn 13 titsT wa * wordIn 13 titsT wb *
      (wordIn 13 titsT wb * wordIn 13 titsT wa)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← mul_assoc]
    exact hmul
  rw [this]
  group

theorem predP_spec (R : Equiv.Perm (Fin 1755) → Prop) {a : Array ℕ} (h : predP R a = true)
    {σ : Equiv.Perm (Fin 1755)} (hσ : Rep 1755 a σ) : R σ := by
  classical
  unfold predP at h
  have := of_decide_eq_true h
  exact this σ hσ

theorem mem_commSet_of_perm' {g : titsD}
    (h : ∃ x ∈ titsD, ∃ y ∈ titsD, (g : Equiv.Perm (Fin 1755)) = x * y * x⁻¹ * y⁻¹) :
    g ∈ commutatorSet titsD := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  refine mem_commutatorSet_iff.2 ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext ?_⟩
  simpa [commutatorElement_def] using hxy.symm

end CFSG.LeanEval.Ore.Tits.Kern
