module

public import Certificates.Kernel.SporSch.Tits.Inv2266
public import LeanEval.Ore.Lie.Tits.Gen
public import CFSG.Sporadic.Schreier.TitsInv
public import CFSG.Certificates.Kernel.SporSch.TitsEnum5QSound
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Tits group: commutator certificate checker (kernel)

The Tits group `titsD` acts on 1755 points.  This file defines the table-based checker for the
commutator property: a leaf of a Schreier-type enumeration table represents the element `Y`,
and `Y ∘ B ∘ A = A ∘ B` for words `wa`, `wb` in the strong generators certifies that the
represented permutation is a commutator `⁅A, B⁆`.  The soundness lemmas (`commFn_sound`,
`commLeaf_sound`, `commLeafP_sound`, `leaves_all5`) turn a `Bool`-valued check, evaluated by
the kernel, into membership in `commutatorSet`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Tits.Kern

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KS.SporSch CFSG.KC.BfsPin
open CFSG.Sporadic.Schreier.Tits CFSG.Monster.B.Co2.Native CFSG.Certificates.Native
open CFSG.Monster.B.Co2
open CertificateChecks.KernelSpor CertificateChecks.KernelSporSch
open CertificateChecks.KernelSporSch.TitsInv CertificateChecks.KernelSporSch.TitsHelp

/-- `F` (a function on points) equals the commutator `⁅A, B⁆ = A B A⁻¹ B⁻¹` of the words `wa wb`:
`F ∘ B ∘ A = A ∘ B` pointwise. -/
@[expose] noncomputable def commFn (S SI : Nat → Nat) (F : Nat → Nat) (wa wb : List Int) : Bool :=
  bAnd(bAnd(lettersK (nat_lit 13) wa, lettersK (nat_lit 13) wb),
    allN 1755 (fun i => Nat.beq (F (wPt S SI wb (wPt S SI wa i))) (wPt S SI wa (wPt S SI wb i))))

@[expose] noncomputable def commLeaf (S SI : Nat → Nat) (wa wb : List Int)
    (t0 t1 t2 t3 t4 : Nat) : Bool :=
  commFn S SI (gptR t0 t1 t2 t3 t4) wa wb

theorem wPt_eq_wordIn {wd : List Int} (hl : lettersK 13 wd = true) (j : Fin 1755) :
    wPt TitsD.S TitsD.SI wd j = (wordIn 13 titsT wd j : ℕ) := by
  have h1 := wPt_sound bD13 hl j.2
  have h2 := rep_wordArr_titsT (lettersK_sound hl) j
  rw [← h1, ← h2]
  rfl


theorem commFn_sound {F : Nat → Nat} {wa wb : List Int} {σ : Equiv.Perm (Fin 1755)}
    (hF : ∀ j : Fin 1755, F j = σ j) (h : commFn TitsD.S TitsD.SI F wa wb = true) :
    ∃ a ∈ titsD, ∃ b ∈ titsD, σ = a * b * a⁻¹ * b⁻¹ := by
  unfold commFn at h
  obtain ⟨hl, hall⟩ := (bAnd_iff _ _).1 h
  obtain ⟨hla, hlb⟩ := (bAnd_iff _ _).1 hl
  set A := wordIn 13 titsT wa with hA
  set B := wordIn 13 titsT wb with hB
  have key : ∀ i : Fin 1755, σ (B (A i)) = A (B i) := by
    intro i
    have e := Nat.eq_of_beq_eq_true (allN_spec hall i i.2)
    have ha1 := wPt_eq_wordIn hla i
    have hb1 := wPt_eq_wordIn hlb (A i)
    have ha2 := wPt_eq_wordIn hla (B i)
    have hb2 := wPt_eq_wordIn hlb i
    rw [ha1] at e
    rw [hb1] at e
    rw [hb2] at e
    rw [ha2] at e
    have e' : F ((B (A i) : Fin 1755) : ℕ) = ((A (B i) : Fin 1755) : ℕ) := e
    rw [hF] at e'
    exact Fin.ext e'
  have hmul : σ * B * A = A * B := Equiv.ext fun i => by
    simpa [Equiv.Perm.mul_apply] using key i
  refine ⟨A, wordIn_titsT_mem_titsD wa, B, wordIn_titsT_mem_titsD wb, ?_⟩
  have : σ = A * B * (B * A)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← mul_assoc]
    exact hmul
  rw [this]
  group

theorem commLeaf_sound {wa wb : List Int} {t0 t1 t2 t3 t4 : Nat}
    (c0 : canonK 1755 11 (mask 11) (1755 * 11) t0 = true)
    (c1 : canonK 1755 11 (mask 11) (1755 * 11) t1 = true)
    (c2 : canonK 1755 11 (mask 11) (1755 * 11) t2 = true)
    (c3 : canonK 1755 11 (mask 11) (1755 * 11) t3 = true)
    (c4 : canonK 1755 11 (mask 11) (1755 * 11) t4 = true)
    (h : commLeaf TitsD.S TitsD.SI wa wb t0 t1 t2 t3 t4 = true) {σ : Equiv.Perm (Fin 1755)}
    (hσ : Rep 1755 (unpack 1755 11 (prod5K 1755 11 (mask 11) t0 t1 t2 t3 t4)) σ) :
    ∃ a ∈ titsD, ∃ b ∈ titsD, σ = a * b * a⁻¹ * b⁻¹ := by
  obtain ⟨-, hP⟩ := gpt_facts c0 c1 c2 c3 c4
  refine commFn_sound (fun j => ?_) h
  rw [gptR_eq, ← (hP j j.2).1]
  exact hσ j

open CertificateChecks.KernelSporSch.TitsAbel CertificateChecks.KernelSpor.Tits2264 in
/-- word `wd` of the strong generators is well-formed and its packed value is canonical. -/
@[expose] noncomputable def okWd (wd : List Int) : Bool :=
  bAnd(wordEqK 1755 11 (mask 11) (pidn 1755 11) TitsD.S TitsD.SI 13 wd (wK wd),
    canonK 1755 11 (mask 11) (1755 * 11) (wK wd))

open CertificateChecks.KernelSporSch.TitsAbel in
/-- packed version of `commLeaf`: `Y ∘ B ∘ A = A ∘ B` with `Y` the leaf. -/
@[expose] noncomputable def commLeafP (wa wb : List Int) (t0 t1 t2 t3 t4 : Nat) : Bool :=
  strictB (prod5K 1755 11 (mask 11) t0 t1 t2 t3 t4) (fun Y =>
    bAnd(bAnd(okWd wa, okWd wb), Nat.beq (pc (pc Y (wK wb)) (wK wa)) (pc (wK wa) (wK wb))))

theorem strictB_eq' (y : Nat) (k : Nat → Bool) : strictB y k = k y := by
  cases y <;> rfl

open CertificateChecks.KernelSporSch.TitsAbel in
theorem commLeafP_sound {wa wb : List Int} {t0 t1 t2 t3 t4 : Nat}
    (c0 : canonK 1755 11 (mask 11) (1755 * 11) t0 = true)
    (c1 : canonK 1755 11 (mask 11) (1755 * 11) t1 = true)
    (c2 : canonK 1755 11 (mask 11) (1755 * 11) t2 = true)
    (c3 : canonK 1755 11 (mask 11) (1755 * 11) t3 = true)
    (c4 : canonK 1755 11 (mask 11) (1755 * 11) t4 = true)
    (h : commLeafP wa wb t0 t1 t2 t3 t4 = true) {σ : Equiv.Perm (Fin 1755)}
    (hσ : Rep 1755 (unpack 1755 11 (prod5K 1755 11 (mask 11) t0 t1 t2 t3 t4)) σ) :
    ∃ a ∈ titsD, ∃ b ∈ titsD, σ = a * b * a⁻¹ * b⁻¹ := by
  unfold commLeafP at h
  rw [strictB_eq'] at h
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
  have cY : canonK 1755 11 (mask 11) (1755 * 11)
      (prod5K 1755 11 (mask 11) t0 t1 t2 t3 t4) = true :=
    cc (cc (cc (cc c0 c1) c2) c3) c4
  clear eA eB hA1 hB1 h hh hA hB
  generalize wK wa = Aw at *
  generalize wK wb = Bw at *
  generalize prod5K 1755 11 (mask 11) t0 t1 t2 t3 t4 = Y at *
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

open Classical in
/-- the Boolean predicate on tables: every permutation represented by the table satisfies `R`. -/
@[expose] noncomputable def predP (R : Equiv.Perm (Fin 1755) → Prop) (a : Array ℕ) : Bool :=
  decide (∀ σ : Equiv.Perm (Fin 1755), Rep 1755 a σ → R σ)

theorem leaves_all5 {kS BP : Nat} {PS PSI LR TR TRI : Nat → Nat} {S : Array (Array Nat)}
    {base : Array Nat} {Q : Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    (R : Equiv.Perm (Fin 1755) → Prop)
    (hb : Binds 1755 11 PS kS 5 BP S base)
    (hp : allN kS (fun j => permOK 1755 11 (mask 11) (1755 * 11) (PS j) (PSI j)) = true)
    (hl : LevelsOK 1755 11 PS PSI LR TR TRI kS 5 BP)
    (hQ : ∀ k t0 t1 t2 t3 t4, canonK 1755 11 (mask 11) (1755 * 11) t0 = true →
      canonK 1755 11 (mask 11) (1755 * 11) t1 = true →
      canonK 1755 11 (mask 11) (1755 * 11) t2 = true →
      canonK 1755 11 (mask 11) (1755 * 11) t3 = true →
      canonK 1755 11 (mask 11) (1755 * 11) t4 = true → Q k t0 t1 t2 t3 t4 = true →
      ∀ σ : Equiv.Perm (Fin 1755), Rep 1755 (unpack 1755 11 (prod5K 1755 11 (mask 11) t0 t1 t2 t3 t4)) σ →
        R σ)
    (hall : all5K 1755 (1755 * 11) LR TR Q = true) :
    all5 1755 (rawLevels 1755 S base) (predP R) = true := by
  refine all5KQ_sound hb hp hl (fun k t0 t1 t2 t3 t4 c0 c1 c2 c3 c4 hinv hq => ?_) hall
  simp only [predP, decide_eq_true_eq]
  exact fun σ hσ => hQ k t0 t1 t2 t3 t4 c0 c1 c2 c3 c4 hq σ hσ

/-- decode a word packed with 5 bits per letter (`0` ends, `1..13` ↦ `+j`, `14..26` ↦ `-(c-13)`). -/
@[expose] noncomputable def decW : Nat → List Int :=
  fun x => Nat.rec (motive := fun _ => Nat → List Int) (fun _ => [])
    (fun _ ih x => Bool.rec (motive := fun _ => List Int) []
      (List.cons (Bool.rec (motive := fun _ => Int) (Int.negSucc (Nat.sub (Nat.land x (nat_lit 31)) (nat_lit 14)))
        (Int.ofNat (Nat.land x (nat_lit 31))) (Nat.ble (Nat.land x (nat_lit 31)) (nat_lit 13)))
        (ih (Nat.shiftRight x (nat_lit 5))))
      (Nat.blt (nat_lit 0) (Nat.land x (nat_lit 31)))) (nat_lit 16) x

@[expose] noncomputable def entryA (T k : Nat) : List Int :=
  decW (Nat.land (Nat.shiftRight T (Nat.mul (nat_lit 160) k)) (Nat.sub (Nat.shiftLeft (nat_lit 1) (nat_lit 80)) (nat_lit 1)))

@[expose] noncomputable def entryB (T k : Nat) : List Int :=
  decW (Nat.land (Nat.shiftRight T (Nat.add (Nat.mul (nat_lit 160) k) (nat_lit 80)))
    (Nat.sub (Nat.shiftLeft (nat_lit 1) (nat_lit 80)) (nat_lit 1)))

/-- the leaf check with a packed witness table. -/
@[expose] noncomputable def QW (T : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  fun k t0 t1 t2 t3 t4 => commLeafP (entryA T k) (entryB T k) t0 t1 t2 t3 t4

theorem QW_sound (tab : Nat) (k t0 t1 t2 t3 t4 : Nat)
    (c0 : canonK 1755 11 (mask 11) (1755 * 11) t0 = true)
    (c1 : canonK 1755 11 (mask 11) (1755 * 11) t1 = true)
    (c2 : canonK 1755 11 (mask 11) (1755 * 11) t2 = true)
    (c3 : canonK 1755 11 (mask 11) (1755 * 11) t3 = true)
    (c4 : canonK 1755 11 (mask 11) (1755 * 11) t4 = true)
    (hq : QW tab k t0 t1 t2 t3 t4 = true) (σ : Equiv.Perm (Fin 1755))
    (hσ : Rep 1755 (unpack 1755 11 (prod5K 1755 11 (mask 11) t0 t1 t2 t3 t4)) σ) :
    ∃ x ∈ titsD, ∃ y ∈ titsD, σ = x * y * x⁻¹ * y⁻¹ := by
  exact commLeafP_sound c0 c1 c2 c3 c4 hq hσ

/-- guarded leaf check: only leaves commuting with `G` need a witness. -/
@[expose] noncomputable def QWc (tab : Nat) (G : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  fun k t0 t1 t2 t3 t4 => bIf(commR G t0 t1 t2 t3 t4, QW tab k t0 t1 t2 t3 t4, true)

theorem commR_iff {G t0 t1 t2 t3 t4 : Nat}
    (hG : canonK 1755 11 (mask 11) (1755 * 11) G = true)
    (c0 : canonK 1755 11 (mask 11) (1755 * 11) t0 = true)
    (c1 : canonK 1755 11 (mask 11) (1755 * 11) t1 = true)
    (c2 : canonK 1755 11 (mask 11) (1755 * 11) t2 = true)
    (c3 : canonK 1755 11 (mask 11) (1755 * 11) t3 = true)
    (c4 : canonK 1755 11 (mask 11) (1755 * 11) t4 = true)
    {σ τ : Equiv.Perm (Fin 1755)}
    (hσ : Rep 1755 (unpack 1755 11 (prod5K 1755 11 (mask 11) t0 t1 t2 t3 t4)) σ)
    (hτ : Rep 1755 (unpack 1755 11 G) τ) :
    commR G t0 t1 t2 t3 t4 = true ↔ σ * τ = τ * σ := by
  obtain ⟨-, hP⟩ := gpt_facts c0 c1 c2 c3 c4
  obtain ⟨-, -, -, rG⟩ := canonK_facts hG
  have hs : ∀ j : Fin 1755, gptR t0 t1 t2 t3 t4 j = σ j := fun j => by
    rw [gptR_eq, ← (hP j j.2).1]
    exact hσ j
  have ht : ∀ j : Fin 1755, pgR G j = τ j := fun j => by
    rw [pgR_eq, ← unpack_getT j.2]
    exact hτ j
  constructor
  · intro h
    refine Equiv.ext fun i => Fin.ext ?_
    have e := Nat.eq_of_beq_eq_true (allN_spec h i i.2)
    rw [ht i, hs (τ i), hs i, ht (σ i)] at e
    simpa [Equiv.Perm.mul_apply] using e
  · intro h
    refine allN_of_forall fun i hi => ?_
    set j : Fin 1755 := ⟨i, hi⟩ with hj
    have h1 : (σ (τ j) : ℕ) = (τ (σ j) : ℕ) := by
      have := congrArg (fun f : Equiv.Perm (Fin 1755) => ((f j : Fin 1755) : ℕ)) h
      simpa [Equiv.Perm.mul_apply] using this
    have : Nat.beq (gptR t0 t1 t2 t3 t4 (pgR G j.val)) (pgR G (gptR t0 t1 t2 t3 t4 j.val)) = true := by
      rw [ht j, hs (τ j), hs j, ht (σ j), h1]
      exact Nat.beq_refl _
    exact this

theorem QWc_sound (tab : Nat) (G k t0 t1 t2 t3 t4 : Nat)
    (hG : canonK 1755 11 (mask 11) (1755 * 11) G = true)
    (c0 : canonK 1755 11 (mask 11) (1755 * 11) t0 = true)
    (c1 : canonK 1755 11 (mask 11) (1755 * 11) t1 = true)
    (c2 : canonK 1755 11 (mask 11) (1755 * 11) t2 = true)
    (c3 : canonK 1755 11 (mask 11) (1755 * 11) t3 = true)
    (c4 : canonK 1755 11 (mask 11) (1755 * 11) t4 = true)
    (hq : QWc tab G k t0 t1 t2 t3 t4 = true) (σ τ : Equiv.Perm (Fin 1755))
    (hσ : Rep 1755 (unpack 1755 11 (prod5K 1755 11 (mask 11) t0 t1 t2 t3 t4)) σ)
    (hτ : Rep 1755 (unpack 1755 11 G) τ) (hc : σ * τ = τ * σ) :
    ∃ x ∈ titsD, ∃ y ∈ titsD, σ = x * y * x⁻¹ * y⁻¹ := by
  have hcr := (commR_iff hG c0 c1 c2 c3 c4 hσ hτ).2 hc
  unfold QWc at hq
  change Bool.rec (motive := fun _ => Bool) true (QW tab k t0 t1 t2 t3 t4)
    (commR G t0 t1 t2 t3 t4) = true at hq
  rw [hcr] at hq
  exact QW_sound tab k t0 t1 t2 t3 t4 c0 c1 c2 c3 c4 hq σ hσ

end CFSG.LeanEval.Ore.Tits.Kern
