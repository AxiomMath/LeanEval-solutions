module

public import LeanEval.Ore.Lie.Tits.KernB
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Finite subgroups of `titsD` given by tables

A subgroup with `k` elements `E i = wordIn 13 titsT (W i)` (words in the 13 strong generators) with
packed values `XL i`, multiplication table `M` and inverse table `I`, certified by the kernel.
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

/-- kernel-friendly `List.getD`. -/
@[expose] noncomputable def nthN : List Nat → Nat → Nat :=
  fun L n => List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun x _ ih n => Nat.rec (motive := fun _ => Nat) x (fun n' _ => ih n') n) L n

@[expose] noncomputable def nthW : List (List Int) → Nat → List Int :=
  fun L n => List.rec (motive := fun _ => Nat → List Int) (fun _ => [])
    (fun x _ ih n => Nat.rec (motive := fun _ => List Int) x (fun n' _ => ih n') n) L n

/-- the word `wd` evaluates to the canonical packed permutation `X`. -/
@[expose] noncomputable def okX (wd : List Int) (X : Nat) : Bool :=
  bAnd(wordEqK 1755 11 (mask 11) (pidn 1755 11) TitsD.S TitsD.SI 13 wd X,
    canonK 1755 11 (mask 11) (1755 * 11) X)

@[expose] noncomputable def finSubOK (k : Nat) (W : List (List Int)) (XL M I : List Nat) : Bool :=
  bAnd(allN k (fun i => okX (nthW W i) (nthN XL i)),
  bAnd(allN k (fun i => allN k (fun j => bAnd(Nat.blt (nthN M (Nat.add (Nat.mul i k) j)) k,
    Nat.beq (pc (nthN XL i) (nthN XL j)) (nthN XL (nthN M (Nat.add (Nat.mul i k) j)))))),
  bAnd(allN k (fun i => bAnd(Nat.blt (nthN I i) k,
    Nat.beq (pc (nthN XL i) (nthN XL (nthN I i))) (nthN XL (nat_lit 0)))),
  allN k (fun i => allN i (fun j => neK 1755 11 (mask 11) (1755 * 11) (nthN XL i) (nthN XL j))))))

theorem okX_sound {wd : List Int} {X : Nat} (h : okX wd X = true) :
    canonK 1755 11 (mask 11) (1755 * 11) X = true ∧
      Rep 1755 (unpack 1755 11 X) (wordIn 13 titsT wd) := by
  unfold okX at h
  obtain ⟨h1, h2⟩ := (bAnd_iff _ _).1 h
  have lA := (wordEqK_sound ⟨bD13.1, bD13.2.1⟩ bD13.2.2 h1).2
  have eA := (wordEqK_sound ⟨bD13.1, bD13.2.1⟩ bD13.2.2 h1).1
  exact ⟨h2, eA ▸ rep_wordArr_titsT lA⟩

theorem finSub_sound {k : Nat} {W : List (List Int)} {XL M I : List Nat}
    (h : finSubOK k W XL M I = true) (h0 : nthW W 0 = []) (hk : 0 < k) :
    ∃ P : Subgroup titsD, Nat.card P = k ∧
      ∀ g : titsD, g ∈ P ↔ ∃ i, i < k ∧ (g : Equiv.Perm (Fin 1755)) = wordIn 13 titsT (nthW W i) := by
  unfold finSubOK at h
  obtain ⟨hW, h⟩ := (bAnd_iff _ _).1 h
  obtain ⟨hM, h⟩ := (bAnd_iff _ _).1 h
  obtain ⟨hI, hD⟩ := (bAnd_iff _ _).1 h
  set E : ℕ → Equiv.Perm (Fin 1755) := fun i => wordIn 13 titsT (nthW W i) with hE
  have hC : ∀ i < k, canonK 1755 11 (mask 11) (1755 * 11) (nthN XL i) = true :=
    fun i hi => (okX_sound (allN_spec hW i hi)).1
  have hR : ∀ i < k, Rep 1755 (unpack 1755 11 (nthN XL i)) (E i) :=
    fun i hi => (okX_sound (allN_spec hW i hi)).2
  have hmul : ∀ i < k, ∀ j < k, ∃ m < k, E i * E j = E m := by
    intro i hi j hj
    have := allN_spec (allN_spec hM i hi) j hj
    obtain ⟨hm, he⟩ := (bAnd_iff _ _).1 this
    have hm' := Nat.blt_eq.mp hm
    refine ⟨_, hm', ?_⟩
    have e := congrArg (unpack 1755 11) (Nat.eq_of_beq_eq_true he)
    rw [← cu (hC i hi) (hC j hj)] at e
    have h1 : Rep 1755 (compA 1755 (unpack 1755 11 (nthN XL i)) (unpack 1755 11 (nthN XL j)))
        (E i * E j) := rep_compA (hR i hi) (hR j hj)
    rw [e] at h1
    exact Rep.unique h1 (hR _ hm')
  have hone : E 0 = 1 := by
    show wordIn 13 titsT (nthW W 0) = 1
    rw [h0]
    rfl
  have hinv : ∀ i < k, ∃ j < k, E i * E j = 1 := by
    intro i hi
    have := allN_spec hI i hi
    obtain ⟨hm, he⟩ := (bAnd_iff _ _).1 this
    have hm' := Nat.blt_eq.mp hm
    refine ⟨_, hm', ?_⟩
    have e := congrArg (unpack 1755 11) (Nat.eq_of_beq_eq_true he)
    rw [← cu (hC i hi) (hC _ hm')] at e
    have h1 : Rep 1755 (compA 1755 (unpack 1755 11 (nthN XL i)) (unpack 1755 11 (nthN XL (nthN I i))))
        (E i * E (nthN I i)) := rep_compA (hR i hi) (hR _ hm')
    rw [e] at h1
    rw [← hone]
    exact Rep.unique h1 (hR 0 hk)
  have hinj : ∀ i < k, ∀ j < i, E i ≠ E j := by
    intro i hi j hj hEq
    have hjk : j < k := by omega
    have := neK_sound (allN_spec (allN_spec hD i hi) j hj)
    have h2 : eqA 1755 (unpack 1755 11 (nthN XL i)) (unpack 1755 11 (nthN XL j)) = true :=
      (eqA_iff (hR i hi) (hR j hjk)).2 hEq
    rw [this] at h2
    exact Bool.false_ne_true h2
  have hmem : ∀ i, (E i) ∈ titsD := fun i => wordIn_titsT_mem_titsD _
  let P : Subgroup titsD :=
    { carrier := {g | ∃ i, i < k ∧ (g : Equiv.Perm (Fin 1755)) = E i}
      mul_mem' := by
        rintro a b ⟨i, hi, hai⟩ ⟨j, hj, hbj⟩
        obtain ⟨m, hm, hmeq⟩ := hmul i hi j hj
        exact ⟨m, hm, by simp [hai, hbj, hmeq]⟩
      one_mem' := ⟨0, hk, by simp [hone]⟩
      inv_mem' := by
        rintro a ⟨i, hi, hai⟩
        obtain ⟨j, hj, hij⟩ := hinv i hi
        refine ⟨j, hj, ?_⟩
        have : (E i)⁻¹ = E j := inv_eq_of_mul_eq_one_right hij
        simp [hai, this] }
  refine ⟨P, ?_, fun g => Iff.rfl⟩
  let f : Fin k → P := fun i => ⟨⟨E i, hmem i⟩, i, i.2, rfl⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      by_contra hne
      have hne' : (a : ℕ) ≠ b := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
      · exact hinj b b.2 a hlt (by
          have := congrArg (fun z : P => ((z : titsD) : Equiv.Perm (Fin 1755))) hab
          simpa [f] using this.symm)
      · exact hinj a a.2 b hlt (by
          have := congrArg (fun z : P => ((z : titsD) : Equiv.Perm (Fin 1755))) hab
          simpa [f] using this)
    · rintro ⟨⟨g, hg⟩, i, hi, hgi⟩
      exact ⟨⟨i, hi⟩, Subtype.ext (Subtype.ext hgi.symm)⟩
  rw [← Nat.card_eq_of_bijective f hbij]
  simp

theorem finSub_rep {k : Nat} {W : List (List Int)} {XL M I : List Nat}
    (h : finSubOK k W XL M I = true) {i : Nat} (hi : i < k) :
    canonK 1755 11 (mask 11) (1755 * 11) (nthN XL i) = true ∧
      Rep 1755 (unpack 1755 11 (nthN XL i)) (wordIn 13 titsT (nthW W i)) := by
  unfold finSubOK at h
  obtain ⟨hW, -⟩ := (bAnd_iff _ _).1 h
  exact okX_sound (allN_spec hW i hi)

end CFSG.LeanEval.Ore.Tits.Sylow
