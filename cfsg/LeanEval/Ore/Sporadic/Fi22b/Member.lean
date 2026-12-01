module

public import LeanEval.Ore.Sporadic.Fi22b.Basic
public import Certificates.Kernel.Census.Fi22RDefs
public import Certificates.Kernel.Sporadic.Fi22.X2069Final
public import CFSG.Certificates.Kernel.Spor.SiftRSound
public import CFSG.Certificates.Kernel.Census.Sound
public import CFSG.Certificates.Kernel.Common.Harness
public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicFi22
public import Mathlib.Data.Fintype.Card

/-!
# Fi22: kernel membership test for packed permutations in `fi22P`

`memK x` runs the corpus sift `inXK` and checks that the code `x` is a permutation of the 3510
points (the points `pg 12 (mask 12) x i`, `i < 3510`, cover `[0, 3510)`); `memK_sound` produces the
permutation `σ ∈ fi22P` with `PR x σ`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.KC.Census CFSG.KS CFSG.ComponentClassification.RankTwoSporadic.Fi22
  CertificateChecks CertificateChecks.KernelCensus.Fi22K CFSG.Monster.B.Co2.Native
  CFSG.Certificates.Native

/-- the image points of `x`, as a bitmask -/
@[expose] noncomputable def imgMask (x : ℕ) : ℕ :=
  (List.range 3510).foldl (fun a i => a ||| 2 ^ dg x i) 0

/-- `x` is a permutation of the 3510 points (its image mask is `2^3510 - 1`) -/
@[expose] noncomputable def coverK (x : ℕ) : Bool := Nat.beq (imgMask x) (2 ^ 3510 - 1)

/-- membership test: corpus sift plus the permutation check -/
@[expose] noncomputable def memK (x : ℕ) : Bool := inXK x && coverK x

theorem foldl_img_testBit (f : ℕ → ℕ) (l : List ℕ) (a j : ℕ) :
    (l.foldl (fun a i => a ||| 2 ^ f i) a).testBit j = (a.testBit j || decide (∃ i ∈ l, f i = j)) := by
  induction l generalizing a with
  | nil => simp
  | cons q l ih =>
    rw [List.foldl_cons, ih]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, List.mem_cons]
    cases h1 : a.testBit j <;> by_cases h2 : f q = j <;> by_cases h3 : ∃ i ∈ l, f i = j <;>
      simp [h2, h3, eq_comm] <;> aesop

theorem inXK_sound (P : ℕ) (h : inXK P = true) : fi22InPT (unpackP 3510 12 P) = true := by
  unfold inXK at h
  obtain ⟨h0, h12⟩ := (bAnd_iff _ _).1 h
  obtain ⟨hr, hs⟩ := (bAnd_iff _ _).1 h12
  exact Raw.siftK_soundR KernelSpor.Fi22X.bindsP KernelSpor.Fi22X.permP KernelSpor.Fi22PC.hl rfl
    (Nat.eq_of_beq_eq_true h0) hr hs

theorem img_cover (f : ℕ → ℕ) (n : ℕ)
    (hc : (List.range n).foldl (fun a i => a ||| 2 ^ f i) 0 = 2 ^ n - 1) :
    (∀ i, i < n → f i < n) ∧ (∀ j, j < n → ∃ i, i < n ∧ f i = j) := by
  have key : ∀ j, ((List.range n).foldl (fun a i => a ||| 2 ^ f i) 0).testBit j =
      decide (∃ i ∈ List.range n, f i = j) := by
    intro j
    rw [foldl_img_testBit]
    simp
  constructor
  · intro i hi
    by_contra hge
    have h1 := key (f i)
    rw [hc, Nat.testBit_two_pow_sub_one] at h1
    have h0 : decide (f i < n) = false := by simpa using hge
    have h2 : decide (∃ i' ∈ List.range n, f i' = f i) = true := by
      simp only [decide_eq_true_eq]
      exact ⟨i, List.mem_range.2 hi, rfl⟩
    rw [h0, h2] at h1
    exact Bool.noConfusion h1
  · intro j hj
    have h1 := key j
    rw [hc, Nat.testBit_two_pow_sub_one] at h1
    have h0 : decide (j < n) = true := by simpa using hj
    rw [h0] at h1
    obtain ⟨i, hi, hij⟩ := of_decide_eq_true h1.symm
    exact ⟨i, List.mem_range.1 hi, hij⟩

theorem coverK_sound {x : ℕ} (h : coverK x = true) :
    (∀ i, i < 3510 → dg x i < 3510) ∧ (∀ j, j < 3510 → ∃ i, i < 3510 ∧ dg x i = j) :=
  img_cover (dg x) 3510 (Nat.eq_of_beq_eq_true h)

/-- **Soundness of the membership test.** -/
theorem memK_sound (x : ℕ) (h : memK x = true) :
    ∃ σ ∈ CFSG.Monster.B.Fischer.fi22P, PR x σ := by
  unfold memK at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨hr, hs⟩ := coverK_sound h2
  let f : Fin 3510 → Fin 3510 := fun i => ⟨dg x i, hr i i.2⟩
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨i, hi, hij⟩ := hs j j.2
    exact ⟨⟨i, hi⟩, Fin.ext hij⟩
  have hb : Function.Bijective f := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  let σ : P := Equiv.ofBijective f hb
  have hσ : ∀ i : Fin 3510, (σ i : ℕ) = dg x i := fun i => rfl
  refine ⟨σ, ?_, fun i => (hσ i).symm⟩
  have hrep : CFSG.Monster.B.Co2.Rep 3510 (unpackP 3510 12 x) σ := by
    intro i
    simp only [unpackP, hσ]
    rw [CFSG.Monster.B.Co2.getElem!_ofFn_nat _ i.2]
    rfl
  exact (fi22InPT_iff _ σ hrep).1 (inXK_sound x h1)

theorem memK_idC : memK idC = true := by decide +kernel

theorem memK_S0 : memK (CertificateChecks.KernelSpor.Fi22PC.S 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi22S
