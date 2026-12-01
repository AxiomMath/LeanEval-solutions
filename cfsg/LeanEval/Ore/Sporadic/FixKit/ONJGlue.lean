module

public import LeanEval.Ore.Sporadic.FixKit.ONJInst
public import LeanEval.Ore.Sporadic.FixKit.ONJLink
public import LeanEval.Ore.Sporadic.FixKit.ONJLink0
public import LeanEval.Ore.Sporadic.FixKit.ONJLink1
public import LeanEval.Ore.Sporadic.FixKit.ONJLink2
public import LeanEval.Ore.Sporadic.FixKit.ONJLink3
public import LeanEval.Ore.Sporadic.FixKit.ONJLink4
public import Certificates.Kernel.SporCovBase.ONGlue
public import Certificates.Kernel.Sporadic.ON2.Split
public import CFSG.Sporadic.ON.Lines
public import CFSG.Certificates.Kernel.Spor.ONCSound

public section

/-! # FixKit for `O'N`, `J`: gluing the packed tables to the corpus tables

The tables `R0 … R4` (letters `ga, ga⁻¹, gb, gb⁻¹` and negation) are packed `Nat`s; the corpus
describes the same permutations as trees `ONW.A, …`.  `linkAll` assembles the six slice checks
`linkSl` (of `ONJLink0 … 4`) into `∀ s < 246, linkSl … = true` and `linkPt` extracts the pointwise
equality `tab T x = (Rn >>> 32 x) % 2^32` for `x < 245520`.
-/

namespace FixKit.ONJ

open CFSG.KC.Enum CFSG.KS CFSG.KS.ON CertificateChecks.KernelSpor CFSG.Sporadic.Th CFSG.Sporadic.ON
  CFSG.KD.SporCovBase.ON

theorem allN_of {n : Nat} {f : Nat → Bool} (h : allN n f = true) {i : Nat} (hi : i < n) : f i = true :=
  CFSG.KS.ONC.allN_spec' h i hi

theorem linkAll {T : Nat → Nat} {Rn : Nat}
    (h0 : allN 41 (fun s => linkSl T Rn (Nat.add 0 s)) = true)
    (h1 : allN 41 (fun s => linkSl T Rn (Nat.add 41 s)) = true)
    (h2 : allN 41 (fun s => linkSl T Rn (Nat.add 82 s)) = true)
    (h3 : allN 41 (fun s => linkSl T Rn (Nat.add 123 s)) = true)
    (h4 : allN 41 (fun s => linkSl T Rn (Nat.add 164 s)) = true)
    (h5 : allN 41 (fun s => linkSl T Rn (Nat.add 205 s)) = true) :
    ∀ s < 246, linkSl T Rn s = true := by
  intro s hs
  by_cases c0 : s < 41
  · have := allN_of h0 (i := s) c0
    rwa [show Nat.add 0 s = s by show 0 + s = s; omega] at this
  by_cases c1 : s < 82
  · have := allN_of h1 (i := s - 41) (by omega)
    rwa [show Nat.add 41 (s - 41) = s by show 41 + (s - 41) = s; omega] at this
  by_cases c2 : s < 123
  · have := allN_of h2 (i := s - 82) (by omega)
    rwa [show Nat.add 82 (s - 82) = s by show 82 + (s - 82) = s; omega] at this
  by_cases c3 : s < 164
  · have := allN_of h3 (i := s - 123) (by omega)
    rwa [show Nat.add 123 (s - 123) = s by show 123 + (s - 123) = s; omega] at this
  by_cases c4 : s < 205
  · have := allN_of h4 (i := s - 164) (by omega)
    rwa [show Nat.add 164 (s - 164) = s by show 164 + (s - 164) = s; omega] at this
  · have := allN_of h5 (i := s - 205) (by omega)
    rwa [show Nat.add 205 (s - 205) = s by show 205 + (s - 205) = s; omega] at this

theorem slice_entry (Rn s d : Nat) (hd : d < 1000) :
    ((((Rn >>> (32000 * s)) % 2 ^ 32000) >>> (32 * d)) % 4294967296) =
      (Rn >>> (32 * (s * 1000 + d))) % 4294967296 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e : (4294967296 : Nat) = 2 ^ 32 := by norm_num
  rw [e, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < 32
  · have : 32 * d + i < 32000 := by omega
    simp only [hi, this, decide_true, Bool.true_and]
    congr 1
    omega
  · simp [hi]

theorem linkPt {T : Nat → Nat} {Rn x : Nat} (h : ∀ s < 246, linkSl T Rn s = true) (hx : x < 245520) :
    tab T x = (Rn >>> (32 * x)) % 4294967296 := by
  have h1 := h (x / 1000) (by omega)
  unfold linkSl at h1
  rw [CertificateChecks.KernelSpor.ON.strictB_eq'] at h1
  have h2 := allN_of h1 (i := x % 1000) (by show x % 1000 < 1000; omega)
  have e : Nat.add (Nat.mul (x / 1000) 1000) (x % 1000) = x := by
    show x / 1000 * 1000 + x % 1000 = x
    omega
  simp only [e] at h2
  have hb : Nat.blt x 245520 = true := by rw [Nat.blt_eq]; exact hx
  simp only [hb] at h2
  have h3 := Nat.eq_of_beq_eq_true h2
  rw [h3]
  have := slice_entry Rn (x / 1000) (x % 1000) (by omega)
  have e2 : x / 1000 * 1000 + x % 1000 = x := by omega
  rw [e2] at this
  exact this

end FixKit.ONJ
