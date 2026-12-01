module

public import Certificates.Kernel.ThCent.Leaf3C
public import LeanEval.Ore.Sporadic.ThK.K7
public import LeanEval.Ore.Sporadic.ThK.K8
public import LeanEval.Ore.Sporadic.ThK.Wit
public import LeanEval.Ore.Sporadic.ThK.Outer

/-!
# `|C_Th(3A)| ≤ 12737088`

Exact bound from the three `K`-classes `K27` (the corpus `C3A` word), `K7`, `K8` fusing into `3A`:
`|C(z)| · (139776 + 17472 + 17472) ≤ 3510 · |K|`.
-/

public section

namespace CertificateChecks.KernelThCent

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel CFSG.Sporadic.Bridge CFSG.KC.Th CFSG.KC.ThCent
  CFSG.KC.Th.Spec CFSG.KC.Th.Spec.DceStr CFSG.KD CFSG.KD.ThCent TauCeti

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

theorem class_C' [Finite P] (hP : Nat.card P = thOrder) (hK : Nat.card K ≤ 634023936)
    {R H1 : ℕ → ℕ} {w FL CS CM : List ℕ} {o r i1 j1 Hi N1 m1 : ℕ}
    (hmisc : classMisc ThB.LT ThA.CB ThB.HB ThB.GB ThB.OB SV ThB.osh ThB.owd ThB.om ThB.NO
      w FL CS CM o r i1 j1 Hi N1 m1 = true)
    (hdiff : ∀ i < 9, diffChunk SV R H1 ThB.NO BF (psOf (wordM ThB.LT w) (Nat.sub o 1))
      (FL.map (DceS.mat ThA.CB)) i1 i = true)
    (hsel : ∀ i < 9, selChunk R ThB.NO CS i = true)
    (hcomm : ∀ i < 18, commChunk ThB.HB ThB.TB
      (mul24 (mul24 (gmN ThB.HB ThB.GB j1) (wordM ThB.LT w)) Hi) ThB.nT CM i = true) :
    ∃ ht : wval gen w ∈ K,
      Nat.card (Subgroup.centralizer ({(⟨wval gen w, ht⟩ : K)} : Set K)) ≤ N1 * m1 := by
  obtain ⟨ht, -, -, hc, -, -⟩ := class_P hP hK thcDceData thcDce_chk hsh hNB hNO hnT hsv hpt
    (by rw [thcDce_LT, thcDce_CB, thcDce_HB, thcDce_GB, thcDce_OB, thcDce_osh, thcDce_owd,
      thcDce_om, thcDce_NO]; exact hmisc)
    (by rw [thcDce_NO, thcDce_LT, thcDce_CB]; exact hdiff) (by rw [thcDce_NO]; exact hsel)
    (by rw [thcDce_HB, thcDce_TB, thcDce_GB, thcDce_LT, thcDce_nT]; exact hcomm) mD
    (fun D' _ => (Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  exact ⟨ht, hc⟩

variable (h : KernelFacts)
include h

theorem card_centralizer_z3A_le_exact (z : J) (hz : 𝕄 z = pkMat W.Z3A) :
    Nat.card (Subgroup.centralizer ({z} : Set J)) ≤ 12737088 := by
  have := h.finite
  obtain ⟨ψ, hψ, hx, hA, hB, hBi, hk⟩ := psi h
  obtain ⟨ht0, -, -, hc0, hinv0, hfix0⟩ := class_T (card_P_eq h) (hKc h).le C3A.misc
    C3A.diff.all C3A.sel.all C3A.comm.all C3A.or1.all C3A.or2.all C3A.or3.all C3A.or4.all
    C3A.or5.all C3A.or6.all C3A.or7.all C3A.or8.all C3A.or9.all C3A.or10.all
  obtain ⟨ht1, hc1⟩ := class_C' (card_P_eq h) (hKc h).le CFSG.LeanEval.Ore.ThK.K7.misc
    CFSG.LeanEval.Ore.ThK.K7.diff CFSG.LeanEval.Ore.ThK.K7.sel CFSG.LeanEval.Ore.ThK.K7.comm
  obtain ⟨ht2, hc2⟩ := class_C' (card_P_eq h) (hKc h).le CFSG.LeanEval.Ore.ThK.K8.misc
    CFSG.LeanEval.Ore.ThK.K8.diff CFSG.LeanEval.Ore.ThK.K8.sel CFSG.LeanEval.Ore.ThK.K8.comm
  have hz0 := conj_wit hx hA hB hBi hk W.w3A W.d3A z hz
  have hz1 := conj_wit hx hA hB hBi hk CFSG.LeanEval.Ore.ThK.w7 CFSG.LeanEval.Ore.ThK.d7 z hz
  have hz2 := conj_wit hx hA hB hBi hk CFSG.LeanEval.Ore.ThK.w8 CFSG.LeanEval.Ore.ThK.d8 z hz
  have m1 := Gen.andB_left CFSG.LeanEval.Ore.ThK.K7.misc
  have m2 := Gen.andB_left CFSG.LeanEval.Ore.ThK.K8.misc
  have hw1 := allLt_spec (Gen.andB_left (Gen.andB_left m1))
  have hw2 := allLt_spec (Gen.andB_left (Gen.andB_left m2))
  have hr1 : ordRank CFSG.LeanEval.Ore.ThK.K7.o CFSG.LeanEval.Ore.ThK.K7.r
      (wordM ThB.LT CFSG.LeanEval.Ore.ThK.K7.word) = true := Gen.andB_right (Gen.andB_left m1)
  have hr2 : ordRank CFSG.LeanEval.Ore.ThK.K8.o CFSG.LeanEval.Ore.ThK.K8.r
      (wordM ThB.LT CFSG.LeanEval.Ore.ThK.K8.word) = true := Gen.andB_right (Gen.andB_left m2)
  have e1 : C3A.o = CFSG.LeanEval.Ore.ThK.K7.o := by decide +kernel
  have e2 : C3A.o = CFSG.LeanEval.Ore.ThK.K8.o := by decide +kernel
  rw [← e1] at hr1
  rw [← e2] at hr2
  have hn1 : C3A.r ≠ CFSG.LeanEval.Ore.ThK.K7.r := by decide +kernel
  have hn2 : C3A.r ≠ CFSG.LeanEval.Ore.ThK.K8.r := by decide +kernel
  have hnc01 := not_conj_of_rank hn1 ht0 ht1 hinv0 hw1 hr1
  have hnc02 := not_conj_of_rank hn2 ht0 ht2 hinv0 hw2 hr2
  have hmu : muOK C3C.MU thcDceData.ThB_LT = true := by rw [thcDce_LT]; exact C3C.mu
  obtain ⟨-, hinv1⟩ := CFSG.Sporadic.Th.Kernel.outer_inv_P (card_P_eq h) thcDceData thcDce_chk hsh
    hmu hw1 (by rw [thcDce_LT]; rw [e1] at hr1; exact hr1)
    (by rw [thcDce_LT]; decide +kernel)
  have hnc12 : ¬IsConj (⟨wval gen CFSG.LeanEval.Ore.ThK.K7.word, ht1⟩ : K)
      ⟨wval gen CFSG.LeanEval.Ore.ThK.K8.word, ht2⟩ := by
    intro hc
    obtain ⟨g, hg⟩ := isConj_iff.1 hc
    have e : (g : P) * wval gen CFSG.LeanEval.Ore.ThK.K7.word * (g : P)⁻¹ =
        wval gen CFSG.LeanEval.Ore.ThK.K8.word := congrArg Subtype.val hg
    have h1 := hinv1 g g.2 _ hw2 e
    rw [thcDce_LT] at h1
    have h2 : jv2 C3C.MU (wordM ThB.LT CFSG.LeanEval.Ore.ThK.K8.word) = false := by decide +kernel
    rw [h2] at h1
    exact absurd h1 (by decide)
  have hsd : ∀ i j : Fin 3, i ≠ j →
      ¬IsConj (![⟨wval gen C3A.word, ht0⟩, ⟨wval gen CFSG.LeanEval.Ore.ThK.K7.word, ht1⟩,
        ⟨wval gen CFSG.LeanEval.Ore.ThK.K8.word, ht2⟩] i : K)
        (![⟨wval gen C3A.word, ht0⟩, ⟨wval gen CFSG.LeanEval.Ore.ThK.K7.word, ht1⟩,
        ⟨wval gen CFSG.LeanEval.Ore.ThK.K8.word, ht2⟩] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hnc01
    · exact hnc02
    · exact fun hc => hnc01 hc.symm
    · exact absurd rfl hij
    · exact hnc12
    · exact fun hc => hnc02 hc.symm
    · exact fun hc => hnc12 hc.symm
    · exact absurd rfl hij
  have key : Nat.card (Subgroup.centralizer ({z} : Set J)) *
      ∑ i : Fin 3, 634023936 / (![C3A.N1 * C3A.m1, CFSG.LeanEval.Ore.ThK.K7.N1 *
        CFSG.LeanEval.Ore.ThK.K7.m1, CFSG.LeanEval.Ore.ThK.K8.N1 * CFSG.LeanEval.Ore.ThK.K8.m1] i) ≤
        (∑ D', fixB (C3A.N1 * C3A.m1) (nOf C3A.OR1 C3A.OR2 C3A.OR3 C3A.OR4 C3A.OR5 C3A.OR6
          C3A.OR7 C3A.OR8 C3A.OR9 C3A.OR10) D') * 634023936 :=
    card_centralizer_mul_le_of_conj (hKc h)
      ![⟨wval gen C3A.word, ht0⟩, ⟨wval gen CFSG.LeanEval.Ore.ThK.K7.word, ht1⟩,
        ⟨wval gen CFSG.LeanEval.Ore.ThK.K8.word, ht2⟩]
      ![C3A.N1 * C3A.m1, CFSG.LeanEval.Ore.ThK.K7.N1 * CFSG.LeanEval.Ore.ThK.K7.m1,
        CFSG.LeanEval.Ore.ThK.K8.N1 * CFSG.LeanEval.Ore.ThK.K8.m1]
      (fun i => by fin_cases i; exacts [hc0, hc1, hc2]) hsd 0 hfix0 ψ hψ z
      (fun i => by fin_cases i; exacts [hz0, hz1, hz2])
  rw [show ∑ i : Fin 3, 634023936 / (![C3A.N1 * C3A.m1, CFSG.LeanEval.Ore.ThK.K7.N1 *
        CFSG.LeanEval.Ore.ThK.K7.m1, CFSG.LeanEval.Ore.ThK.K8.N1 * CFSG.LeanEval.Ore.ThK.K8.m1] i)
      = 174720 by decide +kernel,
    show ∑ D', fixB (C3A.N1 * C3A.m1) (nOf C3A.OR1 C3A.OR2 C3A.OR3 C3A.OR4 C3A.OR5 C3A.OR6
      C3A.OR7 C3A.OR8 C3A.OR9 C3A.OR10) D' = 3510 by decide +kernel] at key
  omega

end CertificateChecks.KernelThCent

end
