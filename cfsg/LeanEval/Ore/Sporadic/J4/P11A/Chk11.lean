module

public import CFSG.Sporadic.Schreier.J4SElevenBase1
public import Certificates.Kernel.SporSch.J4S11.Facts
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked word identities in `N(Q11) = ⟨nrm₁, nrm₂⟩ ≤ J4`

`el w = signedWord nrm₁ nrm₂ w` (letters `±1`, `±2`).  `Fw w` is the `Nat`-encoded matrix of `w` computed from
the literal `Nat` pairs `H1`, `H2` of the corpus certificate (`J4E7`), so equalities `el u = el v` follow
from `Nat.beq (Fw u) (Fw v) = true` (kernel arithmetic).
-/

public section

namespace CFSG.LeanEval.Ore.J4P11A

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Sporadic.GLQ CFSG.Sporadic.SmallF2
  CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelSporSch.J4E7 CFSG.KC.J4Q CFSG.KD.J4Q
  CFSG.KS.SporSch.J4B CFSG.KC.Loop

@[expose] noncomputable def el (w : List ℤ) : J := signedWord nrm₁ nrm₂ w

theorem el_append (u v : List ℤ) : el (u ++ v) = el u * el v := by
  simp [el, signedWord, List.map_append, List.prod_append]

theorem el_nil : el [] = 1 := by simp [el, signedWord]

theorem rep_el (w : List ℤ) : Rep Sp φ (el w) (wordP H1n H2n w) := rep_wordP rep_nrm₁ rep_nrm₂ w

@[expose] def okL (w : List ℤ) : Bool := w.all fun l => l == 1 || l == -1 || l == 2 || l == -2

theorem okL_sound {w : List ℤ} (h : okL w = true) : ∀ l ∈ w, l = 1 ∨ l = -1 ∨ l = 2 ∨ l = -2 := by
  intro l hl
  have := List.all_eq_true.1 h l hl
  simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using this

/-- the `Nat`-encoded matrix of the word -/
@[expose] noncomputable def Fw (w : List ℤ) : ℕ := wFK c rm one H1.1 H1.2 H2.1 H2.2 w one

theorem pair_word {w : List ℤ} (hw : okL w = true) :
    PairOK (wordP H1n H2n w) (Fw w) (wSK c rm one H1.1 H1.2 H2.1 H2.2 w one) :=
  wordP_ok' hK hH1 hH2 w (okL_sound hw)

theorem el_eq_Fw {u v : List ℤ} (hu : okL u = true) (hv : okL v = true)
    (h : Nat.beq (Fw u) (Fw v) = true) : el u = el v := by
  have pu := pair_word hu
  have pv := pair_word hv
  have e : (wordP H1n H2n u).1 = (wordP H1n H2n v).1 :=
    enc_inj pu.1.1 pv.1.1 (by rw [pu.1.2, pv.1.2]; exact Nat.eq_of_beq_eq_true h)
  refine eq_of_rep_check (rep_el u) (rep_el v) ?_
  change ((wordP H1n H2n u).1 == (wordP H1n H2n v).1) = true
  rw [e]; exact beq_self_eq_true _

theorem el_ne_one {u : List ℤ} (hu : okL u = true)
    (h : notB (Nat.beq (vecJ rm (nat_lit 1) (Fw u)) (nat_lit 1)) = true) : el u ≠ 1 := by
  have pu := pair_word hu
  have hv := CFSG.KS.SporSch.J4E.vne_sound hK pu.1.1 (by rw [pu.1.2]; exact h)
  intro e
  apply Sp.toVec_ne hv
  rw [Sp.toVec_vmul (Sp.unit_wf _) (rep_el u).1, (rep_el u).2.2.1, e, map_one, Matrix.vecMul_one]

theorem test1 : Nat.beq (Fw [-1,-2,-2,-1,2,1,2,-1,-2,-2,-1,2,1,2]) (Fw [-1,-2,-2,-1,2,1,2,-1,-2,-2,-1,2,1,2]) = true := by
  quickRfl

end CFSG.LeanEval.Ore.J4P11A
