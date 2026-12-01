module

public import LeanEval.Ore.Sporadic.J4.Loc.E23Basic
public import CFSG.Sporadic.J4.QTProof
public import CFSG.Sporadic.J4
public import CFSG.Sporadic.J4.QT2AMod
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked word identities in `Hj ≤ J4`

`wordProd xJ w₁ = wordProd xJ w₂` follows from `Nat.beq (W w₁) (W w₂) = true`, where `W w` is the
`Nat`-encoded `112 × 112` matrix of the word (kernel arithmetic, `quickRfl`).
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open CFSG.KC.J4Q CFSG.KD.J4Q CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native CFSG.Sporadic.J4.QT
open CertificateChecks.KernelJ4Q Matrix

/-- the encoded matrix of a word -/
@[expose] noncomputable def Wenc (w : List Int) : Nat := wordJ c rm one [L0, L1, L2] [L0i, L1i, L2i] w

theorem word_eq_of_beq {w₁ w₂ : List Int} (h : Nat.beq (Wenc w₁) (Wenc w₂) = true) :
    wordProd xJ w₁ = wordProd xJ w₂ := by
  have hM := CFSG.Sporadic.J4.j4Facts.mat
  have e1 := enc_wordRows hK loc_gens loc_invs w₁
  have e2 := enc_wordRows hK loc_gens loc_invs w₂
  have h' : eqRows (wordRows (locMats ()) (locInvs ()) w₁) (wordRows (locMats ()) (locInvs ()) w₂)
      = true := by
    rw [eqRows_of e1 e2]; exact h
  have e := congrArg rowsMatrix (eqRows_iff.1 h')
  rw [← Mx_wordProd hM w₁, ← Mx_wordProd hM w₂] at e
  exact Mx_injective e

theorem rowsMatrix_inj_wf {X Y : Array V2} (hX : WfA X) (hY : WfA Y)
    (h : rowsMatrix X = rowsMatrix Y) : X = Y := by
  obtain ⟨hXs, hXw⟩ := hX
  obtain ⟨hYs, hYw⟩ := hY
  rw [Array.all_eq_true] at hXw hYw
  refine Array.ext (hXs.trans hYs.symm) fun i h1 h2 => ?_
  have hi : i < 112 := hXs ▸ h1
  have hrow : ∀ j : Fin 112, X[i].toVec j = Y[i].toVec j := fun j => by
    have := congrFun (congrFun h ⟨i, hi⟩) j
    simpa [rowsMatrix_apply, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2] using this
  exact (V2.toVec_inj (hXw i h1) (hYw i h2)).1 (funext hrow)

theorem word_ne_of_beq {w₁ w₂ : List Int} (h0 : (Nat.beq (Wenc w₁) (Wenc w₂) == false) = true) :
    wordProd xJ w₁ ≠ wordProd xJ w₂ := by
  have h : Nat.beq (Wenc w₁) (Wenc w₂) = false := by simpa using h0
  intro heq
  have hM := CFSG.Sporadic.J4.j4Facts.mat
  have e1 := enc_wordRows hK loc_gens loc_invs w₁
  have e2 := enc_wordRows hK loc_gens loc_invs w₂
  have hmat := congrArg Mx heq
  rw [Mx_wordProd hM w₁, Mx_wordProd hM w₂] at hmat
  have h' := eqRows_iff.2 (rowsMatrix_inj_wf e1.1 e2.1 hmat)
  rw [eqRows_of e1 e2] at h'
  have h2 : Nat.beq (Wenc w₁) (Wenc w₂) = true := h'
  rw [h2] at h
  exact absurd h (by decide)

end CFSG.LeanEval.Ore.J4P
