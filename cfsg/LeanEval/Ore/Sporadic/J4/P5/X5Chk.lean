module

public import CFSG.Sporadic.J4.QT2AMod
public import Certificates.Kernel.J4Q.QT2A
public import CFSG.Sporadic.J4.QTProof
public import CFSG.Sporadic.J4
public import LeanEval.Ore.Sporadic.J4.P5.X5Words
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked word identities in `C(5A) ≤ J4`

Letters `1..8` are the eight generators of `X0Sub = C(fiveElt)`, letter `9` is an element
`n ∈ Hj` with `n⁻¹ t n = t²` (`X5Words`).  `wordProd Y u = wordProd Y u'` follows from
`Nat.beq (Wy u) (Wy u') = true`.
-/

public section

namespace CFSG.LeanEval.Ore.J4P5

open CFSG.KC.J4Q CFSG.KD.J4Q CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native CFSG.Sporadic.J4.QT
  CFSG.Sporadic.J4.QT2A CertificateChecks.KernelJ4Q Matrix

@[expose] noncomputable def Y (m : ℕ) : J := el5 (bw.getD m [])

@[expose] def matsY : Array (Array V2) := (bw.map wR).toArray

@[expose] def invsY : Array (Array V2) := (bw.map fun w => wR (invW w)).toArray

@[expose] noncomputable def MS : List Nat := bw.map (wordJ c rm one G5 G5i)

@[expose] noncomputable def IS : List Nat := bw.map fun w => wordJ c rm one G5 G5i (invW w)

@[expose] noncomputable def Wy (u : List Int) : Nat := wordJ c rm one MS IS u

theorem bw_nz : ∀ w ∈ bw, ∀ l ∈ w, l ≠ 0 := by
  have h : bw.all (fun w => w.all (fun l => l != 0)) = true := by decide +kernel
  intro w hw l hl
  have := List.all_eq_true.1 h w hw
  have := List.all_eq_true.1 this l hl
  simpa using this

theorem getD_nz (m : ℕ) : ∀ l ∈ bw.getD m [], l ≠ 0 := by
  by_cases h : m < bw.length
  · rw [List.getD_eq_getElem _ _ h]; exact bw_nz _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem matsY_get (m : ℕ) : matsY[m]?.getD (idRows ()) = wR (bw.getD m []) := by
  by_cases h : m < bw.length
  · simp [matsY, h, List.getD_eq_getElem?_getD]
  · have h' : bw.length ≤ m := by omega
    simp [matsY, List.getD_eq_getElem?_getD, List.getElem?_eq_none h']
    rfl

theorem invsY_get (m : ℕ) : invsY[m]?.getD (idRows ()) = wR (invW (bw.getD m [])) := by
  by_cases h : m < bw.length
  · simp [invsY, h, List.getD_eq_getElem?_getD]
  · have h' : bw.length ≤ m := by omega
    simp [invsY, List.getD_eq_getElem?_getD, List.getElem?_eq_none h']
    rfl

theorem getN_map (f : List Int → Nat) (hf : f [] = one) :
    ∀ (l : List (List Int)) (k : ℕ), getN one (l.map f) k = f (l.getD k [])
  | [], k => by simpa [getN] using hf.symm
  | a :: l, 0 => rfl
  | a :: l, k + 1 => by simpa [getN] using getN_map f hf l k

theorem wordJ_nil (ms is : List Nat) : wordJ c rm one ms is [] = one := rfl

theorem enc_Wy (u : List Int) : WfA (wordRows matsY invsY u) ∧ encR (wordRows matsY invsY u) = Wy u := by
  refine enc_wordRows hK (fun k => ?_) (fun k => ?_) u
  · rw [matsY_get, MS, getN_map _ (wordJ_nil _ _) bw k]
    exact wR_enc _
  · rw [invsY_get, IS, getN_map (fun w => wordJ c rm one G5 G5i (invW w)) (wordJ_nil _ _) bw k]
    exact wR_enc _

section Mat

variable (hM : MatFacts)
include hM

theorem Mx_wordY (u : List Int) : Mx (wordProd Y u) = rowsMatrix (wordRows matsY invsY u) := by
  have h := rowsMatrix_wordRows (mats := matsY) (invs := invsY)
    (gs := fun m => ((Y m : J) : GL (Fin 112) (ZMod 2)))
    (fun m => by rw [matsY_get]; exact (Mx_el5 hM _).symm)
    (fun m => by
      have e : el5 (invW (bw.getD m [])) = (el5 (bw.getD m []))⁻¹ :=
        wordProd_invWord gen5 _ (getD_nz m)
      rw [invsY_get, ← Mx_el5 hM, e]
      simp [Mx, Y])
    u
  rw [h]
  have := wordProd_map (J.subtype) Y u
  have h2 := congrArg
    (fun x => ((x : GL (Fin 112) (ZMod 2)) : Matrix (Fin 112) (Fin 112) (ZMod 2))) this
  simpa [Mx] using h2

end Mat

theorem rowsMatrix_inj_wf {X Z : Array V2} (hX : WfA X) (hZ : WfA Z)
    (h : rowsMatrix X = rowsMatrix Z) : X = Z := by
  obtain ⟨hXs, hXw⟩ := hX
  obtain ⟨hZs, hZw⟩ := hZ
  rw [Array.all_eq_true] at hXw hZw
  refine Array.ext (hXs.trans hZs.symm) fun i h1 h2 => ?_
  have hi : i < 112 := hXs ▸ h1
  have hrow : ∀ j : Fin 112, X[i].toVec j = Z[i].toVec j := fun j => by
    have := congrFun (congrFun h ⟨i, hi⟩) j
    simpa [rowsMatrix_apply, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2] using this
  exact (V2.toVec_inj (hXw i h1) (hZw i h2)).1 (funext hrow)

theorem wy_eq_of_beq {u v : List Int} (h : Nat.beq (Wy u) (Wy v) = true) :
    wordProd Y u = wordProd Y v := by
  have hM := CFSG.Sporadic.J4.j4Facts.mat
  have e1 := enc_Wy u
  have e2 := enc_Wy v
  have h' : eqRows (wordRows matsY invsY u) (wordRows matsY invsY v) = true := by
    rw [eqRows_of e1 e2]; exact h
  have e := congrArg rowsMatrix (eqRows_iff.1 h')
  rw [← Mx_wordY hM, ← Mx_wordY hM] at e
  exact Mx_injective e

theorem wy_ne_of_beq {u v : List Int} (h0 : (Nat.beq (Wy u) (Wy v) == false) = true) :
    wordProd Y u ≠ wordProd Y v := by
  have h : Nat.beq (Wy u) (Wy v) = false := by simpa using h0
  intro heq
  have hM := CFSG.Sporadic.J4.j4Facts.mat
  have e1 := enc_Wy u
  have e2 := enc_Wy v
  have hmat := congrArg Mx heq
  rw [Mx_wordY hM, Mx_wordY hM] at hmat
  have h' := eqRows_iff.2 (rowsMatrix_inj_wf e1.1 e2.1 hmat)
  rw [eqRows_of e1 e2] at h'
  have h2 : Nat.beq (Wy u) (Wy v) = true := h'
  rw [h2] at h
  exact absurd h (by decide)

end CFSG.LeanEval.Ore.J4P5
