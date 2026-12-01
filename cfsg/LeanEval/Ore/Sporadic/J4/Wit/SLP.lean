module

public import Certificates.Kernel.J4Count.Fix5Base
public import CFSG.Certificates.Kernel.J4Q.CovTabSound
public import CFSG.Sporadic.J4.QT2AMod

/-!
# Straight-line programs over `J4` checked in the Nat-encoded matrix model

A *base* is a word over the five letters `g5 = [xJ0, xJ1, xJ2, a, b]` (`QT2A.gen5`, letters `±1 … ±5`).  An SLP is a list of
operations on registers (a register is a pair `(M, M⁻¹)` of encoded matrices): `(0, i, j)` = product of registers `i`, `j`,
`(1, i, _)` = inverse of register `i` (swap).  `slp_comm`: if `[X, Y]` computed from the encoded registers equals
register `T`, then `⁅e X, e Y⁆ = e T` for the semantic elements.
-/

public section

open scoped commutatorElement

namespace CFSG.LeanEval.Ore.J4Wit

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2A CFSG.Sporadic.J4.Native
  CFSG.KC.J4Q CFSG.KD.J4Q CertificateChecks.KernelJ4Q CertificateChecks.KernelJ4Count
  CertificateChecks.KernelJ4Count.Five CFSG.KS.J4CovTab

/-- encoded matrix of a `g5`-word, and of its inverse word -/
@[expose] noncomputable def wP (w : List Int) : ℕ × ℕ :=
  (wordJ c rm one G5L G5iL w, wordJ c rm one G5L G5iL (invWord w))

/-- `jRep` for both a register component and its inverse -/
@[expose] def PRep (p : ℕ × ℕ) (g : J) : Prop := jRep p.1 g ∧ jRep p.2 g⁻¹

theorem PRep.one : PRep (one, one) 1 := by
  have h := (jModel hK).one
  exact ⟨h, by rw [inv_one]; exact h⟩

theorem PRep.mul {p q : ℕ × ℕ} {g h : J} (hp : PRep p g) (hq : PRep q h) :
    PRep (mulJ c rm p.1 q.1, mulJ c rm q.2 p.2) (g * h) :=
  ⟨(jModel hK).mul hp.1 hq.1, by rw [mul_inv_rev]; exact (jModel hK).mul hq.2 hp.2⟩

theorem PRep.inv {p : ℕ × ℕ} {g : J} (hp : PRep p g) : PRep (p.2, p.1) g⁻¹ :=
  ⟨hp.2, by rw [inv_inv]; exact hp.1⟩

theorem jRep_el5 (w : List Int) : jRep (wP w).1 (el5 w) := by
  obtain ⟨hw, he⟩ := enc_wordRows hK g5_gens g5_invs w
  refine ⟨wordRows (g5Mats ()) (g5Invs ()) w, hw, he, ?_⟩
  show rowsMatrix _ = Mx (wordProd gen5 w)
  have e := wordProd_map J.subtype gen5 w
  have e2 : ((wordProd gen5 w : J) : GL (Fin 112) (ZMod 2)) =
      wordProd (fun m => ((gen5 m : J) : GL (Fin 112) (ZMod 2))) w := e
  rw [Mx_apply, e2]
  exact rowsMatrix_wordRows (g5Mats_spec matFacts) (g5Invs_spec matFacts) w

theorem jRep_el5_inv {w : List Int} (hw : ∀ l ∈ w, l ≠ 0) : jRep (wP w).2 (el5 w)⁻¹ := by
  have h := jRep_el5 (invWord w)
  have e : el5 (invWord w) = (el5 w)⁻¹ := wordProd_invWord gen5 w hw
  rw [e] at h
  exact h

theorem PRep_wP {w : List Int} (hw : ∀ l ∈ w, l ≠ 0) : PRep (wP w) (el5 w) :=
  ⟨jRep_el5 w, jRep_el5_inv hw⟩

/-! ### straight-line programs -/

@[expose] def dflt : ℕ × ℕ := (one, one)

/-- one SLP step on encoded registers: `(0,i,j)` product, `(1,i,_)` inverse -/
@[expose] noncomputable def stepP (r : Array (ℕ × ℕ)) (op : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  if op.1 = 0 then
    (mulJ c rm (r.getD op.2.1 dflt).1 (r.getD op.2.2 dflt).1,
      mulJ c rm (r.getD op.2.2 dflt).2 (r.getD op.2.1 dflt).2)
  else ((r.getD op.2.1 dflt).2, (r.getD op.2.1 dflt).1)

@[expose] noncomputable def runP (b : Array (ℕ × ℕ)) (ops : List (ℕ × ℕ × ℕ)) : Array (ℕ × ℕ) :=
  ops.foldl (fun r op => r.push (stepP r op)) b

/-- the same step on group elements -/
@[expose] noncomputable def stepE (r : Array J) (op : ℕ × ℕ × ℕ) : J :=
  if op.1 = 0 then r.getD op.2.1 1 * r.getD op.2.2 1 else (r.getD op.2.1 1)⁻¹

@[expose] noncomputable def runE (b : Array J) (ops : List (ℕ × ℕ × ℕ)) : Array J :=
  ops.foldl (fun r op => r.push (stepE r op)) b

theorem getD_push' {α : Type*} (a : Array α) (x d : α) (k : ℕ) :
    (a.push x).getD k d = if k < a.size then a.getD k d else if k = a.size then x else d := by
  by_cases h1 : k < a.size
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, h1, Nat.ne_of_lt h1]
  · by_cases h2 : k = a.size
    · subst h2; simp [Array.getD_eq_getD_getElem?, Array.getElem?_push]
    · have : a[k]? = none := Array.getElem?_eq_none (by omega)
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, h1, h2, this]

theorem PRep.dflt : PRep dflt 1 := PRep.one

theorem run_inv (ops : List (ℕ × ℕ × ℕ)) :
    ∀ (rs : Array (ℕ × ℕ)) (es : Array J), rs.size = es.size →
      (∀ k, PRep (rs.getD k dflt) (es.getD k 1)) →
      (runP rs ops).size = (runE es ops).size ∧
        ∀ k, PRep ((runP rs ops).getD k dflt) ((runE es ops).getD k 1) := by
  induction ops with
  | nil => intro rs es hs h; exact ⟨hs, h⟩
  | cons op ops ih =>
    intro rs es hs h
    have step : PRep (stepP rs op) (stepE es op) := by
      unfold stepP stepE
      split_ifs
      · exact (h _).mul (h _)
      · exact (h _).inv
    refine ih (rs.push (stepP rs op)) (es.push (stepE es op)) (by simp [hs]) fun k => ?_
    rw [getD_push', getD_push']
    by_cases hk : k < rs.size
    · have hk' : k < es.size := by omega
      simp only [hk, hk', if_true]; exact h k
    · have hk' : ¬ k < es.size := by omega
      simp only [hk, hk', if_false]
      by_cases hk2 : k = rs.size
      · have hk2' : k = es.size := by omega
        simp only [hk2, hk2', if_true, hs, if_true]; exact step
      · have hk2' : ¬ k = es.size := by omega
        simp only [hk2, hk2', if_false]; exact PRep.dflt

theorem base_inv (ws : List (List Int)) (hws : ∀ w ∈ ws, ∀ l ∈ w, l ≠ 0) :
    ∀ k, PRep ((ws.map wP).toArray.getD k dflt) ((ws.map el5).toArray.getD k 1) := by
  intro k
  by_cases hk : k < ws.length
  · have e1 : (ws.map wP).toArray.getD k dflt = wP (ws[k]) := by
      simp [Array.getD_eq_getD_getElem?, List.getElem?_map, hk]
    have e2 : (ws.map el5).toArray.getD k 1 = el5 (ws[k]) := by
      simp [Array.getD_eq_getD_getElem?, List.getElem?_map, hk]
    rw [e1, e2]
    exact PRep_wP (hws _ (List.getElem_mem hk))
  · have e1 : (ws.map wP).toArray.getD k dflt = dflt := by
      simp [Array.getD_eq_getD_getElem?, List.getElem?_map, List.getElem?_eq_none (by omega : ws.length ≤ k)]
    have e2 : (ws.map el5).toArray.getD k 1 = 1 := by
      simp [Array.getD_eq_getD_getElem?, List.getElem?_map, List.getElem?_eq_none (by omega : ws.length ≤ k)]
    rw [e1, e2]
    exact PRep.dflt

/-- register `k` of the encoded run, for bases `ws` -/
@[expose] noncomputable def regAt (ws : List (List Int)) (ops : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ × ℕ :=
  (runP (ws.map wP).toArray ops).getD k dflt

/-- the group element of register `k` -/
@[expose] noncomputable def eltAt (ws : List (List Int)) (ops : List (ℕ × ℕ × ℕ)) (k : ℕ) : J :=
  (runE (ws.map el5).toArray ops).getD k 1

/-- the Boolean check: the encoded commutator of registers `X`, `Y` equals register `T` -/
@[expose] noncomputable def commOK (ws : List (List Int)) (ops : List (ℕ × ℕ × ℕ)) (X Y T : ℕ) : Bool :=
  Nat.beq (mulJ c rm (mulJ c rm (regAt ws ops X).2 (regAt ws ops Y).2)
    (mulJ c rm (regAt ws ops X).1 (regAt ws ops Y).1)) (regAt ws ops T).1

/-- **SLP commutator checker** -/
theorem slp_comm (ws : List (List Int)) (hws : ∀ w ∈ ws, ∀ l ∈ w, l ≠ 0) (ops : List (ℕ × ℕ × ℕ))
    (X Y T : ℕ) (h : commOK ws ops X Y T = true) :
    ⁅(eltAt ws ops X)⁻¹, (eltAt ws ops Y)⁻¹⁆ = eltAt ws ops T := by
  obtain ⟨-, hI⟩ := run_inv ops (ws.map wP).toArray (ws.map el5).toArray (by simp) (base_inv ws hws)
  have hx : PRep (regAt ws ops X) (eltAt ws ops X) := hI X
  have hy : PRep (regAt ws ops Y) (eltAt ws ops Y) := hI Y
  have hT : PRep (regAt ws ops T) (eltAt ws ops T) := hI T
  have hm := (jModel hK).mul ((jModel hK).mul hx.2 hy.2) ((jModel hK).mul hx.1 hy.1)
  have hN := Nat.eq_of_beq_eq_true h
  rw [hN] at hm
  have e := (jModel hK).inj hm hT.1
  rw [commutatorElement_def, inv_inv, inv_inv]
  simpa only [mul_assoc] using e

end CFSG.LeanEval.Ore.J4Wit
