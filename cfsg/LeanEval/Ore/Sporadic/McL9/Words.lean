module

public import LeanEval.Ore.Sporadic.McL.Export
public import LeanEval.Ore.Sporadic.McL9.Data

/-!
# McL: the outer automorphism `conj o` and the fusion data on the two classes of order 9

Word evaluation on the 275 points through packed tables; the certificates of `Data.lean` give
* `o` normalises `Gp`,
* `τ21² ~ τ22`, `τ22² ~ τ21`, `o τ21 o⁻¹ ~ τ22`, `o τ22 o⁻¹ ~ τ21` inside `Gp`
where `τ21, τ22 ∈ Perm (Fin 275)` are the two class representatives of order 9 (given by their tables).
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.McL9

open Equiv CFSG.LeanEval.Ore.McLS CFSG.LeanEval.Ore.CertKit CFSG.LeanEval.Ore.CertKit.McL CFSG.Sporadic.McL CFSG.Sporadic.McL.Native CFSG.Sporadic.Th CFSG.LeanEval.Ore.Sporadic

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] def lk (T p : Nat) : Nat := (T >>> (10 * p)) % 1024

@[expose] def LT (l p : Nat) : Nat := lk (TT l) p

/-- apply the letters of `w` to the point `p`, rightmost letter first (the product is `l₁ * ⋯ * l_k`) -/
@[expose] def pev (w : List Nat) (p : Nat) : Nat := w.foldr (fun l p => LT l p) p

@[expose] def decW (n : Nat) : List Nat := (List.range (Nat.log2 n)).map fun i => (n >>> i) &&& 1

theorem decW_lt (n : Nat) : ∀ l ∈ decW n, l < 2 := by
  intro l hl
  simp only [decW, List.mem_map] at hl
  obtain ⟨i, -, rfl⟩ := hl
  have : (n >>> i) &&& 1 ≤ 1 := Nat.and_le_right
  omega

@[expose] def chkE (w₁ w₂ : List Nat) : Bool :=
  (List.range 275).all fun p => Nat.beq (pev w₁ p) (pev w₂ p)

/-- the letters `0 1 3 4 5` act through the tables `TT l`, with values `< 275` -/
@[expose] def tabOK : Bool :=
  [0, 1, 3, 4, 5].all fun l => (List.range 275).all fun p => Nat.blt (LT l p) 275

theorem tabOK_true : tabOK = true := by decide +kernel

@[expose] def fmap (T : Nat) (p : Fin 275) : Fin 275 := ⟨lk T p.1 % 275, Nat.mod_lt _ (by norm_num)⟩

/-- the permutation `o` of `Perm (Fin 275)` normalising `Gp` -/
@[expose] def Oel : Perm (Fin 275) where
  toFun := fmap (TT 3)
  invFun := fmap QO
  left_inv := by
    intro p
    revert p
    decide +kernel
  right_inv := by
    intro p
    revert p
    decide +kernel

/-- the letters -/
@[expose] noncomputable def LP (T1 T2 : Perm (Fin 275)) (l : Nat) : Perm (Fin 275) :=
  if l = 0 then ρ a else if l = 1 then ρ b else if l = 3 then Oel else if l = 4 then T1 else T2

@[expose] def LetOK (l : Nat) : Prop := l = 0 ∨ l = 1 ∨ l = 3 ∨ l = 4 ∨ l = 5

theorem pev_lt : ∀ (w : List Nat), (∀ l ∈ w, LetOK l) → ∀ p, p < 275 → pev w p < 275
  | [], _, p, hp => by simpa [pev] using hp
  | l :: w, hw, p, hp => by
    have ih := pev_lt w (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')) p hp
    have hl := hw l List.mem_cons_self
    have hT := List.all_eq_true.1 tabOK_true
    have hl' : l ∈ [0, 1, 3, 4, 5] := by
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp
    have := List.all_eq_true.1 (hT l hl') (pev w p) (List.mem_range.2 ih)
    simpa [pev, Nat.blt_eq] using this

/-- letters act through the tables -/
structure TabSpec (T1 T2 : Perm (Fin 275)) : Prop where
  a : ∀ p (hp : p < 275), (ρ a ⟨p, hp⟩).val = LT 0 p
  b : ∀ p (hp : p < 275), (ρ b ⟨p, hp⟩).val = LT 1 p
  o : ∀ p (hp : p < 275), (Oel ⟨p, hp⟩).val = LT 3 p
  t1 : ∀ p (hp : p < 275), (T1 ⟨p, hp⟩).val = LT 4 p
  t2 : ∀ p (hp : p < 275), (T2 ⟨p, hp⟩).val = LT 5 p

theorem letter_val {T1 T2 : Perm (Fin 275)} (H : TabSpec T1 T2) (l : Nat) (hl : LetOK l)
    (p : Nat) (hp : p < 275) : (LP T1 T2 l ⟨p, hp⟩).val = LT l p := by
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · simpa [LP] using H.a p hp
  · simpa [LP] using H.b p hp
  · simpa [LP] using H.o p hp
  · simpa [LP] using H.t1 p hp
  · simpa [LP] using H.t2 p hp

theorem prod_val {T1 T2 : Perm (Fin 275)} (H : TabSpec T1 T2) :
    ∀ (w : List Nat), (∀ l ∈ w, LetOK l) → ∀ p (hp : p < 275),
      (((w.map (LP T1 T2)).prod) ⟨p, hp⟩).val = pev w p
  | [], _, p, hp => by simp [pev]
  | l :: w, hw, p, hp => by
    have hl := hw l List.mem_cons_self
    have hw' : ∀ l' ∈ w, LetOK l' := fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')
    have ih := prod_val H w hw' p hp
    have hlt := pev_lt w hw' p hp
    rw [List.map_cons, List.prod_cons, Perm.mul_apply]
    have e : (((w.map (LP T1 T2)).prod) ⟨p, hp⟩) = ⟨pev w p, hlt⟩ := Fin.ext ih
    rw [e, letter_val H l hl _ hlt]
    rfl

theorem prod_eq_of_chk {T1 T2 : Perm (Fin 275)} (H : TabSpec T1 T2) (w₁ w₂ : List Nat)
    (h1 : ∀ l ∈ w₁, LetOK l) (h2 : ∀ l ∈ w₂, LetOK l) (hc : chkE w₁ w₂ = true) :
    (w₁.map (LP T1 T2)).prod = (w₂.map (LP T1 T2)).prod := by
  apply Equiv.ext
  intro q
  have hq := q.2
  have := List.all_eq_true.1 hc q.1 (List.mem_range.2 hq)
  have e : pev w₁ q.1 = pev w₂ q.1 := by simpa using this
  apply Fin.ext
  have a1 := prod_val H w₁ h1 q.1 hq
  have a2 := prod_val H w₂ h2 q.1 hq
  exact a1.trans (e.trans a2.symm)

end CFSG.LeanEval.Ore.McL9
