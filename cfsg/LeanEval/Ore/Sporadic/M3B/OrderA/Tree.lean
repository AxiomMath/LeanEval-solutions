module

public import LeanEval.Ore.Sporadic.MatCert

/-!
# M-3B P9: the kernel check of an orbit tree with injective keys

`goT` walks packed tree entries `par + 2^17 * lab`, builds the packed vectors
`key k = A_lab *ᵥ key par` and a bit-mask of the compressed keys; the mask test fails (returns `0`)
when two keys coincide.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic

/-- compress a packed vector (base-`D` digits `< p`) to a base-`p` number -/
@[expose] def ixN (D p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, V => V % D + p * ixN D p n (V / D)

@[expose] def parOf (X : ℕ) : ℕ := X % 2 ^ 20 % 2 ^ 17
@[expose] def labOf (X : ℕ) : ℕ := X % 2 ^ 20 / 2 ^ 17

/-- block lookup: vector number `q`, with `n` vectors stored in full blocks `Wf` (newest first)
and the partial block `cur`; blocks hold 256 vectors -/
@[expose] def vecAt (P : ℕ) (Wf : List ℕ) (cur n q : ℕ) : ℕ :=
  digit P (if q / 256 < n / 256 then Wf.getD (n / 256 - 1 - q / 256) 0 else cur) (q % 256)

/-- append the vector `w` as number `n` -/
@[expose] def upd (P : ℕ) (Wf : List ℕ) (cur n w : ℕ) : List ℕ × ℕ :=
  if n % 256 + 1 = 256 then ((cur + P ^ (n % 256) * w) :: Wf, 0) else (Wf, cur + P ^ (n % 256) * w)

@[expose] def newVec (D p d : ℕ) (letM : List ℕ) (Wf : List ℕ) (cur n X : ℕ) : ℕ :=
  mvr D p d (vecAt (D ^ d) Wf cur n (parOf X)) (letM.getD (labOf X) 0)

/-- the bit mask of the compressed keys seen so far -/
@[expose] def mtest (M : ℕ) (i : ℕ) : Bool := M.testBit i

@[expose] def mset (M : ℕ) (i : ℕ) : ℕ := M ||| 2 ^ i

/-- state: full blocks, current block, mask blocks, number of vectors -/
abbrev St := List ℕ × ℕ × ℕ × ℕ

/-- main loop: `c` steps; `none` signals failure -/
@[expose] def goS (D p d : ℕ) (letM : List ℕ) (m : ℕ) : ℕ → ℕ → St → Option St
  | 0, _, S => some S
  | c + 1, X, (Wf, cur, Mb, n) =>
    if parOf X < n ∧ labOf X < m then
      if mtest Mb (ixN D p d (newVec D p d letM Wf cur n X)) then none
      else goS D p d letM m c (X / 2 ^ 20)
        ((upd (D ^ d) Wf cur n (newVec D p d letM Wf cur n X)).1,
         (upd (D ^ d) Wf cur n (newVec D p d letM Wf cur n X)).2,
         mset Mb (ixN D p d (newVec D p d letM Wf cur n X)), n + 1)
    else none

/-- a sequence of chunks, each with the (optional) expected output state -/
@[expose] def runChunks (D p d : ℕ) (letM : List ℕ) (m : ℕ) : List (ℕ × ℕ × Option St) → St → Option St
  | [], S => some S
  | (c, X, o) :: rest, S =>
    match goS D p d letM m c X S with
    | none => none
    | some S' =>
      match o with
      | none => runChunks D p d letM m rest S'
      | some Sout => if S' = Sout then runChunks D p d letM m rest S' else none

theorem runChunks_cons_some {D p d : ℕ} {letM : List ℕ} {m c X : ℕ} {S Sout : St}
    {rest : List (ℕ × ℕ × Option St)} (h : goS D p d letM m c X S = some Sout) :
    runChunks D p d letM m ((c, X, some Sout) :: rest) S = runChunks D p d letM m rest Sout := by
  simp [runChunks, h]

theorem runChunks_last {D p d : ℕ} {letM : List ℕ} {m c X : ℕ} {S : St}
    (h : (goS D p d letM m c X S).isSome = true) :
    (runChunks D p d letM m [(c, X, none)] S).isSome = true := by
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.1 h
  simp [runChunks, hS']

section Spec

variable {D p d : ℕ} [NeZero p]

theorem ixN_inj (hp : p ≤ D) : ∀ (n : ℕ) (v w : Fin n → ZMod p),
    ixN D p n (codeL D (List.ofFn fun i => (v i).val)) =
      ixN D p n (codeL D (List.ofFn fun i => (w i).val)) → v = w
  | 0, v, w, _ => Subsingleton.elim _ _
  | n + 1, v, w, h => by
    have hv : (v 0).val < D := lt_of_lt_of_le (ZMod.val_lt _) hp
    have hw : (w 0).val < D := lt_of_lt_of_le (ZMod.val_lt _) hp
    have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hv
    simp only [List.ofFn_succ, codeL_cons, ixN] at h
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv, Nat.add_mul_div_left _ _ hD,
      Nat.div_eq_of_lt hv, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw,
      Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hw, zero_add] at h
    have hvp := ZMod.val_lt (v 0)
    have hwp := ZMod.val_lt (w 0)
    have h0 : (v 0).val = (w 0).val := by
      have := congrArg (· % p) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hvp, Nat.mod_eq_of_lt hwp] using this
    have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    rw [h0] at h
    have h1 := Nat.add_left_cancel h
    have h2 := Nat.eq_of_mul_eq_mul_left hp0 h1
    have ht := ixN_inj hp n (fun i => v i.succ) (fun i => w i.succ) h2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ZMod.val_injective _ h0
    · exact congrFun ht j

end Spec

end CFSG.LeanEval.Ore.M3B
