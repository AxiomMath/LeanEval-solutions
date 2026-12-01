module

public import CFSG.Sporadic.Schreier.Co1SplitMono
public import CFSG.Certificates.Kernel.Co1BWordSound
public import CFSG.Certificates.Kernel.Co1BSpinSound
public import Certificates.Data.Kernel.Co1BW

/-!
# Expressions over the two seed generators, evaluated on packed matrices

`Ex.pk` is the packed `24×24` matrix over `𝔽₂` of an expression (kernel-fast, via `mulWK`);
`Ex.elt` is the group element it represents.  Letters are codes `0,1,2,3 = a, a⁻¹, b, b⁻¹`.
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.Sporadic.Co1Schreier CFSG.KC.Co1B CFSG.KC.Co1F2 CFSG.KC.F2W

/-- Packed seed matrices `a`, `b`, `b⁻¹` (`a` is an involution). -/
@[expose] def PA : Nat :=
  185196396100935200497972746201888525001606698601048169269830769328826080360954108538010710719741197095952176088007973760317452280257120481549676864524456224861616382882499878
@[expose] def PB : Nat :=
  189679898173089903359300468302863359754348026640600814329645816173468189026938384113965743268043737625601185997848141267265248822104807421087410016631810249835024335727824431
@[expose] def PBi : Nat :=
  104421348410845438487736505927618237673666719749336311408076781553646992754653064357243636086777936953645371204497715779593553231335965851274834521648311545694957961709030043

theorem unpack_PA : unpackR 24 PA = Native.aR := by decide +kernel
theorem unpack_PB : unpackR 24 PB = Native.bR := by decide +kernel
theorem aa_one : Native.mul Native.aR Native.aR = Native.one () := by decide +kernel
theorem bib_one : Native.mul Native.bR (unpackR 24 PBi) = Native.one () := by decide +kernel

@[expose] def lp (c : Nat) : Nat := if c = 0 ∨ c = 1 then PA else if c = 2 then PB else PBi

@[expose] noncomputable def lelt (c : Nat) : GL24 :=
  if c = 0 then A₁ else if c = 1 then A₁⁻¹ else if c = 2 then A₂ else A₂⁻¹

theorem lp_rep (c : Nat) : MRep (unpackR 24 (lp c)) (lelt c) := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ 3 ≤ c) with rfl | rfl | rfl | h
  · have e1 : lp 0 = PA := by simp [lp]
    have e2 : lelt 0 = A₁ := by simp [lelt]
    rw [e1, e2, unpack_PA]; exact rep_A₁
  · have e1 : lp 1 = PA := by simp [lp]
    have e2 : lelt 1 = A₁⁻¹ := by simp [lelt]
    rw [e1, e2, unpack_PA]; exact rep_A₁.inv aa_one
  · have e1 : lp 2 = PB := by simp [lp]
    have e2 : lelt 2 = A₂ := by simp [lelt]
    rw [e1, e2, unpack_PB]; exact rep_A₂
  · have h0 : ¬ c = 0 := by omega
    have h1 : ¬ c = 1 := by omega
    have h2 : ¬ c = 2 := by omega
    have e1 : lp c = PBi := by simp [lp, h0, h1, h2]
    have e2 : lelt c = A₂⁻¹ := by simp [lelt, h0, h1, h2]
    rw [e1, e2]; exact rep_A₂.inv bib_one

/-- Expressions: words (codes), products and powers. -/
inductive Ex : Type
  | w : List Nat → Ex
  | mul : Ex → Ex → Ex
  | pow : Ex → Nat → Ex

namespace Ex

@[expose] noncomputable def pk : Ex → Nat
  | w l => l.foldl (fun acc c => mulWK acc (lp c)) oneK
  | mul a b => mulWK a.pk b.pk
  | pow a k => powWK a.pk k

@[expose] noncomputable def elt : Ex → GL24
  | w l => l.foldl (fun x c => x * lelt c) 1
  | mul a b => a.elt * b.elt
  | pow a k => a.elt ^ k

/-- Rows of the packed matrix. -/
@[expose] noncomputable def rows (e : Ex) : Native.Rows := unpackR 24 e.pk

theorem foldl_rep (l : List Nat) : ∀ (acc : Nat) (x : GL24), MRep (unpackR 24 acc) x →
    MRep (unpackR 24 (l.foldl (fun acc c => mulWK acc (lp c)) acc))
      (l.foldl (fun x c => x * lelt c) x) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons c l ih =>
    intro acc x h
    rw [List.foldl_cons, List.foldl_cons]
    refine ih _ _ ?_
    rw [← mulWK_unpack]
    exact h.mul (lp_rep c)

theorem mrep (e : Ex) : MRep e.rows e.elt := by
  induction e with
  | w l =>
    unfold rows pk elt
    exact foldl_rep l _ _ (by rw [← CFSG.KC.Co1B.one_eq]; exact MRep.one)
  | mul a b iha ihb =>
    unfold rows pk elt
    rw [← mulWK_unpack]
    exact iha.mul ihb
  | pow a k iha =>
    unfold rows pk elt
    rw [← CFSG.KC.Co1BSpin.pow_unpack']
    exact iha.pow k

theorem mem (e : Ex) : e.elt ∈ GA := by
  induction e with
  | w l =>
    unfold elt
    suffices ∀ x ∈ GA, l.foldl (fun x c => x * lelt c) x ∈ GA from this 1 GA.one_mem
    induction l with
    | nil => exact fun x hx => hx
    | cons c l ih =>
      intro x hx
      rw [List.foldl_cons]
      refine ih _ (GA.mul_mem hx ?_)
      unfold lelt
      split_ifs
      · exact A₁_mem
      · exact GA.inv_mem A₁_mem
      · exact A₂_mem
      · exact GA.inv_mem A₂_mem
  | mul a b iha ihb => exact GA.mul_mem iha ihb
  | pow a k iha => exact GA.pow_mem iha k

/-- The group element as an element of `GA`. -/
@[expose] noncomputable def g (e : Ex) : ↥GA := ⟨e.elt, e.mem⟩

end Ex

end CFSG.LeanEval.Ore.Co1S
