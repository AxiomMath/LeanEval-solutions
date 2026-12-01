module

public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.D3D42.Gens
public import LeanEval.Ore.Sporadic.CertKit.Decomp
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# ³D₄(2) permutation model: generators, words, and `⟨A, B⟩ = ⟨gens⟩`
-/

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

open Equiv CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb

/-- `P` and `Q` are mutually inverse packed permutations of `819` points. -/
@[expose] noncomputable def okPair (P Q : ℕ) : Bool :=
  (List.range 819).all fun i =>
    decide (pg 10 (mask 10) P i < 819) && decide (pg 10 (mask 10) Q i < 819) &&
      (pg 10 (mask 10) Q (pg 10 (mask 10) P i) == i) &&
      (pg 10 (mask 10) P (pg 10 (mask 10) Q i) == i)

theorem okPair_spec {P Q : ℕ} (h : okPair P Q = true) (i : ℕ) (hi : i < 819) :
    pg 10 (mask 10) P i < 819 ∧ pg 10 (mask 10) Q i < 819 ∧
      pg 10 (mask 10) Q (pg 10 (mask 10) P i) = i ∧ pg 10 (mask 10) P (pg 10 (mask 10) Q i) = i := by
  unfold okPair at h
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  simpa [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using this

noncomputable def mkPerm (P Q : ℕ) (h : okPair P Q = true) : Perm (Fin 819) where
  toFun i := ⟨pg 10 (mask 10) P i, (okPair_spec h i i.2).1⟩
  invFun i := ⟨pg 10 (mask 10) Q i, (okPair_spec h i i.2).2.1⟩
  left_inv i := Fin.ext (okPair_spec h i i.2).2.2.1
  right_inv i := Fin.ext (okPair_spec h i i.2).2.2.2

theorem prep_mkPerm (P Q : ℕ) (h : okPair P Q = true) :
    PRep 819 10 P (mkPerm P Q h) ∧ PRep 819 10 Q (mkPerm P Q h)⁻¹ :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end CFSG.LeanEval.Ore.CertKit.D3D42
