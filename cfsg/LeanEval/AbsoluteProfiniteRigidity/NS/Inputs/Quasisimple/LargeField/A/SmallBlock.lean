module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.SmallGadget
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur

/-!
# Blocks, layers and the chain for `Small.lean`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix CFSG.ComponentClassification

variable {n : ℕ} {K : Type} [Field K]

/-- Data `(t, σ, ε)` of a standard automorphism. -/
abbrev Adat (K : Type) [Field K] := Kˣ × (K ≃+* K) × ℕ

/-- `conj(cc) · slStd`. -/
@[expose] noncomputable def betaF (n : ℕ) (K : Type) [Field K] (cc : SL n K) (d : Adat K) : MulAut (SL n K) :=
  MulAut.conj cc * slStd n K d.1 d.2.1 d.2.2

theorem gadget_any {k : ℕ} (hk : 1 ≤ k) (hn3 : 3 ≤ n) (hn5 : n ≤ 5) (c : Fin n)
    (hck : c.val + k < n) (d : Adat K) (hε : d.2.2 ≤ 1) : GadgetStmt n k K c d.1 d.2.1 d.2.2 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hε with h | h
  · rw [h]; exact gadget0 hk hn3 hn5 c hck _ _
  · rw [h]; exact gadget1 hk hn3 hn5 c hck _ _

theorem block_fin {k : ℕ} (hk : 1 ≤ k) (hn3 : 3 ≤ n) (hn5 : n ≤ 5) (c : Fin n) (hck : c.val + k < n)
    [Finite K] (hK : 12 < Nat.card K) (ds : Fin 5 → Adat K) (hε : ∀ i, (ds i).2.2 ≤ 1) :
    ∃ cs : Fin 5 → SL n K, ∀ y : K, ∃ xs : Fin 5 → SL n K, (∀ i, xs i ∈ Ulay n K k) ∧
      (∀ i, twComm (betaF n K (cs i) (ds i)) (xs i) ∈ Ulay n K k) ∧
      ∑ i, crd n K k (twComm (betaF n K (cs i) (ds i)) (xs i)) = Pi.single c y := by
  have G := fun i => gadget_any hk hn3 hn5 c hck (ds i) (hε i)
  unfold GadgetStmt at G
  choose ν φ hν hG using G
  obtain ⟨-, -, he1, he2⟩ : True ∧ True ∧ _ ∧ _ := ⟨trivial, trivial,
    (ee_spec (n := n) (k := k) (c := c.val) hn3 hn5 hk hck).2.1,
    (ee_spec (n := n) (k := k) (c := c.val) hn3 hn5 hk hck).2.2⟩
  obtain ⟨lam, hlam, hsur⟩ := sur_a (M := 5) (c := 3) (by norm_num) (by omega) φ ν hν
    (fun _ => ee n k c.val) (fun _ => ⟨he1, he2⟩)
  have H1 := fun i => hG i (Units.mk0 (lam i) (hlam i))
  choose cc hcc using H1
  refine ⟨cc, fun y => ?_⟩
  obtain ⟨t, ht⟩ := hsur y
  have H2 := fun i => hcc i (t i)
  choose x hx1 hx2 hx3 using H2
  refine ⟨x, hx1, hx2, ?_⟩
  have : ∀ i, crd n K k (twComm (betaF n K (cc i) (ds i)) (x i)) =
      Pi.single c (ν i * (lam i) ^ ee n k c.val * φ i (t i) - t i) := by
    intro i
    have := hx3 i
    simpa [betaF] using this
  simp only [this]
  funext j
  by_cases hj : j = c
  · subst hj; simp [Finset.sum_apply, ht]
  · simp [Finset.sum_apply, hj]

end NikolovSegal.Quasisimple.LargeField.A
