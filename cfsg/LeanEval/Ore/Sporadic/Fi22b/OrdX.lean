module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX

/-!
# Fi22:2: element orders of the outer representatives from packed codes
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open Equiv

/-- the packed code is the identity permutation -/
@[expose] noncomputable def isIdC (c : ℕ) : Bool := (List.range 3510).all fun i => dg c i == i

theorem eq_one_of_isIdC {c : ℕ} {σ : P} (h : PR c σ) (hc : isIdC c = true) : σ = 1 := by
  ext ⟨k, hk⟩
  have h1 := (List.all_eq_true.1 hc) k (List.mem_range.2 hk)
  simp only [beq_iff_eq] at h1
  have h2 := dg_pr h hk
  rw [h1] at h2
  have h3 : ((σ ⟨k, hk⟩ : Fin 3510) : ℕ) = k := by
    have : app σ k = k := h2.symm
    simpa [app, hk] using this
  simpa using h3

theorem ne_one_of_isIdC {c : ℕ} {σ : P} (h : PR c σ) (hc : isIdC c = false) : σ ≠ 1 := by
  intro hσ
  subst hσ
  have : isIdC c = true := by
    unfold isIdC
    rw [List.all_eq_true]
    intro k hk
    have hk' := List.mem_range.1 hk
    have h2 := dg_pr h hk'
    simp [app, hk'] at h2
    simpa using h2
  rw [this] at hc
  exact absurd hc (by simp)

theorem orderOf_of_codes {g : P} {cg ord : ℕ} (ho : 0 < ord) (h : PR cg g)
    (h1 : isIdC (pwN cg ord) = true) (ps : List ℕ) (hps : ord.primeFactors ⊆ ps.toFinset)
    (hp : ps.all (fun p => !isIdC (pwN cg (ord / p))) = true) : orderOf g = ord := by
  refine orderOf_eq_of_pow_and_pow_div_prime ho (eq_one_of_isIdC (pwN_pr h ord) h1) ?_
  intro p hp' hpd hone
  have hmem : p ∈ ord.primeFactors := Nat.mem_primeFactors.2 ⟨hp', hpd, ho.ne'⟩
  have hp2 : p ∈ ps := List.mem_toFinset.1 (hps hmem)
  have := (List.all_eq_true.1 hp) p hp2
  simp only [Bool.not_eq_true'] at this
  exact ne_one_of_isIdC (pwN_pr h (ord / p)) this hone

end CFSG.LeanEval.Ore.Fi22S
