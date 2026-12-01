module

-- Copied from the Ore team (`leaneval/ore_conjecture`, Lie/PSL/SourourVec.lean) with the namespace
-- changed.

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Width.SourourVec

Linear-algebra lemmas on vectors and dual functionals (independence of pairs, existence of
functionals with prescribed values) used in the inductive step of Sourour's theorem.
-/

public section

namespace NikolovSegal.Quasisimple.Width

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem pair_indep_iff {x y : V} :
    LinearIndependent K ![x, y] ↔ ∀ s t : K, s • x + t • y = 0 → s = 0 ∧ t = 0 := by
  rw [LinearIndependent.pair_iff]

theorem exists_dual_two (x y : V) (hxy : LinearIndependent K ![x, y]) (s t : K) :
    ∃ f : V →ₗ[K] K, f x = s ∧ f y = t := by
  rw [pair_indep_iff] at hxy
  have hy : y ∉ Submodule.span K {x} := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    have := hxy c (-1) (by rw [hc]; simp)
    simp at this
  have hx : x ∉ Submodule.span K {y} := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    have := hxy 1 (-c) (by rw [← hc]; simp)
    simp at this
  obtain ⟨f1, hf1y, hf1⟩ := Submodule.exists_le_ker_of_notMem hy
  obtain ⟨f2, hf2x, hf2⟩ := Submodule.exists_le_ker_of_notMem hx
  have e1 : f1 x = 0 := hf1 (Submodule.mem_span_singleton_self x)
  have e2 : f2 y = 0 := hf2 (Submodule.mem_span_singleton_self y)
  refine ⟨(s / f2 x) • f2 + (t / f1 y) • f1, ?_, ?_⟩
  · simp [e1, hf2x]
  · simp [e2, hf1y]


theorem exists_phi [FiniteDimensional K V] (hdim : 3 ≤ Module.finrank K V) (f : V →ₗ[K] V)
    (hf : Function.Injective f) {a : K} (ha : a ≠ 0) (x : V)
    (hx : LinearIndependent K ![x, f x]) :
    ∃ φ : V →ₗ[K] K, φ x = 1 ∧ φ (f x) = a ∧
      ∀ lam : K, ¬ ∀ v, f v - (φ (f v) / a) • f x = lam • (v - φ v • x) := by
  classical
  obtain ⟨φ0, h0x, h0f⟩ := exists_dual_two x (f x) hx 1 a
  have hx' := pair_indep_iff.1 hx
  set p : Submodule K V := Submodule.span K {x, f x} with hp
  have hpne : p ≠ ⊤ := by
    intro h
    have h1 : Module.finrank K p ≤ 2 := by
      have := finrank_span_finset_le_card (R := K) ({x, f x} : Finset V)
      have h3 : (({x, f x} : Finset V) : Set V) = {x, f x} := by simp
      rw [Set.finrank, h3] at this
      exact this.trans Finset.card_le_two
    have h2 : Module.finrank K p = Module.finrank K V := by rw [h]; exact finrank_top K V
    omega
  have hplt : p < ⊤ := lt_top_iff_ne_top.2 hpne
  obtain ⟨ψ, hψ0, hψp⟩ := Submodule.exists_le_ker_of_lt_top p hplt
  have hψx : ψ x = 0 := hψp (Submodule.subset_span (by simp))
  have hψf : ψ (f x) = 0 := hψp (Submodule.subset_span (by simp))
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 ∉ p := by
    by_contra hcon
    push Not at hcon
    exact hpne (Submodule.eq_top_iff'.2 hcon)
  obtain ⟨v1, hv1⟩ : ∃ v1, ψ v1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hψ0 (LinearMap.ext hcon)
  -- contradiction lemma
  have key : ∀ (φ φ' : V →ₗ[K] K) (lam lam' : K), φ x = 1 → φ (f x) = a →
      (∀ w, φ' w = φ w + ψ w) →
      (∀ v, f v - (φ (f v) / a) • f x = lam • (v - φ v • x)) →
      (∀ v, f v - (φ' (f v) / a) • f x = lam' • (v - φ' v • x)) → False := by
    intro φ φ' lam lam' hφx hφf hφ' h0 h1
    have hid : ∀ v, (lam - lam') • v =
        (lam * φ v - lam' * φ' v) • x + ((φ' (f v) - φ (f v)) / a) • f x := by
      intro v
      have e0 : f v = (φ (f v) / a) • f x + lam • (v - φ v • x) := by
        rw [← h0 v]; abel
      have e1 : f v = (φ' (f v) / a) • f x + lam' • (v - φ' v • x) := by
        rw [← h1 v]; abel
      have e := e0.symm.trans e1
      linear_combination (norm := module) e
    have hmem : ∀ v, (lam - lam') • v ∈ p := by
      intro v
      rw [hp, Submodule.mem_span_pair]
      exact ⟨_, _, (hid v).symm⟩
    have hlam : lam = lam' := by
      by_contra hne
      have hne' : lam - lam' ≠ 0 := sub_ne_zero.2 hne
      apply hv0
      have := p.smul_mem (lam - lam')⁻¹ (hmem v0)
      rwa [smul_smul, inv_mul_cancel₀ hne', one_smul] at this
    subst hlam
    have hlam0 : lam = 0 := by
      have h := hid v1
      rw [sub_self, zero_smul] at h
      have := (hx' _ _ h.symm).1
      rw [hφ' v1] at this
      have : lam * ψ v1 = 0 := by linear_combination -this
      exact (mul_eq_zero.1 this).resolve_right hv1
    subst hlam0
    have hf0 : ∀ v, f v = (φ (f v) / a) • f x := by
      intro v
      have := h0 v
      rw [zero_smul, sub_eq_zero] at this
      exact this
    have h2 := hf0 (f x)
    have h3 : f (f x) = f ((φ (f (f x)) / a) • x) := by rw [map_smul]; exact h2
    have h4 := hf h3
    have := hx' (φ (f (f x)) / a) (-1) (by rw [← h4]; module)
    simp at this
  by_cases hφ0 : ∀ lam : K, ¬ ∀ v, f v - (φ0 (f v) / a) • f x = lam • (v - φ0 v • x)
  · exact ⟨φ0, h0x, h0f, hφ0⟩
  · push Not at hφ0
    obtain ⟨lam0, h0⟩ := hφ0
    refine ⟨φ0 + ψ, by simp [h0x, hψx], by simp [h0f, hψf], ?_⟩
    intro lam1 h1
    exact key φ0 (φ0 + ψ) lam0 lam1 h0x h0f (fun w => rfl) h0 h1

end NikolovSegal.Quasisimple.Width
