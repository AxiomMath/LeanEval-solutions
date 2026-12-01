module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.PolyFn
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.LinAlg

set_option maxSynthPendingDepth 3

/-!
# Polynomial functions: closure properties and `K`-valued polynomial maps

Helper for `Leaf/PositionField.lean`.
-/

@[expose] public noncomputable section

namespace KLOS.HP647.Leaf

open KLOS.Bertini KLOS.Bertini.Tuple

variable {k : Type*} [Field k]

section PolyFn

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem isPolyFn_const (c : k) : IsPolyFn (k := k) (V := V) (fun _ => c) :=
  ⟨MvPolynomial.C c, fun _ => by simp⟩

theorem _root_.KLOS.Bertini.Tuple.IsPolyFn.add' {φ ψ : V → k} (hφ : IsPolyFn φ) (hψ : IsPolyFn ψ) :
    IsPolyFn (fun s => φ s + ψ s) := by
  obtain ⟨F, hF⟩ := hφ
  obtain ⟨G, hG⟩ := hψ
  exact ⟨F + G, fun s => by simp [hF, hG]⟩

theorem _root_.KLOS.Bertini.Tuple.IsPolyFn.neg' {φ : V → k} (hφ : IsPolyFn φ) : IsPolyFn (fun s => - φ s) := by
  obtain ⟨F, hF⟩ := hφ
  exact ⟨-F, fun s => by simp [hF]⟩

theorem _root_.KLOS.Bertini.Tuple.IsPolyFn.sum' {ι : Type*} (T : Finset ι) {φ : ι → V → k}
    (h : ∀ i ∈ T, IsPolyFn (φ i)) : IsPolyFn (fun s => ∑ i ∈ T, φ i s) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isPolyFn_const (V := V) (0 : k)
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add' (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem _root_.KLOS.Bertini.Tuple.IsPolyFn.prod' {ι : Type*} (T : Finset ι) {φ : ι → V → k}
    (h : ∀ i ∈ T, IsPolyFn (φ i)) : IsPolyFn (fun s => ∏ i ∈ T, φ i s) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isPolyFn_const (V := V) (1 : k)
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end PolyFn

/-- A `K`-valued polynomial map on `V`: a finite `K`-combination of polynomial functions. -/
def IsPolyMap (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {K : Type*}
    [Field K] [Algebra k K] (ψ : V → K) : Prop :=
  ∃ (n : ℕ) (a : Fin n → V → k) (c : Fin n → K), (∀ j, IsPolyFn (a j)) ∧
    ∀ p, ψ p = ∑ j, a j p • c j

section PolyMap

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {K : Type*}
  [Field K] [Algebra k K]

theorem IsPolyMap.mul {ψ₁ ψ₂ : V → K} (h₁ : IsPolyMap k ψ₁) (h₂ : IsPolyMap k ψ₂) :
    IsPolyMap k (fun p => ψ₁ p * ψ₂ p) := by
  obtain ⟨n, a, c, ha, hψ₁⟩ := h₁
  obtain ⟨m, b, d, hb, hψ₂⟩ := h₂
  refine ⟨n * m, fun l p => a (finProdFinEquiv.symm l).1 p * b (finProdFinEquiv.symm l).2 p,
    fun l => c (finProdFinEquiv.symm l).1 * d (finProdFinEquiv.symm l).2, fun l => ?_, fun p => ?_⟩
  · exact (ha _).mul (hb _)
  · show ψ₁ p * ψ₂ p = _
    rw [hψ₁, hψ₂, Finset.sum_mul_sum, ← finProdFinEquiv.sum_comp, ← Finset.univ_product_univ,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.symm_apply_apply, smul_mul_smul_comm, Algebra.smul_def, map_mul]
    ring

theorem IsPolyMap.pow {ψ : V → K} (h : IsPolyMap k ψ) (n : ℕ) :
    IsPolyMap k (fun p => ψ p ^ n) := by
  induction n with
  | zero =>
    refine ⟨1, fun _ _ => 1, fun _ => 1, fun _ => isPolyFn_const 1, fun p => ?_⟩
    simp
  | succ n ih =>
    simpa [pow_succ] using ih.mul h

theorem IsPolyMap.isPolyFn_comp {ψ : V → K} (h : IsPolyMap k ψ) (ℓ : K →ₗ[k] k) :
    IsPolyFn (k := k) (V := V) (fun p => ℓ (ψ p)) := by
  obtain ⟨n, a, c, ha, hψ⟩ := h
  have : (fun p => ℓ (ψ p)) = fun p => ∑ j, a j p * ℓ (c j) := by
    funext p
    rw [hψ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [this]
  exact IsPolyFn.sum' _ fun j _ => (ha j).mul (isPolyFn_const _)

theorem isPolyMap_linear (ρ : V →ₗ[k] K) : IsPolyMap k (fun p => ρ p) := by
  classical
  refine ⟨Module.finrank k V, fun j p => (Module.finBasis k V).repr p j,
    fun j => ρ ((Module.finBasis k V) j), fun j => ?_, fun p => ?_⟩
  · exact isPolyFn_linear ((Module.finBasis k V).coord j)
  · have h : ρ p = ρ (∑ j, (Module.finBasis k V).repr p j • (Module.finBasis k V) j) := by
      rw [(Module.finBasis k V).sum_repr]
    show ρ p = _
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]

end PolyMap

end KLOS.HP647.Leaf

end
