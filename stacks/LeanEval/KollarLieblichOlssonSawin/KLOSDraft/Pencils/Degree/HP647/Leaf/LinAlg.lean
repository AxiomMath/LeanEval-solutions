module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.PolyFn

set_option maxSynthPendingDepth 3

/-!
# Linear algebra helpers: pairs of independent vectors form a general condition
-/

@[expose] public noncomputable section

namespace KLOS.HP647.Leaf

open KLOS.Bertini KLOS.Bertini.Tuple

variable {k : Type*} [Field k]

theorem isPolyFn_linear {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (l : V →ₗ[k] k) : IsPolyFn (k := k) (V := V) l := by
  classical
  refine ⟨∑ i, MvPolynomial.C (l ((Module.finBasis k V) i)) * MvPolynomial.X i, fun s => ?_⟩
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, coords]
  have h := congrArg l ((Module.finBasis k V).sum_repr s)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem isPolyFn_sub {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {φ ψ : V → k} (hφ : IsPolyFn φ) (hψ : IsPolyFn ψ) : IsPolyFn (fun s => φ s - ψ s) := by
  obtain ⟨F, hF⟩ := hφ
  obtain ⟨G, hG⟩ := hψ
  exact ⟨F - G, fun s => by simp [hF, hG]⟩

theorem isGeneral_linearIndependent_pair {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Infinite k] (h : 2 ≤ Module.finrank k V) :
    IsGeneral (k := k) (V := V × V) (fun p => LinearIndependent k ![p.1, p.2]) := by
  classical
  let b := Module.finBasis k V
  let i0 : Fin (Module.finrank k V) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank k V) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let l0 : V →ₗ[k] k := (Pi.basisFun k _).coord i0 ∘ₗ b.equivFun.toLinearMap
  let l1 : V →ₗ[k] k := (Pi.basisFun k _).coord i1 ∘ₗ b.equivFun.toLinearMap
  have hl0 : ∀ v, l0 v = b.repr v i0 := fun v => by simp [l0]
  have hl1 : ∀ v, l1 v = b.repr v i1 := fun v => by simp [l1]
  let φ : V × V → k := fun p => l0 p.1 * l1 p.2 - l1 p.1 * l0 p.2
  have hp : IsPolyFn (k := k) (V := V × V) φ := by
    refine isPolyFn_sub (IsPolyFn.mul ?_ ?_) (IsPolyFn.mul ?_ ?_) <;>
    [exact isPolyFn_linear (l0 ∘ₗ LinearMap.fst k V V); exact isPolyFn_linear (l1 ∘ₗ LinearMap.snd k V V);
     exact isPolyFn_linear (l1 ∘ₗ LinearMap.fst k V V); exact isPolyFn_linear (l0 ∘ₗ LinearMap.snd k V V)]
  have hne : ∃ s, φ s ≠ 0 := by
    refine ⟨(b i0, b i1), ?_⟩
    simp [φ, hl0, hl1, h01, h01.symm]
  refine (hp.isGeneral_ne_zero hne).mono fun p hφ => ?_
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e0 := congrArg l0 hst
  have e1 := congrArg l1 hst
  simp only [map_add, map_smul, smul_eq_mul, map_zero] at e0 e1
  have hs : s * φ p = 0 := by
    simp only [φ]; linear_combination (l1 p.2) * e0 - (l0 p.2) * e1
  have ht : t * φ p = 0 := by
    simp only [φ]; linear_combination (l0 p.1) * e1 - (l1 p.1) * e0
  exact ⟨(mul_eq_zero.1 hs).resolve_right hφ, (mul_eq_zero.1 ht).resolve_right hφ⟩

theorem isGeneral_linearIndependent_pair_map {V M : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup M] [Module k M] [Infinite k] (ι : V →ₗ[k] M)
    (hι : Function.Injective ι) (h : 2 ≤ Module.finrank k V) :
    IsGeneral (k := k) (V := V × V) (fun p => LinearIndependent k ![ι p.1, ι p.2]) := by
  refine (isGeneral_linearIndependent_pair h).mono fun p hp => ?_
  have := hp.map' ι (LinearMap.ker_eq_bot.2 hι)
  have e : (ι ∘ ![p.1, p.2]) = ![ι p.1, ι p.2] := by
    ext i; fin_cases i <;> rfl
  rwa [e] at this

end KLOS.HP647.Leaf

end
