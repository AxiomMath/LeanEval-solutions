module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Definable

set_option maxSynthPendingDepth 3

/-!
# A nonempty Zariski-open set is not contained in a proper subspace (KLOS Z1d)

For a finite-dimensional vector space `V` over an infinite field, a nonempty Zariski-open set meets
the complement of every proper subspace: the complement of the open set and the subspace are both
cut out by a nonzero polynomial in coordinates, and a product of nonzero polynomials over an
infinite field has a non-vanishing point.
-/

@[expose] public noncomputable section

namespace KLOS

variable {k V : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]

theorem exists_mem_not_mem_of_isZariskiOpen [FiniteDimensional k V] {O : Set V}
    (hO : IsZariskiOpen (k := k) O) (hne : O.Nonempty) {T : Submodule k V} (hT : T ≠ ⊤) :
    ∃ v ∈ O, v ∉ T := by
  obtain ⟨n, b, S, hS⟩ := hO
  obtain ⟨v₀, hv₀⟩ := hne
  have hv₀' : v₀ ∉ Oᶜ := fun h => h hv₀
  rw [hS] at hv₀'
  simp only [Set.mem_setOf_eq, not_forall] at hv₀'
  obtain ⟨p, hpS, hp⟩ := hv₀'
  obtain ⟨w, hw⟩ : ∃ w, w ∉ T := by
    by_contra h
    exact hT (eq_top_iff.mpr fun x _ => by by_contra hx; exact h ⟨x, hx⟩)
  obtain ⟨φ, hφw, hφT⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  set q : MvPolynomial (Fin n) k := ∑ i, MvPolynomial.C (φ (b i)) * MvPolynomial.X i with hq
  have hqeval : ∀ v, MvPolynomial.eval (fun i => b.repr v i) q = φ v := by
    intro v
    simp only [hq, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have h := congrArg φ (b.sum_repr v)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simpa [mul_comm] using h
  have hq0 : q ≠ 0 := by
    intro h
    have := hqeval w
    rw [h] at this
    simp at this
    exact hφw this.symm
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have hpq : p * q ≠ 0 := mul_ne_zero hp0 hq0
  obtain ⟨x, hx⟩ : ∃ x : Fin n → k, MvPolynomial.eval x (p * q) ≠ 0 := by
    by_contra h
    refine hpq (MvPolynomial.funext fun x => ?_)
    by_contra h2
    exact h ⟨x, by simpa using h2⟩
  set v := b.equivFun.symm x with hv
  have hrepr : (fun i => b.repr v i) = x := by
    funext i; rw [← Module.Basis.equivFun_apply, hv, LinearEquiv.apply_symm_apply]
  rw [map_mul] at hx
  have hpx : MvPolynomial.eval x p ≠ 0 := left_ne_zero_of_mul hx
  have hqx : φ v ≠ 0 := by
    rw [← hqeval v, hrepr]; exact right_ne_zero_of_mul hx
  refine ⟨v, ?_, ?_⟩
  · by_contra hvc
    have hvc : v ∈ Oᶜ := hvc
    rw [hS] at hvc
    exact hpx (by simpa [hrepr] using hvc p hpS)
  · intro hvT
    apply hqx
    have : φ v ∈ T.map φ := ⟨v, hvT, rfl⟩
    rw [hφT] at this
    simpa using this

theorem IsZariskiOpen.image_linearEquiv {W : Type*} [AddCommGroup W] [Module k W]
    (e : V ≃ₗ[k] W) {O : Set V} (hO : IsZariskiOpen (k := k) O) :
    IsZariskiOpen (k := k) (e '' O) := by
  obtain ⟨n, b, S, hS⟩ := hO
  refine ⟨n, b.map e, S, ?_⟩
  ext w
  have hw : w ∈ (e '' O)ᶜ ↔ e.symm w ∈ Oᶜ := by
    constructor
    · intro h h'
      exact h ⟨e.symm w, h', by simp⟩
    · rintro h ⟨v, hv, rfl⟩
      exact h (by simpa using hv)
  rw [hw, hS]
  simp [Module.Basis.map_repr]

end KLOS

end
