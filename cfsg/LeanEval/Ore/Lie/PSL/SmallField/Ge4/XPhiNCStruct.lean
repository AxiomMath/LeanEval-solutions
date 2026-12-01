module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Structure of a non-cyclic, non-scalar `3 × 3` matrix: `M = l • 1 + ψ(·) u`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

theorem scalar_of_forall_eigen {K : Type*} [Field K] (M : Matrix (Fin 3) (Fin 3) K)
    (h : ∀ v, ∃ c : K, M *ᵥ v = c • v) : ∃ c : K, M = c • 1 := by
  classical
  choose c hc using h
  have hcol : ∀ j i, M i j = if i = j then c (Pi.single j 1) else 0 := by
    intro j i
    have := congrFun (hc (Pi.single j 1)) i
    rw [show M i j = M.col j i from rfl] at *
    simp only [Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    by_cases hij : i = j <;> simp [hij, Pi.single_apply]
  have hcc : ∀ i j, c (Pi.single i 1) = c (Pi.single j 1) := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    have h0 := hc (Pi.single i 1 + Pi.single j 1)
    have hi := congrFun h0 i
    have hj := congrFun h0 j
    simp only [Matrix.mulVec_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi hj
    simp only [Matrix.mulVec_single_one] at hi hj
    simp [hcol, hij, Ne.symm hij, Pi.single_apply] at hi hj
    rw [hi, hj]
  refine ⟨c (Pi.single 0 1), ?_⟩
  ext i j
  rw [hcol j i, hcc j 0]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

theorem rankone_structure {K : Type*} [Field K] (M : Matrix (Fin 3) (Fin 3) K)
    (hnc : ∀ x : Fin 3 → K, ¬ LinearIndependent K ![x, M *ᵥ x, M *ᵥ (M *ᵥ x)])
    (hns : ∀ c : K, M ≠ c • 1) :
    ∃ (l : K) (u : Fin 3 → K) (ψ : (Fin 3 → K) →ₗ[K] K),
      ∀ v, M *ᵥ v = l • v + ψ v • u := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, ∀ c : K, M *ᵥ v ≠ c • v := by
    by_contra hcon
    have : ∀ v, ∃ c : K, M *ᵥ v = c • v := fun v => by
      by_contra h'
      exact hcon ⟨v, fun c hc => h' ⟨c, hc⟩⟩
    obtain ⟨c, hc⟩ := scalar_of_forall_eigen M this
    exact hns c hc
  obtain ⟨w, hMv⟩ : ∃ w, M *ᵥ v = w := ⟨_, rfl⟩
  rw [hMv] at hv
  have hli2 : LinearIndependent K ![v, w] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have ht : t = 0 := by
      by_contra ht
      apply hv (-(s / t))
      have : t • w = -(s • v) := eq_neg_of_add_eq_zero_right hst
      calc w = t⁻¹ • (t • w) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = t⁻¹ • (-(s • v)) := by rw [this]
        _ = (-(s / t)) • v := by rw [smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
    subst ht
    simp only [zero_smul, add_zero] at hst
    refine ⟨?_, rfl⟩
    by_contra hs
    have hv0 : v = 0 := (smul_eq_zero.mp hst).resolve_left hs
    apply hv 0
    rw [← hMv, hv0]; simp
  obtain ⟨σ, τ, hMw⟩ : ∃ σ τ : K, M *ᵥ w = σ • w + τ • v := by
    have hn := hnc v
    rw [hMv] at hn
    have hfam : (![v, w, M *ᵥ w] : Fin 3 → (Fin 3 → K)) = Fin.snoc ![v, w] (M *ᵥ w) := by
      ext i; fin_cases i <;> rfl
    rw [hfam, linearIndependent_fin_snoc] at hn
    have : M *ᵥ w ∈ Submodule.span K (Set.range ![v, w]) := by
      by_contra h'; exact hn ⟨hli2, h'⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at this
    obtain ⟨c, hc⟩ := this
    refine ⟨c 1, c 0, ?_⟩
    rw [← hc]; simp [Fin.sum_univ_two]; abel
  obtain ⟨e, he3⟩ := exists_linearIndependent_cons_of_lt_finrank hli2
    (by simp : 2 < Module.finrank K (Fin 3 → K))
  have hfam : (Fin.cons e ![v, w] : Fin 3 → (Fin 3 → K)) = ![e, v, w] := by
    ext i; fin_cases i <;> rfl
  rw [hfam] at he3
  have hz : ∀ a b c : K, a • e + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c hc
    have := Fintype.linearIndependent_iff.mp he3 ![a, b, c]
      (by simpa [Fin.sum_univ_three] using hc)
    exact ⟨this 0, this 1, this 2⟩
  let bs : Module.Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank he3 (by simp)
  have hbs : ⇑bs = ![e, v, w] := by simp [bs]
  obtain ⟨l, c0, c1, hMe⟩ : ∃ l c0 c1 : K, M *ᵥ e = l • e + c0 • v + c1 • w := by
    refine ⟨bs.repr (M *ᵥ e) 0, bs.repr (M *ᵥ e) 1, bs.repr (M *ᵥ e) 2, ?_⟩
    conv_lhs => rw [← bs.sum_repr (M *ᵥ e)]
    simp [Fin.sum_univ_three, hbs]
  have hQ : ∀ y0 y1 : K, (c0 + τ * y1 - l * y0) ^ 2
      + σ * (c0 + τ * y1 - l * y0) * (c1 + y0 + (σ - l) * y1)
      - τ * (c1 + y0 + (σ - l) * y1) ^ 2 = 0 := by
    intro y0 y1
    by_contra hQd
    apply hnc (e + y0 • v + y1 • w)
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have h1 : M *ᵥ (e + y0 • v + y1 • w)
        = l • e + (c0 + τ * y1) • v + (c1 + y0 + σ * y1) • w := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMe,
        hMv, hMw]
      module
    have h2 : M *ᵥ (M *ᵥ (e + y0 • v + y1 • w))
        = l ^ 2 • e + (l * c0 + τ * (c1 + y0 + σ * y1)) • v
          + (l * c1 + (c0 + τ * y1) + σ * (c1 + y0 + σ * y1)) • w := by
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hMe, hMv, hMw]
      module
    rw [h2, h1] at hg
    have hg' : (g 0 + g 1 * l + g 2 * l ^ 2) • e
        + (g 0 * y0 + g 1 * (c0 + τ * y1) + g 2 * (l * c0 + τ * (c1 + y0 + σ * y1))) • v
        + (g 0 * y1 + g 1 * (c1 + y0 + σ * y1)
          + g 2 * (l * c1 + (c0 + τ * y1) + σ * (c1 + y0 + σ * y1))) • w = 0 := by
      rw [← hg]; module
    obtain ⟨q0, q1, q2⟩ := hz _ _ _ hg'
    have r0 : ((c0 + τ * y1 - l * y0) ^ 2 + σ * (c0 + τ * y1 - l * y0) * (c1 + y0 + (σ - l) * y1) - τ * (c1 + y0 + (σ - l) * y1) ^ 2) * g 0 = 0 := by linear_combination (c0^2 + c0*c1*σ - c0*l*σ*y1 - c0*l*y0 + c0*σ^2*y1 + c0*σ*y0 + 2*c0*τ*y1 - c1^2*τ + c1*l*τ*y1 - c1*σ*τ*y1 - 2*c1*τ*y0 - σ*τ*y0*y1 + τ^2*y1^2 - τ*y0^2) * q0 + (-c0*l - c1*l*σ + l^2*σ*y1 + l^2*y0 - l*σ^2*y1 - l*σ*y0 - l*τ*y1) * q1 + (c1*l*τ - l^2*τ*y1 + l*σ*τ*y1 + l*τ*y0) * q2
    have r1 : ((c0 + τ * y1 - l * y0) ^ 2 + σ * (c0 + τ * y1 - l * y0) * (c1 + y0 + (σ - l) * y1) - τ * (c1 + y0 + (σ - l) * y1) ^ 2) * g 1 = 0 := by linear_combination (c0*l*y1 - c0*y0 - c1*l*y0 - c1*σ*y0 + c1*τ*y1 - σ^2*y0*y1 + σ*τ*y1^2 - σ*y0^2) * q0 + (c0 + c1*l + c1*σ - l^2*y1 + σ^2*y1 + σ*y0 + τ*y1) * q1 + (-c0*l - c1*τ + l^2*y0 - σ*τ*y1 - τ*y0) * q2
    have r2 : ((c0 + τ * y1 - l * y0) ^ 2 + σ * (c0 + τ * y1 - l * y0) * (c1 + y0 + (σ - l) * y1) - τ * (c1 + y0 + (σ - l) * y1) ^ 2) * g 2 = 0 := by linear_combination (-c0*y1 + c1*y0 + σ*y0*y1 - τ*y1^2 + y0^2) * q0 + (-c1 + l*y1 - σ*y1 - y0) * q1 + (c0 - l*y0 + τ*y1) * q2
    intro i; fin_cases i
    · exact (mul_eq_zero.mp r0).resolve_left hQd
    · exact (mul_eq_zero.mp r1).resolve_left hQd
    · exact (mul_eq_zero.mp r2).resolve_left hQd
  have hpl : l ^ 2 - σ * l - τ = 0 := by
    by_contra hpl
    set y1 := (c0 + l * c1 - 1) / (l ^ 2 - σ * l - τ) with hy1
    have e1 : y1 * (l ^ 2 - σ * l - τ) = c0 + l * c1 - 1 := by
      rw [hy1]; exact div_mul_cancel₀ _ hpl
    have hy := hQ (-c1 - (σ - l) * y1) y1
    have hz1 : c1 + (-c1 - (σ - l) * y1) + (σ - l) * y1 = 0 := by ring
    have hz0 : c0 + τ * y1 - l * (-c1 - (σ - l) * y1) = 1 := by
      linear_combination (-1 : K) * e1
    rw [hz0, hz1] at hy
    simp at hy
  have hk : (c0 + l * c1) ^ 2 = 0 := by
    have q0 := hQ 0 0
    have q1 := hQ 1 0
    linear_combination (1 + c1) * q0 - c1 * q1 + (c1 + c1 ^ 2) * hpl
  have hk0 : c0 = -(l * c1) := by
    have := pow_eq_zero_iff (two_ne_zero) |>.mp hk
    linear_combination this
  have hτ : τ = l ^ 2 - σ * l := by linear_combination -hpl
  refine ⟨l, w - l • v, bs.coord 1 + c1 • bs.coord 0 + (σ - l) • bs.coord 2, ?_⟩
  intro x
  have hfg : M.mulVecLin = l • LinearMap.id
      + (bs.coord 1 + c1 • bs.coord 0 + (σ - l) • bs.coord 2).smulRight (w - l • v) := by
    refine bs.ext fun i => ?_
    fin_cases i
    · have hb0 : bs 0 = e := by simp [hbs]
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      rw [hb0, hMe, hk0]
      module
    · have hb0 : bs 1 = v := by simp [hbs]
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      rw [hb0, hMv]
      module
    · have hb0 : bs 2 = w := by simp [hbs]
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      rw [hb0, hMw, hτ]
      module
  have := LinearMap.congr_fun hfg x
  simpa using this

end CFSG.LeanEval.Ore
