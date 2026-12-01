module

public import LeanEval.Ore.Lie.GLCore.Defs
public import LeanEval.Ore.Lie.GLCore.Bridge
public import LeanEval.Ore.Lie.GLCore.PairEquiv
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
Helpers for `phiFact_one`: conjugation invariance of `IsCyc` and moving a pair of vectors.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem conj_pow (P Pi B : Matrix ι ι K) (h1 : P * Pi = 1) (h2 : Pi * P = 1) (k : ℕ) :
    (P * B * Pi) ^ k = P * B ^ k * Pi := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc P * B ^ k * Pi * (P * B * Pi) = P * B ^ k * (Pi * P) * B * Pi := by
          simp only [mul_assoc]
      _ = P * (B ^ k * B) * Pi := by rw [h2, mul_one, mul_assoc P, mul_assoc P]

theorem aeval_conj (P Pi B : Matrix ι ι K) (h1 : P * Pi = 1) (h2 : Pi * P = 1) (g : K[X]) :
    aeval (P * B * Pi) g = P * aeval B g * Pi := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conj_pow P Pi B h1 h2, mul_smul_comm, smul_mul_assoc]

theorem IsCyc.conj {B : Matrix ι ι K} {f : K[X]} (hB : IsCyc B f) (P Pi : Matrix ι ι K)
    (h1 : P * Pi = 1) (h2 : Pi * P = 1) : IsCyc (P * B * Pi) f := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.charpoly_mul_comm, ← mul_assoc, h2, one_mul]; exact hB.1
  · have hint : IsIntegral K (P * B * Pi) := Algebra.IsIntegral.isIntegral _
    have d1 : minpoly K (P * B * Pi) ∣ f := by
      apply minpoly.dvd
      rw [aeval_conj P Pi B h1 h2, hB.aeval_eq_zero]; simp
    have d2 : f ∣ minpoly K (P * B * Pi) := by
      apply hB.dvd
      have h0 := minpoly.aeval K (P * B * Pi)
      rw [aeval_conj P Pi B h1 h2] at h0
      have : aeval B (minpoly K (P * B * Pi)) =
          Pi * (P * aeval B (minpoly K (P * B * Pi)) * Pi) * P := by
        calc aeval B (minpoly K (P * B * Pi))
            = (Pi * P) * aeval B (minpoly K (P * B * Pi)) * (Pi * P) := by rw [h2]; simp
          _ = _ := by simp only [mul_assoc]
      rw [this, h0]; simp
    exact (eq_of_monic_of_associated (minpoly.monic hint) hB.monic
      (associated_of_dvd_dvd d1 d2))

/-- Union of two proper subspaces is not everything. -/
theorem exists_not_mem_two {V : Type*} [AddCommGroup V] [Module K V] (A B : Submodule K V)
    (hA : A ≠ ⊤) (hB : B ≠ ⊤) : ∃ v, v ∉ A ∧ v ∉ B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha⟩ : ∃ a, a ∉ A := by
    by_contra h; push Not at h; exact hA (eq_top_iff.2 fun x _ => h x)
  obtain ⟨b, hb⟩ : ∃ b, b ∉ B := by
    by_contra h; push Not at h; exact hB (eq_top_iff.2 fun x _ => h x)
  have haB : a ∈ B := hcon a ha
  have hbA : b ∈ A := by
    by_contra h; exact hb (hcon b h)
  have h1 : a + b ∈ A ∨ a + b ∈ B := by
    by_cases h : a + b ∈ A
    · exact Or.inl h
    · exact Or.inr (hcon _ h)
  rcases h1 with h | h
  · exact ha (by simpa using A.sub_mem h hbA)
  · exact hb (by simpa using B.sub_mem h haB)

/-- The functional `v ↦ w ⬝ᵥ v`. -/
def dotLin (w : ι → K) : (ι → K) →ₗ[K] K where
  toFun v := w ⬝ᵥ v
  map_add' x y := dotProduct_add w x y
  map_smul' c x := by simp [dotProduct_smul]

theorem ker_dotLin_ne_top (w : ι → K) (hw : w ≠ 0) : LinearMap.ker (dotLin w) ≠ ⊤ := by
  intro h
  apply hw
  funext i
  have : (dotLin w) (Pi.single i 1) = 0 := by
    have : (Pi.single i 1 : ι → K) ∈ LinearMap.ker (dotLin w) := by rw [h]; trivial
    exact this
  simpa [dotLin] using this

theorem li_pair {V : Type*} [AddCommGroup V] [Module K V] {u z : V} (hz : z ≠ 0)
    (hu : u ∉ Submodule.span K {z}) : LinearIndependent K ![u, z] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases hs : s = 0
  · subst hs
    simp only [zero_smul, zero_add, smul_eq_zero] at hst
    exact ⟨rfl, hst.resolve_right hz⟩
  · exfalso
    apply hu
    have : u = (-(t / s)) • z := by
      have h2 : s • u = -(t • z) := eq_neg_of_add_eq_zero_left hst
      calc u = s⁻¹ • (s • u) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
        _ = s⁻¹ • (-(t • z)) := by rw [h2]
        _ = (-(t / s)) • z := by rw [smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem li_pair' {V : Type*} [AddCommGroup V] [Module K V] {u z : V} (hz : z ≠ 0)
    (hu : u ∉ Submodule.span K {z}) : LinearIndependent K ![z, u] := by
  have h := LinearIndependent.pair_iff.1 (li_pair hz hu)
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have := h t s (by rw [add_comm]; exact hst)
  exact ⟨this.2, this.1⟩

theorem exists_P (hι : 1 ≤ Fintype.card ι) (w r0 c0 z : ι → K) (hw : w ≠ 0) (hr : r0 ≠ 0)
    (hc : c0 ≠ 0) (hz : z ≠ 0) :
    ∃ P Pi : Matrix ι ι K, P * Pi = 1 ∧ Pi * P = 1 ∧ w ⬝ᵥ (Pi *ᵥ c0) ≠ 0 ∧ r0 ⬝ᵥ (P *ᵥ z) ≠ 0 := by
  rcases Nat.lt_or_ge (Fintype.card ι) 2 with h2 | h2
  · -- one-dimensional: any two nonzero vectors pair nontrivially
    have h1 : Fintype.card ι = 1 := by omega
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 h1
    have huniv : (Finset.univ : Finset ι) = {i} := by
      ext j; simp [hi j]
    have hne : ∀ a b : ι → K, a ≠ 0 → b ≠ 0 → a ⬝ᵥ b ≠ 0 := by
      intro a b ha hb
      have ha' : a i ≠ 0 := fun h => ha (funext fun j => by rw [hi j]; exact h)
      have hb' : b i ≠ 0 := fun h => hb (funext fun j => by rw [hi j]; exact h)
      simp [dotProduct, huniv, ha', hb']
    exact ⟨1, 1, by simp, by simp, by simpa using hne w c0 hw hc, by simpa using hne r0 z hr hz⟩
  · have hfin : Module.finrank K (ι → K) = Fintype.card ι := by simp
    have hspan : ∀ x : ι → K, x ≠ 0 → Submodule.span K {x} ≠ ⊤ := by
      intro x hx htop
      have : Module.finrank K (Submodule.span K {x}) = 1 := finrank_span_singleton hx
      rw [htop, finrank_top, hfin] at this
      omega
    obtain ⟨u, hu1, hu2⟩ := exists_not_mem_two _ _ (ker_dotLin_ne_top w hw) (hspan z hz)
    obtain ⟨y, hy1, hy2⟩ := exists_not_mem_two _ _ (ker_dotLin_ne_top r0 hr) (hspan c0 hc)
    obtain ⟨P', h1, h2'⟩ := exists_equiv_pair (li_pair hz hu2) (li_pair' hc hy2)
    refine ⟨LinearMap.toMatrix' (P' : (ι → K) →ₗ[K] (ι → K)),
      LinearMap.toMatrix' (P'.symm : (ι → K) →ₗ[K] (ι → K)), ?_, ?_, ?_, ?_⟩
    · rw [← LinearMap.toMatrix'_comp]
      have : (P' : (ι → K) →ₗ[K] (ι → K)) ∘ₗ (P'.symm : (ι → K) →ₗ[K] (ι → K)) = LinearMap.id := by
        ext v; simp
      rw [this, LinearMap.toMatrix'_id]
    · rw [← LinearMap.toMatrix'_comp]
      have : (P'.symm : (ι → K) →ₗ[K] (ι → K)) ∘ₗ (P' : (ι → K) →ₗ[K] (ι → K)) = LinearMap.id := by
        ext v; simp
      rw [this, LinearMap.toMatrix'_id]
    · have : LinearMap.toMatrix' (P'.symm : (ι → K) →ₗ[K] (ι → K)) *ᵥ c0 = u := by
        rw [LinearMap.toMatrix'_mulVec]
        simp [← h1]
      rw [this]
      exact hu1
    · have : LinearMap.toMatrix' (P' : (ι → K) →ₗ[K] (ι → K)) *ᵥ z = y := by
        rw [LinearMap.toMatrix'_mulVec]
        simpa using h2'
      rw [this]
      exact hy1

end CFSG.LeanEval.Ore.GLCore
