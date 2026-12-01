module

public import LeanEval.Ore.Lie.GLFactor.Q5Gen
public import LeanEval.Ore.Lie.GLFactor.TransvGlue

/-!
# `q = 5`, `n` even: the transvection case `P = 1 + t·E_{0,n-1}`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type} [Field K] [Finite K]

/-- upper triangular `2·1 + N` with `N` the nilpotent Jordan block -/
@[expose] def upA (K : Type) [Field K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i i' => if i = i' then 2 else if (i' : ℕ) = i + 1 then 1 else 0

/-- the top row of `M₀` copied to the first row -/
@[expose] def top5 {m : ℕ} (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin (m+1)) (Fin 2) K :=
  Matrix.of fun i i' => if (i : ℕ) = 0 then M 1 i' else 0

theorem single_mul_apply' {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) (M : Matrix ι ι K) (r c : ι) :
    (Matrix.single i j (1 : K) * M) r c = if r = i then M j c else 0 := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases h : r = i
  · subst h
    simp
  · have h' : ¬ (i = r) := fun e => h e.symm
    simp [h, h']

theorem sigma_val {j : ℕ} (x : Fin (j+1) ⊕ Fin 2) :
    ((finSumFinEquiv x : Fin (j+1+2)) : ℕ) = Sum.elim (fun i : Fin (j+1) => (i : ℕ)) (fun i : Fin 2 => j + 1 + (i : ℕ)) x := by
  rcases x with x | x
  · rfl
  · rfl

theorem eTop_sub {j : ℕ} : (eTop (j+1) K).submatrix finSumFinEquiv finSumFinEquiv =
    Matrix.single (Sum.inl (0 : Fin (j+1))) (Sum.inr (1 : Fin 2)) (1 : K) := by
  ext x y
  rw [Matrix.submatrix_apply, eTop_apply, Matrix.single_apply]
  have hx := sigma_val x
  have hy := sigma_val y
  have key : (((finSumFinEquiv x : Fin (j+1+2)) : ℕ) = 0 ∧ ((finSumFinEquiv y : Fin (j+1+2)) : ℕ) = j + 1 + 1) ↔
      ((Sum.inl (0 : Fin (j+1)) : Fin (j+1) ⊕ Fin 2) = x ∧ (Sum.inr (1 : Fin 2) : Fin (j+1) ⊕ Fin 2) = y) := by
    rcases x with x | x <;> rcases y with y | y <;> simp only [Sum.elim_inl, Sum.elim_inr] at hx hy
    · constructor
      · rintro ⟨_, h⟩; omega
      · rintro ⟨_, h⟩; cases h
    · constructor
      · rintro ⟨h1, h2⟩
        have hy1 : y = 1 := Fin.ext (by rw [Fin.val_one]; omega)
        have hx0 : x = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        rw [hy1, hx0]; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        have hx0 : x = 0 := (Sum.inl.inj h1).symm
        have hy1 : y = 1 := (Sum.inr.inj h2).symm
        rw [hx, hy, hx0, hy1]; simp
    · constructor
      · rintro ⟨h, _⟩; omega
      · rintro ⟨h, _⟩; cases h
    · constructor
      · rintro ⟨h, _⟩; omega
      · rintro ⟨h, _⟩; cases h
  rw [if_congr key rfl rfl]

theorem q5_transv (hK : Nat.card K = 5) (j : ℕ) (hm : Even (j + 1)) (t : K) :
    ∃ s g₀ : GL (Fin (j+1+2)) K, WeakReg (s : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin (j+1+2)) K) : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) ∧
      IsSquare ((s : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K).det) ∧
      IsSquare ((g₀ : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K).det) ∧
      ((s * (g₀ * s * g₀⁻¹)⁻¹ : GL (Fin (j+1+2)) K) : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) =
        1 + t • eTop (j+1) K := by
  classical
  obtain ⟨h5, hns⟩ := five_facts hK
  have h2 : (2 : K) ≠ 0 := by
    intro h; have : (1 : K) = 0 := by linear_combination h5 - 2 * h
    exact one_ne_zero this
  have h4 : (4 : K) ≠ 0 := by
    intro h; have : (1 : K) = 0 := by linear_combination h5 - h
    exact one_ne_zero this
  set A : Matrix (Fin (j+1)) (Fin (j+1)) K := upA K (j+1) with hA
  have hA0 : ∀ i i' : Fin (j+1), i' < i → A i i' = 0 := fun i i' h => by
    have h1 : i ≠ i' := h.ne'
    have h2' : ¬ ((i' : ℕ) = i + 1) := by have := Fin.lt_def.1 h; omega
    simp [hA, upA, h1, h2']
  have hAd : ∀ i, A i i = 2 := fun i => by simp [hA, upA]
  have hAs : ∀ i i' : Fin (j+1), (i : ℕ) + 1 = i' → A i i' ≠ 0 := fun i i' h => by
    have h1 : i ≠ i' := fun e => by subst e; omega
    simp [hA, upA, h1, h.symm]
  obtain ⟨vA, hvA⟩ := isCyclicVec_upper_const A 2 hA0 hAd hAs
  have hAc : A.charpoly = (X - C 2) ^ (j+1) := by
    rw [charpoly_upper _ hA0]
    simp [hAd]
  have hdA : A.det = 2 ^ (j+1) := by
    have : A.BlockTriangular id := fun i i' h => hA0 i i' h
    rw [Matrix.det_of_upperTriangular this]; simp [hAd]
  set M0 : Matrix (Fin 2) (Fin 2) K := !![0, -4; 1, 3] with hM0
  have hM0tr : M0.trace = 3 := by simp [hM0, Matrix.trace_fin_two]
  have hM0det : M0.det = 4 := by rw [hM0, Matrix.det_fin_two_of]; ring
  have hM0c : M0 1 0 ≠ 0 := by simp [hM0]
  set σ : Fin (j+1) ⊕ Fin 2 ≃ Fin (j+1+2) := finSumFinEquiv with hσ
  set sb : Matrix (Fin (j+1) ⊕ Fin 2) (Fin (j+1) ⊕ Fin 2) K := fromBlocks A 0 0 M0 with hsb
  set sb' : Matrix (Fin (j+1) ⊕ Fin 2) (Fin (j+1) ⊕ Fin 2) K :=
    fromBlocks A (-(t • top5 M0)) 0 M0 with hsb'
  set S : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K := sb.submatrix σ.symm σ.symm with hS
  set S' : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K := sb'.submatrix σ.symm σ.symm with hS'
  have hSs : S.submatrix σ σ = sb := submatrix_sum_symm sb
  have hS's : S'.submatrix σ σ = sb' := submatrix_sum_symm sb'
  have hrel : (1 + t • eTop (j+1) K) * S' = S := by
    have hE : (eTop (j+1) K * S').submatrix σ σ = Matrix.single (Sum.inl (0 : Fin (j+1))) (Sum.inr (1 : Fin 2)) (1 : K) * sb' := by
      rw [← Matrix.submatrix_mul_equiv _ _ σ σ σ, eTop_sub, hS's]
    apply submatrix_sum_inj
    ext r c
    have hE' := congrFun (congrFun hE r) c
    rw [Matrix.submatrix_apply, single_mul_apply'] at hE'
    have h1 := congrFun (congrFun hS's r) c
    have h2' := congrFun (congrFun hSs r) c
    rw [Matrix.submatrix_apply] at h1 h2'
    rw [Matrix.submatrix_apply, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, hE', h1, Matrix.submatrix_apply, h2']
    rcases r with i | i <;> rcases c with i' | i' <;>
      simp [hsb, hsb', top5, Matrix.fromBlocks]
  have hdS : S.det = 2 ^ (j+1) * 4 := by
    rw [hS, Matrix.det_submatrix_equiv_self, hsb, Matrix.det_fromBlocks_zero₁₂, hdA, hM0det]
  have hdS' : S'.det = 2 ^ (j+1) * 4 := by
    rw [hS', Matrix.det_submatrix_equiv_self, hsb', Matrix.det_fromBlocks_zero₂₁, hdA, hM0det]
  have hne : (2 : K) ^ (j+1) * 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ h2) h4
  have hSU : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).2 (by rw [hdS]; exact isUnit_iff_ne_zero.2 hne)
  have hS'U : IsUnit S' := (Matrix.isUnit_iff_isUnit_det S').2 (by
    rw [hdS']; exact isUnit_iff_ne_zero.2 hne)
  set sG : GL (Fin (j+1+2)) K := hSU.unit with hsG
  set s'G : GL (Fin (j+1+2)) K := hS'U.unit with hs'G
  have hsGv : (sG : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) = S := rfl
  have hs'Gv : (s'G : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) = S' := rfl
  obtain ⟨⟨v, hv⟩, hcp⟩ := tower_blocks_upper hK S A M0 0 (by rw [hSs]) ⟨_, hvA⟩ hAc hM0c hM0tr hM0det
  obtain ⟨⟨w, hw⟩, hcp'⟩ := tower_blocks_upper hK S' A M0 (-(t • top5 M0)) (by rw [hS's]) ⟨_, hvA⟩ hAc
    hM0c hM0tr hM0det
  obtain ⟨g₀, hg, hgd, hw1, hw2, hsq⟩ := tower_core hK (j+1) hm sG s'G v w hv hw
    (by rw [hsGv]; exact hcp) (by rw [hs'Gv]; exact hcp')
  refine ⟨sG, g₀, hw1, by rw [hg]; exact hw2, hsq, hgd, ?_⟩
  rw [hg, Units.val_mul, Matrix.coe_units_inv, hsGv, hs'Gv, ← hrel, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S').1 hS'U), Matrix.mul_one]

end CFSG.LeanEval.Ore
