module

public import LeanEval.Ore.Lie.GLFactor.Q5Poly
public import LeanEval.Ore.Lie.GLFactor.ConjSq
public import LeanEval.Ore.Lie.GLFactor.CoprimeWeak
public import LeanEval.Ore.Lie.GLFactor.Gow5

/-!
# `q = 5`, `n` even: the abstract tower lemma
Two cyclic elements `s, s'` of `GL_{m+2}(F₅)` (`m` even) with characteristic polynomial `(X-2)^m · ψ` are
conjugate by an element of square determinant; both are weakly regular, with `det s` a square.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type} [Field K] [Finite K]

theorem z5_facts : (5 : ZMod 5) = 0 ∧ ∀ x : ZMod 5, x * x ≠ 2 := by decide

theorem five_facts (hK : Nat.card K = 5) : (5 : K) = 0 ∧ ¬ IsSquare (2 : K) := by
  classical
  haveI := Fintype.ofFinite K
  have hc : Fintype.card K = Fintype.card (ZMod 5) := by
    rw [← Nat.card_eq_fintype_card, hK]; simp
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let φ : K ≃+* ZMod 5 := FiniteField.ringEquivOfCardEq hc
  refine ⟨φ.injective (by simpa [map_ofNat] using z5_facts.1), ?_⟩
  rintro ⟨r, hr⟩
  have := congrArg φ hr
  rw [map_mul, map_ofNat] at this
  exact z5_facts.2 _ this.symm

theorem tower_core (hK : Nat.card K = 5) (m : ℕ) (hm : Even m)
    (s s' : GL (Fin (m+2)) K) (v w : Fin (m+2) → K)
    (hv : IsCyclicVec (s : Matrix (Fin (m+2)) (Fin (m+2)) K) v)
    (hw : IsCyclicVec (s' : Matrix (Fin (m+2)) (Fin (m+2)) K) w)
    (hcs : (s : Matrix (Fin (m+2)) (Fin (m+2)) K).charpoly = (X - C 2) ^ m * psi5 K)
    (hcs' : (s' : Matrix (Fin (m+2)) (Fin (m+2)) K).charpoly = (X - C 2) ^ m * psi5 K) :
    ∃ g₀ : GL (Fin (m+2)) K, g₀ * s * g₀⁻¹ = s' ∧ IsSquare (g₀ : Matrix (Fin (m+2)) (Fin (m+2)) K).det ∧
      WeakReg (s : Matrix (Fin (m+2)) (Fin (m+2)) K) ∧ WeakReg (s' : Matrix (Fin (m+2)) (Fin (m+2)) K) ∧
      IsSquare (s : Matrix (Fin (m+2)) (Fin (m+2)) K).det := by
  obtain ⟨h5, hns⟩ := five_facts hK
  have h2 : (2 : K) ≠ 0 := by
    intro h; have : (1 : K) = 0 := by linear_combination h5 - 2 * h
    exact one_ne_zero this
  have hf1 : ((X - C 2 : K[X]) ^ m * psi5 K).eval 1 = 2 := by
    obtain ⟨j, rfl⟩ := hm
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, psi5, eval_add, eval_ofNat, eval_pow]
    have : (1 - 2 : K) = -1 := by ring
    rw [this, ← two_mul, pow_mul]
    simp
    ring
  obtain ⟨g₀, hg, hgd⟩ := conj_with_square_det h2 s s' v w hv hw (hcs.trans hcs'.symm)
    ⟨1, by rw [hcs, hf1]; exact h2, by rw [hcs, hf1]; exact hns⟩
  refine ⟨g₀, hg, hgd, ?_, ?_, ?_⟩
  · exact weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) (by rw [hcs]; exact coprime_f5 h5 m)
  · exact weak_of_coprime_reverse _ (Matrix.isUnits_det_units s') (by rw [hcs']; exact coprime_f5 h5 m)
  · rw [Matrix.det_eq_sign_charpoly_coeff, hcs]
    obtain ⟨j, rfl⟩ := hm
    have hc0 : ((X - C 2 : K[X]) ^ (j + j) * psi5 K).coeff 0 = (-2) ^ (j + j) * 4 := by
      rw [coeff_zero_eq_eval_zero]
      simp [psi5]
    rw [hc0]
    refine IsSquare.mul (Even.isSquare_pow ⟨j + 1, by simp; ring⟩ _) (IsSquare.mul (Even.isSquare_pow ⟨j, rfl⟩ _) ⟨2, by norm_num⟩)
