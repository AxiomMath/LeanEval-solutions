module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegAux
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.Fin

/-!
# Transport of the finite check `ZGood` to a field with three elements
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

namespace CNeg3

variable {K : Type} [Field K]

/-- image of a `ZMod 3` matrix -/
@[expose] def mk (ψ : ZMod 3 →+* K) (X : M3Z) : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => ψ (X i j)

lemma not_rank1_minor {M : Matrix (Fin 3) (Fin 3) K} (a1 a2 b1 b2 : Fin 3)
    (h : M a1 b1 * M a2 b2 - M a1 b2 * M a2 b1 ≠ 0) : ¬ ∃ u v : Fin 3 → K, vecMulVec u v = M := by
  rintro ⟨u, v, hM⟩
  apply h
  have e : ∀ x y, M x y = u x * v y := fun x y => by rw [← hM]; rfl
  rw [e, e, e, e]; ring

lemma ent_eq (ψ : ZMod 3 →+* K) (A B C : M3Z) (ε : ZMod 3) :
    ψ ε • ((1 + mk ψ B * mk ψ C) * mk ψ A) = Matrix.of fun i j => ψ (Ef A B C ε i j) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ef, mmf, idf, mk, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply] <;> ring

lemma good_K [Finite K] (ψ : ZMod 3 →+* K) (hψ : Function.Injective ψ) (hcard : Nat.card K = 3)
    (A B C : M3Z) (ε : ZMod 3) (h : ZGood A B C ε) :
    (mk ψ B)ᵀ = mk ψ B ∧ (ψ ε • ((1 + mk ψ B * mk ψ C) * mk ψ A)).det = 1 ∧
      SiegelServable 3 K (ψ ε • ((1 + mk ψ B * mk ψ C) * mk ψ A)) := by
  obtain ⟨hs, hdet, ⟨a, b, hab, hne⟩, ⟨a1, a2, b1, b2, hm1⟩, ⟨c1, c2, d1, d2, hm2⟩⟩ := h
  rw [ent_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; simp [mk, hs i j]
  · rw [Matrix.det_fin_three]
    have := congrArg ψ hdet
    simp only [detf, map_sub, map_mul, map_add, map_one] at this
    simp only [Matrix.of_apply]
    linear_combination this
  · intro s hs'
    have := congrFun₂ hs' a b
    simp [Matrix.one_apply, hab] at this
    exact hne (hψ (by simpa using this))
  · intro _
    refine not_rank1_minor a1 a2 b1 b2 ?_
    intro hz
    apply hm1
    apply hψ
    have e : ∀ i j, ((Matrix.of fun i j => ψ (Ef A B C ε i j)) - 1 : Matrix (Fin 3) (Fin 3) K) i j =
        ψ (Ef A B C ε i j - idf i j) := fun i j => by
      by_cases hij : i = j <;> simp [idf, hij, Matrix.one_apply]
    rw [e, e, e, e] at hz
    simpa only [map_sub, map_mul, map_zero] using hz
  · intro _
    refine not_rank1_minor c1 c2 d1 d2 ?_
    intro hz
    apply hm2
    apply hψ
    have e : ∀ i j, ((Matrix.of fun i j => ψ (Ef A B C ε i j)) + 1 : Matrix (Fin 3) (Fin 3) K) i j =
        ψ (Ef A B C ε i j + idf i j) := fun i j => by
      by_cases hij : i = j <;> simp [idf, hij, Matrix.one_apply]
    rw [e, e, e, e] at hz
    simpa only [map_add, map_sub, map_mul, map_zero] using hz

end CNeg3

end CFSG.LeanEval.Ore
