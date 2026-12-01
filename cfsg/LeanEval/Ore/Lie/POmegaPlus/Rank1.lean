module

public import LeanEval.Ore.Lie.POmegaPlus.RegularAux

/-!
# `Ω⁺_{2n}(K)` is abelian for `n ≤ 1`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

variable {K : Type} [Field K]

private theorem quad1 (w : Fin 1 ⊕ Fin 1 → K) :
    StatedQuadPlus 1 K w = w (.inl 0) * w (.inr 0) := by
  simp [quadPlus_apply]

/-- Structure of the isometries of the hyperbolic plane: diagonal or anti-diagonal. -/
theorem isom_rank1 {A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K}
    (hQ : ∀ v, StatedQuadPlus 1 K (A.mulVec v) = StatedQuadPlus 1 K v) :
    (A (.inl 0) (.inl 0) ≠ 0 ∧ A (.inr 0) (.inl 0) = 0 ∧ A (.inl 0) (.inr 0) = 0) ∨
      (A (.inl 0) (.inl 0) = 0 ∧ A (.inl 0) (.inr 0) ≠ 0 ∧ A (.inr 0) (.inl 0) ≠ 0) := by
  have h1 : A (.inl 0) (.inl 0) * A (.inr 0) (.inl 0) = 0 := by
    have := hQ (Pi.single (.inl 0) 1)
    rw [mulVec_single_one, quad1, quadPlus_single] at this
    exact this
  have h2 : A (.inl 0) (.inr 0) * A (.inr 0) (.inr 0) = 0 := by
    have := hQ (Pi.single (.inr 0) 1)
    rw [mulVec_single_one, quad1, quadPlus_single] at this
    exact this
  have h3 : (A (.inl 0) (.inl 0) + A (.inl 0) (.inr 0)) *
      (A (.inr 0) (.inl 0) + A (.inr 0) (.inr 0)) = 1 := by
    obtain ⟨v, hv⟩ : ∃ v : Fin 1 ⊕ Fin 1 → K,
        v = Pi.single (Sum.inl 0) 1 + Pi.single (Sum.inr 0) 1 := ⟨_, rfl⟩
    have := hQ v
    have e1 : v (Sum.inl 0) = 1 := by simp [hv]
    have e2 : v (Sum.inr 0) = 1 := by simp [hv]
    rw [hv, Matrix.mulVec_add, mulVec_single_one, mulVec_single_one, quad1] at this
    rw [← hv, quad1, e1, e2] at this
    simpa only [Pi.add_apply, mul_one] using this
  by_cases ha : A (.inl 0) (.inl 0) = 0
  · right
    rw [ha] at h3
    have hx : A (.inl 0) (.inr 0) * A (.inr 0) (.inl 0) = 1 := by linear_combination h3 - h2
    exact ⟨ha, left_ne_zero_of_mul_eq_one hx, right_ne_zero_of_mul_eq_one hx⟩
  · left
    have hba : A (.inr 0) (.inl 0) = 0 := (mul_eq_zero.1 h1).resolve_left ha
    rw [hba] at h3
    have hx : A (.inl 0) (.inl 0) * A (.inr 0) (.inr 0) = 1 := by linear_combination h3 - h2
    exact ⟨ha, hba, (mul_eq_zero.1 h2).resolve_right (right_ne_zero_of_mul_eq_one hx)⟩

private theorem type_one_comm (X Y : GL (Fin 1 ⊕ Fin 1) K)
    (hX1 : (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inl 0) (.inr 0) = 0) (hX2 : (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inr 0) (.inl 0) = 0)
    (hY1 : (Y : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inl 0) (.inr 0) = 0) (hY2 : (Y : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inr 0) (.inl 0) = 0) :
    X * Y = Y * X := by
  refine Units.ext ?_
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j,
      hX1, hX2, hY1, hY2] <;> ring

open scoped Classical in
private theorem rank1_sign :
    ∃ ε : (isomSub (StatedQuadPlus 1 K)) →* ℤˣ, ∀ A, ε A =
      if ((A : GL (Fin 1 ⊕ Fin 1) K) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inl 0) (.inl 0) = 0 then -1 else 1 := by
  refine ⟨MonoidHom.mk' (fun A => if ((A : GL (Fin 1 ⊕ Fin 1) K) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inl 0) (.inl 0) = 0
    then -1 else 1) ?_, fun A => rfl⟩
  intro A B
  have hA := isom_rank1 A.2
  have hB := isom_rank1 B.2
  have hm : (((A * B : isomSub (StatedQuadPlus 1 K)) : GL (Fin 1 ⊕ Fin 1) K) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inl 0) (.inl 0) =
      ((A : GL (Fin 1 ⊕ Fin 1) K) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inl 0) (.inl 0) *
        ((B : GL (Fin 1 ⊕ Fin 1) K) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inl 0) (.inl 0) +
      ((A : GL (Fin 1 ⊕ Fin 1) K) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inl 0) (.inr 0) *
        ((B : GL (Fin 1 ⊕ Fin 1) K) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inr 0) (.inl 0) := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [hm]
  rcases hA with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases hB with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    simp [a1, a2, a3, b1, b2, b3]

theorem omega_comm_of_lt_two (n : ℕ) (hn : n < 2) :
    ∀ x ∈ StatedOmega (StatedQuadPlus n K), ∀ y ∈ StatedOmega (StatedQuadPlus n K), x * y = y * x := by
  interval_cases n
  · intro x _ y _
    exact Units.ext (Subsingleton.elim _ _)
  · obtain ⟨ε, hε⟩ := rank1_sign (K := K)
    have hle : StatedOmega (StatedQuadPlus 1 K) ≤ ε.ker.map (isomSub (StatedQuadPlus 1 K)).subtype := by
      rw [statedOmega_eq, Subgroup.commutator_le]
      intro g hg h hh
      rw [isoGrp_eq_isomSub] at hg hh
      refine ⟨⟨g, hg⟩ * ⟨h, hh⟩ * ⟨g, hg⟩⁻¹ * ⟨h, hh⟩⁻¹, ?_, ?_⟩
      · rw [SetLike.mem_coe, MonoidHom.mem_ker]
        simp only [map_mul, map_inv]
        generalize ε ⟨g, hg⟩ = a
        generalize ε ⟨h, hh⟩ = b
        simp [mul_comm, mul_left_comm, mul_assoc]
      · simp [commutatorElement_def]
    have key : ∀ x ∈ StatedOmega (StatedQuadPlus 1 K),
        (x : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inl 0) (.inr 0) = 0 ∧ (x : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (.inr 0) (.inl 0) = 0 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hle hx
      rw [SetLike.mem_coe, MonoidHom.mem_ker, hε] at hy
      have hA := isom_rank1 y.2
      rcases hA with ⟨_, a2, a3⟩ | ⟨a1, _, _⟩
      · exact ⟨a3, a2⟩
      · rw [if_pos a1] at hy; exact absurd hy (by decide)
    intro x hx y hy
    exact type_one_comm x y (key x hx).1 (key x hx).2 (key y hy).1 (key y hy).2

end CFSG.LeanEval.Ore
