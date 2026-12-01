module

public import LeanEval.Ore.Lie.PSU.Small2.Q2T.Transfer

/-!
# Piece T: the `q = 2` transfer to `StatedSU`, modulo scalars
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.Open

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

/-- **T** (`q = 2` transfer to `StatedSU`, modulo scalars, for nonscalar elements only). -/
theorem stated_comm_mod_scalar_two {n q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : q = 2)
    (H : ∀ g ∈ SUn σ n, (∀ a : K, (g : Matrix (Fin n) (Fin n) K) ≠ a • 1) → IsCommIn (SUn σ n) g)
    (g : GL (Fin n) K) (hg : g ∈ CFSG.Open.StatedSU n q K) :
    ∃ a ∈ CFSG.Open.StatedSU n q K, ∃ b ∈ CFSG.Open.StatedSU n q K,
      ∃ c ∈ CFSG.Open.StatedScalars (Fin n) K, a * b * a⁻¹ * b⁻¹ = g * c := by
  obtain ⟨P, hP⟩ := exists_orthonormal' σ hσq hσ hK (by omega) n
  have hgS := (mem_stated_iff hσq g).1 hg
  by_cases hs : ∃ s : K, (g : Matrix (Fin n) (Fin n) K) = s • 1
  · obtain ⟨s, hs⟩ := hs
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have : g = 1 := Subsingleton.elim _ _
      subst this
      exact ⟨1, (StatedSU 0 q K).one_mem, 1, (StatedSU 0 q K).one_mem, 1,
        (StatedScalars (Fin 0) K).one_mem, by simp⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      have := hgS.2
      rw [hs] at this
      have h0' : ((0 : K) • (1 : Matrix (Fin n) (Fin n) K)).det = 0 := by
        haveI : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
        rw [zero_smul]; exact Matrix.det_zero
      exact zero_ne_one (h0'.symm.trans this)
    have hgsc : g = Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 s hs0) := by
      apply Units.ext
      simp [hs, Matrix.smul_one_eq_diagonal]
    refine ⟨1, (StatedSU n q K).one_mem, 1, (StatedSU n q K).one_mem, g⁻¹, ?_, by simp⟩
    rw [hgsc]
    exact (StatedScalars (Fin n) K).inv_mem ⟨_, rfl⟩
  · have hg' := conj_to' P hP hgS
    have hns' : ∀ a : K, ((P * g * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ≠ a • 1 := by
      intro s hs'
      apply hs
      refine ⟨s, ?_⟩
      have e1 : ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          ((P * g * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (P : Matrix (Fin n) (Fin n) K) =
          (g : Matrix (Fin n) (Fin n) K) := by
        have h := congrArg (fun X : GL (Fin n) K => (X : Matrix (Fin n) (Fin n) K))
          (show P⁻¹ * (P * g * P⁻¹) * P = g by group)
        simpa only [Units.val_mul] using h
      rw [← e1, hs']
      have : ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (P : Matrix (Fin n) (Fin n) K) = 1 := by
        rw [← Units.val_mul]; simp
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, this]
    obtain ⟨a', ha', b', hb', hab⟩ := H _ hg' hns'
    refine ⟨P⁻¹ * a' * P, (mem_stated_iff hσq _).2 (conj_from' P hP ha'), P⁻¹ * b' * P,
      (mem_stated_iff hσq _).2 (conj_from' P hP hb'), 1, (StatedScalars (Fin n) K).one_mem, ?_⟩
    calc P⁻¹ * a' * P * (P⁻¹ * b' * P) * (P⁻¹ * a' * P)⁻¹ * (P⁻¹ * b' * P)⁻¹
        = P⁻¹ * (a' * b' * a'⁻¹ * b'⁻¹) * P := by group
      _ = g * 1 := by rw [hab]; group

end CFSG.LeanEval.Ore.SUn.Cell
