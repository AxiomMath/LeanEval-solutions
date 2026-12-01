module

public import LeanEval.Ore.Lie.PSU.RankGauss.Induction
public import CFSG.Open.StatedDefs

/-!
# SU_n rank induction: transfer

Transfers the commutator statement between the stated model and the concrete model (`mem_stated_iff`, `conj_to'`, `conj_from'`), concluding `su_rank_core`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.Open

variable {K : Type} [Field K] {σ : K →+* K} {n : ℕ}

/-- `SU_n` for the identity form -/
@[expose] def SU1 (σ : K →+* K) (n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {A | adjN σ (A : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K) = 1 ∧
    (A : Matrix (Fin n) (Fin n) K).det = 1}
  one_mem' := by simp [adjN_one]
  mul_mem' := by
    rintro A B ⟨hA, dA⟩ ⟨hB, dB⟩
    refine ⟨?_, by simp [dA, dB]⟩
    simp only [Units.val_mul, adjN_mul]
    calc adjN σ (B : Matrix (Fin n) (Fin n) K) * adjN σ (A : Matrix (Fin n) (Fin n) K) *
        ((A : Matrix (Fin n) (Fin n) K) * (B : Matrix (Fin n) (Fin n) K))
        = adjN σ (B : Matrix (Fin n) (Fin n) K) * (adjN σ (A : Matrix (Fin n) (Fin n) K) *
          (A : Matrix (Fin n) (Fin n) K)) * (B : Matrix (Fin n) (Fin n) K) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA, Matrix.mul_one, hB]
  inv_mem' := by
    rintro A ⟨hA, dA⟩
    refine ⟨?_, ?_⟩
    · have h1 : (A : Matrix (Fin n) (Fin n) K) * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
          = 1 := by rw [← Units.val_mul]; simp
      have h2 : adjN σ ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          adjN σ (A : Matrix (Fin n) (Fin n) K) = 1 := by
        rw [← adjN_mul, h1, adjN_one]
      calc adjN σ ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
          = adjN σ ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
            (adjN σ (A : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K)) *
            ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by rw [hA]; simp
        _ = (adjN σ ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
            adjN σ (A : Matrix (Fin n) (Fin n) K)) *
            ((A : Matrix (Fin n) (Fin n) K) * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
              := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h2, h1]; simp
    · have : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det *
          (A : Matrix (Fin n) (Fin n) K).det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul]; simp
      rwa [dA, mul_one] at this

theorem mem_stated_iff {q : ℕ} (hσ : ∀ x, σ x = x ^ q) (A : GL (Fin n) K) :
    A ∈ StatedSU n q K ↔ A ∈ SU1 σ n := by
  have hmap : ∀ M : Matrix (Fin n) (Fin n) K, adjN σ M = (M.map fun x => x ^ q)ᵀ := by
    intro M
    have : (σ : K → K) = fun x => x ^ q := funext hσ
    simp [adjN, this]
  constructor
  · intro hA
    refine (Subgroup.closure_le (SU1 σ n)).2 ?_ hA
    rintro B ⟨hB1, hB2⟩
    exact ⟨by rw [hmap]; exact hB2, hB1⟩
  · intro hA
    apply Subgroup.subset_closure
    refine ⟨hA.2, ?_⟩
    have := hA.1
    rwa [hmap] at this

section Conj

variable (P : GL (Fin n) K)
  (hP : adjN σ (P : Matrix (Fin n) (Fin n) K) * Jn n * (P : Matrix (Fin n) (Fin n) K) = 1)

include hP in
theorem adjQ_Q' : adjN σ ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
    ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Jn n := by
  have h1 : (P : Matrix (Fin n) (Fin n) K) * ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul]; simp
  have h2 : adjN σ ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * adjN σ (P : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← adjN_mul, h1, adjN_one]
  calc adjN σ ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      = adjN σ ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        (adjN σ (P : Matrix (Fin n) (Fin n) K) * Jn n * (P : Matrix (Fin n) (Fin n) K)) *
        ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by rw [hP]; simp
    _ = (adjN σ ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        adjN σ (P : Matrix (Fin n) (Fin n) K)) * Jn n *
        ((P : Matrix (Fin n) (Fin n) K) * ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
        simp only [Matrix.mul_assoc]
    _ = Jn n := by rw [h2, h1]; simp

theorem det_conj_n (P g : GL (Fin n) K) :
    ((P * g * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det =
      (g : Matrix (Fin n) (Fin n) K).det := by
  have h : (P : Matrix (Fin n) (Fin n) K).det * ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul]; simp
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
  calc _ = ((P : Matrix (Fin n) (Fin n) K).det * ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det) *
      (g : Matrix (Fin n) (Fin n) K).det := by ring
    _ = _ := by rw [h, one_mul]

include hP in
theorem conj_to' {g : GL (Fin n) K} (hg : g ∈ SU1 σ n) : P * g * P⁻¹ ∈ SUn σ n := by
  refine ⟨?_, by rw [det_conj_n, hg.2]⟩
  have hg1 := hg.1
  have hP' : ∀ X : Matrix (Fin n) (Fin n) K, adjN σ (P : Matrix (Fin n) (Fin n) K) *
      (Jn n * ((P : Matrix (Fin n) (Fin n) K) * X)) = X := by
    intro X
    calc _ = (adjN σ (P : Matrix (Fin n) (Fin n) K) * Jn n * (P : Matrix (Fin n) (Fin n) K)) * X := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hP, Matrix.one_mul]
  have hg' : ∀ X : Matrix (Fin n) (Fin n) K, adjN σ (g : Matrix (Fin n) (Fin n) K) *
      ((g : Matrix (Fin n) (Fin n) K) * X) = X := by
    intro X
    rw [← Matrix.mul_assoc, hg1, Matrix.one_mul]
  show adjN σ ((P * g * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Jn n *
    ((P * g * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Jn n
  simp only [Units.val_mul, adjN_mul, Matrix.mul_assoc]
  rw [hP', hg', adjQ_Q' P hP]

include hP in
theorem conj_from' {h : GL (Fin n) K} (hh : h ∈ SUn σ n) : P⁻¹ * h * P ∈ SU1 σ n := by
  refine ⟨?_, by simpa using (det_conj_n P⁻¹ h).trans hh.2⟩
  have hh1 : adjN σ (h : Matrix (Fin n) (Fin n) K) * Jn n * (h : Matrix (Fin n) (Fin n) K) = Jn n := hh.1
  have hh' : ∀ X : Matrix (Fin n) (Fin n) K, adjN σ (h : Matrix (Fin n) (Fin n) K) *
      (Jn n * ((h : Matrix (Fin n) (Fin n) K) * X)) = Jn n * X := by
    intro X
    calc _ = (adjN σ (h : Matrix (Fin n) (Fin n) K) * Jn n * (h : Matrix (Fin n) (Fin n) K)) * X := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hh1]
  simp only [Units.val_mul, adjN_mul, Matrix.mul_assoc]
  have e : ∀ X : Matrix (Fin n) (Fin n) K, adjN σ ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X) = Jn n * X := by
    intro X
    rw [← Matrix.mul_assoc, adjQ_Q' P hP]
  rw [e, hh', ← Matrix.mul_assoc, hP]

end Conj

/-- **The large-`q` case of `PSU_n(q)`, `n ≥ 3`.** -/
theorem su_rank_core [Finite K] (q : ℕ) (hK : Nat.card K = q ^ 2) (hn : 3 ≤ n) (hq5 : 5 ≤ q)
    (hq : 2 * n ≤ q) (g : GL (Fin n) K) (hg : g ∈ StatedSU n q K) :
    ∃ a ∈ StatedSU n q K, ∃ b ∈ StatedSU n q K, ∃ c ∈ StatedScalars (Fin n) K,
      a * b * a⁻¹ * b⁻¹ = g * c := by
  obtain ⟨σ, hσ, hσσ⟩ := SU3.exists_sigma hK
  obtain ⟨P, hP⟩ := exists_orthonormal σ hσ hσσ hK (by omega) n
  have hgS := (mem_stated_iff hσ g).1 hg
  by_cases hs : IsScalar g
  · obtain ⟨s, hs⟩ := hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      have := hgS.2
      rw [hs] at this
      have h0 : ((0 : K) • (1 : Matrix (Fin n) (Fin n) K)).det = 0 := by
        haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        rw [zero_smul]; exact Matrix.det_zero
      exact zero_ne_one (h0.symm.trans this)
    have hgsc : g = Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 s hs0) := by
      apply Units.ext
      simp [hs, Matrix.smul_one_eq_diagonal]
    refine ⟨1, (StatedSU n q K).one_mem, 1, (StatedSU n q K).one_mem, g⁻¹, ?_, by simp⟩
    rw [hgsc]
    exact (StatedScalars (Fin n) K).inv_mem ⟨_, rfl⟩
  · have hg' := conj_to' P hP hgS
    have hns' : ¬ IsScalar (P * g * P⁻¹) := by
      rintro ⟨s, hs'⟩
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
    obtain ⟨a', ha', b', hb', hab⟩ :=
      SU_comm_of_nonscalar σ hσ hσσ hK hq5 hn hq hg' hns'
    refine ⟨P⁻¹ * a' * P, (mem_stated_iff hσ _).2 (conj_from' P hP ha'), P⁻¹ * b' * P,
      (mem_stated_iff hσ _).2 (conj_from' P hP hb'), 1, (StatedScalars (Fin n) K).one_mem, ?_⟩
    calc P⁻¹ * a' * P * (P⁻¹ * b' * P) * (P⁻¹ * a' * P)⁻¹ * (P⁻¹ * b' * P)⁻¹
        = P⁻¹ * (a' * b' * a'⁻¹ * b'⁻¹) * P := by group
      _ = g * 1 := by rw [hab]; group

end CFSG.LeanEval.Ore.SUn
