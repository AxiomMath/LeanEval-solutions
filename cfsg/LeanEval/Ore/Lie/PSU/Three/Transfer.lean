module

public import LeanEval.Ore.Lie.PSU.Three.Final
public import CFSG.Open.StatedDefs

/-!
# PSU_3: transfer and main theorem

Transfer between the stated model and the concrete model (`mem_stated_iff`, `conj_to`, `conj_from`) and `su3_main`: for `q ≥ 3`, every element of `SU_3(q)` is a commutator up to scalars.
-/

public section

namespace CFSG.LeanEval.Ore.SU3

open Matrix CFSG.Open

variable {K : Type} [Field K] [Finite K] {q : ℕ} {σ : K →+* K}

theorem mem_stated_iff (hσ : ∀ x, σ x = x ^ q) (A : GL (Fin 3) K) :
    A ∈ StatedSU 3 q K ↔ A ∈ SU σ (1 : Matrix (Fin 3) (Fin 3) K) := by
  have hmap : ∀ M : Matrix (Fin 3) (Fin 3) K, adj σ M = (M.map fun x => x ^ q)ᵀ := by
    intro M
    have : (σ : K → K) = fun x => x ^ q := funext hσ
    simp [adj, this]
  constructor
  · intro hA
    refine (Subgroup.closure_le (SU σ 1)).2 ?_ hA
    rintro B ⟨hB1, hB2⟩
    exact ⟨by rw [hmap, Matrix.mul_one]; exact hB2, hB1⟩
  · intro hA
    apply Subgroup.subset_closure
    refine ⟨hA.2, ?_⟩
    have := hA.1
    rwa [hmap, Matrix.mul_one] at this

section Conj

variable (P : GL (Fin 3) K) (hP : adj σ (P : Matrix (Fin 3) (Fin 3) K) * Jm * (P : Matrix (Fin 3) (Fin 3) K) = 1)

include hP in
theorem adjQ_Q : adj σ ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
    ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = Jm := by
  have h1 : (P : Matrix (Fin 3) (Fin 3) K) * ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = 1 := by
    rw [← Units.val_mul]; simp
  have h2 : adj σ ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * adj σ (P : Matrix (Fin 3) (Fin 3) K) = 1 := by
    rw [← adj_mul, h1, adj_one]
  calc adj σ ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
      ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)
      = adj σ ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
        (adj σ (P : Matrix (Fin 3) (Fin 3) K) * Jm * (P : Matrix (Fin 3) (Fin 3) K)) *
        ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) := by rw [hP]; simp
    _ = (adj σ ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * adj σ (P : Matrix (Fin 3) (Fin 3) K)) *
        Jm * ((P : Matrix (Fin 3) (Fin 3) K) * ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)) := by
        simp only [Matrix.mul_assoc]
    _ = Jm := by rw [h1, h2]; simp

theorem det_conj (P g : GL (Fin 3) K) :
    ((P * g * P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det =
      (g : Matrix (Fin 3) (Fin 3) K).det := by
  have h : (P : Matrix (Fin 3) (Fin 3) K).det * ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul]; simp
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
  calc _ = ((P : Matrix (Fin 3) (Fin 3) K).det * ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det) *
      (g : Matrix (Fin 3) (Fin 3) K).det := by ring
    _ = _ := by rw [h, one_mul]

theorem det_conj' (P g : GL (Fin 3) K) :
    ((P⁻¹ * g * P : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det =
      (g : Matrix (Fin 3) (Fin 3) K).det := by
  simpa using det_conj P⁻¹ g

include hP in
theorem conj_to {g : GL (Fin 3) K} (hg : g ∈ SU σ (1 : Matrix (Fin 3) (Fin 3) K)) :
    P * g * P⁻¹ ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K) := by
  refine ⟨?_, by rw [det_conj, hg.2]⟩
  have hg1 := hg.1
  rw [Matrix.mul_one] at hg1
  have hP' : ∀ X : Matrix (Fin 3) (Fin 3) K, adj σ (P : Matrix (Fin 3) (Fin 3) K) *
      (Jm * ((P : Matrix (Fin 3) (Fin 3) K) * X)) = X := by
    intro X
    calc _ = (adj σ (P : Matrix (Fin 3) (Fin 3) K) * Jm * (P : Matrix (Fin 3) (Fin 3) K)) * X := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hP, Matrix.one_mul]
  have hg' : ∀ X : Matrix (Fin 3) (Fin 3) K, adj σ (g : Matrix (Fin 3) (Fin 3) K) *
      ((g : Matrix (Fin 3) (Fin 3) K) * X) = X := by
    intro X
    rw [← Matrix.mul_assoc, hg1, Matrix.one_mul]
  simp only [Units.val_mul, adj_mul, Matrix.mul_assoc]
  rw [hP', hg', adjQ_Q P hP]

include hP in
theorem conj_from {h : GL (Fin 3) K} (hh : h ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K)) :
    P⁻¹ * h * P ∈ SU σ (1 : Matrix (Fin 3) (Fin 3) K) := by
  refine ⟨?_, by rw [det_conj', hh.2]⟩
  have hh1 := hh.1
  have hh' : ∀ X : Matrix (Fin 3) (Fin 3) K, adj σ (h : Matrix (Fin 3) (Fin 3) K) *
      (Jm * ((h : Matrix (Fin 3) (Fin 3) K) * X)) = Jm * X := by
    intro X
    calc _ = (adj σ (h : Matrix (Fin 3) (Fin 3) K) * Jm * (h : Matrix (Fin 3) (Fin 3) K)) * X := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hh1]
  rw [Matrix.mul_one]
  simp only [Units.val_mul, adj_mul, Matrix.mul_assoc]
  have e : ∀ X : Matrix (Fin 3) (Fin 3) K, adj σ ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
      (((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * X) = Jm * X := by
    intro X
    rw [← Matrix.mul_assoc, adjQ_Q P hP]
  rw [e, hh', ← Matrix.mul_assoc, hP]

end Conj

theorem exists_P (hσσ : ∀ x, σ (σ x) = x) (hT : ∀ s : K, σ s = s → ∃ b, b + σ b = s)
    (hN : ∀ s : K, σ s = s → ∃ a, a * σ a = s) :
    ∃ P : GL (Fin 3) K, adj σ (P : Matrix (Fin 3) (Fin 3) K) * Jm * (P : Matrix (Fin 3) (Fin 3) K) = 1 := by
  obtain ⟨β, hβ⟩ := hT 1 (by simp)
  obtain ⟨γ, hγ⟩ := hN (-1) (by simp)
  have hγ0 : γ ≠ 0 := by
    rintro rfl; simp at hγ
  set M : Matrix (Fin 3) (Fin 3) K := !![0, 1, γ; 1, 0, 0; 0, β, -(σ β * γ)] with hM
  have hdet : M.det = γ := by
    simp [hM, Matrix.det_fin_three]
    linear_combination γ * hβ
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hdet]; exact hγ0), ?_⟩
  change adj σ M * Jm * M = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, hM, Jm, Matrix.mul_apply, Fin.sum_univ_three, hσσ] <;>
    first | done | linear_combination hβ | ring1 | linear_combination (-(σ γ * γ)) * hβ - hγ

theorem su3_main (q : ℕ) (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) (g : GL (Fin 3) K)
    (hg : g ∈ StatedSU 3 q K) :
    ∃ a ∈ StatedSU 3 q K, ∃ b ∈ StatedSU 3 q K, ∃ c ∈ StatedScalars (Fin 3) K,
      a * b * a⁻¹ * b⁻¹ = g * c := by
  obtain ⟨σ, hσ, hσσ⟩ := exists_sigma hK
  have hN := norm_surj σ hσ hK hq
  have hT := trace_surj σ hσ hσσ hK hq
  obtain ⟨P, hP⟩ := exists_P hσσ hT hN
  have hgS := (mem_stated_iff hσ g).1 hg
  by_cases hs : ∃ s : K, (g : Matrix (Fin 3) (Fin 3) K) = s • (1 : Matrix (Fin 3) (Fin 3) K)
  · obtain ⟨s, hs⟩ := hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      have := hgS.2
      rw [hs] at this
      simp at this
    have hgsc : g = Matrix.GeneralLinearGroup.scalar (Fin 3) (Units.mk0 s hs0) := by
      apply Units.ext
      simp [hs, Matrix.smul_one_eq_diagonal]
    refine ⟨1, (StatedSU 3 q K).one_mem, 1, (StatedSU 3 q K).one_mem, g⁻¹, ?_, by simp⟩
    rw [hgsc]
    exact (StatedScalars (Fin 3) K).inv_mem ⟨_, rfl⟩
  · have hg' := conj_to P hP hgS
    have hns' : ¬ ∃ s : K, ((P * g * P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
        s • (1 : Matrix (Fin 3) (Fin 3) K) := by
      rintro ⟨s, hs'⟩
      apply hs
      refine ⟨s, ?_⟩
      have e1 : ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
          ((P * g * P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * (P : Matrix (Fin 3) (Fin 3) K) =
          (g : Matrix (Fin 3) (Fin 3) K) := by
        have h := congrArg (fun X : GL (Fin 3) K => (X : Matrix (Fin 3) (Fin 3) K))
          (show P⁻¹ * (P * g * P⁻¹) * P = g by group)
        simpa only [Units.val_mul] using h
      rw [← e1, hs']
      have : ((P⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * (P : Matrix (Fin 3) (Fin 3) K) = 1 := by
        rw [← Units.val_mul]; simp
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, this]
    obtain ⟨a', ha', b', hb', hab⟩ := comm_of_nonscalar hσ hσσ hK hq hg' hns'
    refine ⟨P⁻¹ * a' * P, (mem_stated_iff hσ _).2 (conj_from P hP ha'), P⁻¹ * b' * P,
      (mem_stated_iff hσ _).2 (conj_from P hP hb'), 1, (StatedScalars (Fin 3) K).one_mem, ?_⟩
    calc P⁻¹ * a' * P * (P⁻¹ * b' * P) * (P⁻¹ * a' * P)⁻¹ * (P⁻¹ * b' * P)⁻¹
        = P⁻¹ * (a' * b' * a'⁻¹ * b'⁻¹) * P := by group
      _ = g * 1 := by rw [hab]; group

end CFSG.LeanEval.Ore.SU3
