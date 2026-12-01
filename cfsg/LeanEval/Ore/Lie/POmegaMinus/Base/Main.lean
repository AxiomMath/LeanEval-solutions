module

public import LeanEval.Ore.Lie.POmegaMinus.Base.Range
public import LeanEval.Ore.Lie.PSL.TwoAux

/-!
# Base case of the Ω⁻ induction: every element of `Ω⁻₄(K)` is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus.Base

variable {K : Type} [Field K] [Finite K] (b c : K) [Fact (Irreducible (fp b c))]

open Matrix
open scoped commutatorElement

theorem rho_scalar (A : SpecialLinearGroup (Fin 2) (F b c))
    (h : ¬((A : Matrix (Fin 2) (Fin 2) (F b c)) 0 1 ≠ 0 ∨ (A : Matrix (Fin 2) (Fin 2) (F b c)) 1 0 ≠ 0 ∨
      (A : Matrix (Fin 2) (Fin 2) (F b c)) 0 0 ≠ (A : Matrix (Fin 2) (Fin 2) (F b c)) 1 1)) :
    rho b c A = 1 := by
  push Not at h
  obtain ⟨h01, h10, h00⟩ := h
  have hdet : (A : Matrix (Fin 2) (Fin 2) (F b c)).det = 1 := A.2
  rw [det_fin_two, h01, h10, ← h00] at hdet
  have hsq : (A : Matrix (Fin 2) (Fin 2) (F b c)) 0 0 ^ 2 = 1 := by linear_combination hdet
  have hAm : (A : Matrix (Fin 2) (Fin 2) (F b c)) = (A : Matrix (Fin 2) (Fin 2) (F b c)) 0 0 • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]
  have hact : ∀ v, act b c A v = v := by
    intro v
    apply Phi_inj b c
    rw [act_spec]
    have hx : (A : Matrix (Fin 2) (Fin 2) (F b c)) 0 0 = 1 ∨ (A : Matrix (Fin 2) (Fin 2) (F b c)) 0 0 = -1 := by
      have : ((A : Matrix (Fin 2) (Fin 2) (F b c)) 0 0 - 1) * ((A : Matrix (Fin 2) (Fin 2) (F b c)) 0 0 + 1) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.1 this with h | h
      · left; exact sub_eq_zero.1 h
      · right; exact eq_neg_of_add_eq_zero_left h
    rw [hAm]
    rcases hx with h | h <;> rw [h]
    · simp [ct]
    · have e : ((-1 : Matrix (Fin 2) (Fin 2) (F b c)).map (sg b c)) = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      simp [ct, e]
  have hM : ∀ v, Matrix.mulVec ((rho b c A : Matrix.GeneralLinearGroup (Idx 1) K) : Matrix (Idx 1) (Idx 1) K) v = v := by
    intro v; rw [rho_mulVec, hact]
  apply Units.ext
  ext i j
  have := congrFun (hM (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this

theorem rt_good : rt b c ≠ 0 ∧ rt b c ^ 2 ≠ 1 := by
  constructor
  · intro h
    exact rt_ne b c 0 (by simpa using h)
  · intro h
    have : (rt b c - 1) * (rt b c + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact rt_ne b c 1 (by simpa [sub_eq_zero] using h)
    · exact rt_ne b c (-1) (by simpa [eq_neg_iff_add_eq_zero] using h)

theorem rho_commutator (A : SpecialLinearGroup (Fin 2) (F b c)) :
    ∃ X Y : SpecialLinearGroup (Fin 2) (F b c), rho b c A = ⁅rho b c X, rho b c Y⁆ := by
  by_cases hg : (A : Matrix (Fin 2) (Fin 2) (F b c)) 0 1 ≠ 0 ∨ (A : Matrix (Fin 2) (Fin 2) (F b c)) 1 0 ≠ 0 ∨
      (A : Matrix (Fin 2) (Fin 2) (F b c)) 0 0 ≠ (A : Matrix (Fin 2) (Fin 2) (F b c)) 1 1
  · obtain ⟨X, Y, h⟩ := mem_commutatorSet_of_nonscalar (rt b c) (rt_good b c).1 (rt_good b c).2 A hg
    refine ⟨X, Y, ?_⟩
    rw [← h, commutatorElement_def]
    simp only [map_mul, map_inv]
  · exact ⟨1, 1, by rw [rho_scalar b c A hg]; simp⟩

theorem rho_mem_omega (A : SpecialLinearGroup (Fin 2) (F b c)) : rho b c A ∈ OmegaM 1 K b c := by
  obtain ⟨X, Y, h⟩ := rho_commutator b c A
  rw [h]
  exact Subgroup.commutator_mem_commutator (rho_mem_iso b c X) (rho_mem_iso b c Y)

/-- **Base case**: every element of `Ω⁻₄(K)` is a commutator. -/
theorem omegaMinus_base_aux : commutatorSet (OmegaM 1 K b c) = Set.univ := by
  ext ⟨g, hg⟩
  simp only [Set.mem_univ, iff_true]
  obtain ⟨A, rfl⟩ := omega_le_range b c hg
  obtain ⟨X, Y, h⟩ := rho_commutator b c A
  exact ⟨⟨rho b c X, rho_mem_omega b c X⟩, ⟨rho b c Y, rho_mem_omega b c Y⟩, Subtype.ext h.symm⟩

end CFSG.LeanEval.Ore.OmegaMinus.Base

namespace CFSG.LeanEval.Ore.OmegaMinus

/-- **Base case of the Ω⁻ induction** (`Ω⁻₄ ≅ PSL₂(q²)`): every element of `Ω⁻₄(K)` is a commutator. -/
theorem omegaMinus_base (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    commutatorSet (OmegaM 1 K b c) = Set.univ := by
  haveI : Fact (Irreducible (Base.fp b c)) := ⟨Base.fp_irr b c hbc⟩
  exact Base.omegaMinus_base_aux b c

/-- `omegaMinus_base` in the explicit form used by the Levi induction (`IsCommIn`). -/
theorem omegaMinus_full_one_base (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (g : Matrix.GeneralLinearGroup (Idx 1) K)
    (hg : g ∈ OmegaM 1 K b c) :
    ∃ a ∈ OmegaM 1 K b c, ∃ b' ∈ OmegaM 1 K b c, a * b' * a⁻¹ * b'⁻¹ = g := by
  have h : (⟨g, hg⟩ : OmegaM 1 K b c) ∈ commutatorSet (OmegaM 1 K b c) := by
    rw [omegaMinus_base K b c hbc]; trivial
  obtain ⟨x, y, hxy⟩ := h
  refine ⟨x, x.2, y, y.2, ?_⟩
  have := congrArg Subtype.val hxy
  simpa [commutatorElement_def] using this

end CFSG.LeanEval.Ore.OmegaMinus
