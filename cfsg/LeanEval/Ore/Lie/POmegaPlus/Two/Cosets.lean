module

public import LeanEval.Ore.Lie.POmegaPlus.Two.Refl
public import CFSG.ClassicalInvolution.Orders.OrthogonalIndex

/-!
# `O⁺₄ = Nsub · ⟨τ, t_ν⟩`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K] [Finite K]

theorem acts_of_iso (g : GL (Fin 2 ⊕ Fin 2) K) (hg : g ∈ isoGrp (StatedQuadPlus 2 K)) :
    ∃ a b : Matrix (Fin 2) (Fin 2) K, ∃ ε : Bool, a.det * b.det = 1 ∧
      Acts (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) a b ε := by
  obtain ⟨a, b, hab, h | h⟩ := classify (g : Matrix _ _ K) ((mem_isoGrp_iff _ _).1 hg)
  · exact ⟨a, b, false, hab, by simpa [Acts, trB] using h⟩
  · exact ⟨a, b, true, hab, by simpa [Acts, trB] using h⟩

theorem acts_mul_tau {g : GL (Fin 2 ⊕ Fin 2) K} {a b : Matrix (Fin 2) (Fin 2) K}
    (h : Acts (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) a b true) :
    Acts ((g * tauGL : GL (Fin 2 ⊕ Fin 2) K) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) a b false := by
  have := Acts.mul h (tauGL_acts (K := K))
  simpa using this

/-- Characteristic two: an `X ↦ aXb` isometry is in `Nsub`. -/
theorem mem_Nsub_even (h2 : ringChar K = 2) {g : GL (Fin 2 ⊕ Fin 2) K}
    (hg : g ∈ isoGrp (StatedQuadPlus 2 K)) {a b : Matrix (Fin 2) (Fin 2) K}
    (h : Acts (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) a b false) : g ∈ Nsub := by
  obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two h2 a.det
  exact mem_Nsub_of_acts hg h r hr

theorem coset_even (h2 : ringChar K = 2) {g : GL (Fin 2 ⊕ Fin 2) K}
    (hg : g ∈ isoGrp (StatedQuadPlus 2 K)) : g ∈ Nsub ∨ g * tauGL ∈ Nsub := by
  obtain ⟨a, b, ε, -, h⟩ := acts_of_iso g hg
  cases ε
  · exact Or.inl (mem_Nsub_even h2 hg h)
  · exact Or.inr (mem_Nsub_even h2 ((isoGrp _).mul_mem hg tauGL_mem) (acts_mul_tau h))

/-- Odd characteristic: `ε = false` elements are in `Nsub ∪ Nsub · t_ν`. -/
theorem false_case_odd {ν : K} (hν : ¬ IsSquare ν) {g : GL (Fin 2 ⊕ Fin 2) K}
    (hg : g ∈ isoGrp (StatedQuadPlus 2 K)) {a b : Matrix (Fin 2) (Fin 2) K} (hab : a.det * b.det = 1)
    (h : Acts (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) a b false) :
    g ∈ Nsub ∨ g * (tNu ν (fun h0 => hν (h0 ▸ ⟨0, by simp⟩)))⁻¹ ∈ Nsub := by
  have hν0 : ν ≠ 0 := fun h0 => hν (h0 ▸ ⟨0, by simp⟩)
  have hd : a.det ≠ 0 := left_ne_zero_of_mul_eq_one hab
  obtain ⟨t, ht, h1 | h1⟩ := CFSG.ClassicalInvolution.exists_sq_or_sq_mul_of_ne_zero hν hd
  · exact Or.inl (mem_Nsub_of_acts hg h t (by rw [h1]; ring))
  · right
    have ha_t : IsUnit (!![1, 0; 0, ν] : Matrix (Fin 2) (Fin 2) K).det := by
      simp [Matrix.det_fin_two, hν0]
    have hb_t : IsUnit (!![ν⁻¹, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K).det := by
      simp [Matrix.det_fin_two, hν0]
    have hi := (tNu_acts ν hν0).inv ha_t hb_t
    simp only [Bool.false_eq_true, if_false] at hi
    have hm := h.mul hi
    simp only [Bool.false_eq_true, if_false, Bool.false_xor] at hm
    refine mem_Nsub_of_acts ((isoGrp _).mul_mem hg ((isoGrp _).inv_mem (tNu_mem ν hν0))) hm t ?_
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', h1]
    simp [Matrix.det_fin_two]
    field_simp


theorem coset_odd {ν : K} (hν : ¬ IsSquare ν) {g : GL (Fin 2 ⊕ Fin 2) K}
    (hg : g ∈ isoGrp (StatedQuadPlus 2 K)) :
    g ∈ Nsub ∨ g * (tNu ν (fun h0 => hν (h0 ▸ ⟨0, by simp⟩)))⁻¹ ∈ Nsub ∨ g * tauGL ∈ Nsub ∨
      g * tauGL * (tNu ν (fun h0 => hν (h0 ▸ ⟨0, by simp⟩)))⁻¹ ∈ Nsub := by
  obtain ⟨a, b, ε, hab, h⟩ := acts_of_iso g hg
  cases ε
  · rcases false_case_odd hν hg hab h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · have h' := acts_mul_tau h
    rcases false_case_odd hν ((isoGrp _).mul_mem hg tauGL_mem) hab h' with h1 | h1
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h1))

end CFSG.LeanEval.Ore
