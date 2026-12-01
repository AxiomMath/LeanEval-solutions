module

public import LeanEval.Ore.Lie.PSL.SmallField.RegConj

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

variable {R S : Type*} [Field R] [Field S] {n : ℕ}

theorem isRegUnip_map (f : R ≃+* S) {B : Matrix (Fin n) (Fin n) R}
    (h : CFSG.LeanEval.Ore.IsRegUnip B) : CFSG.LeanEval.Ore.IsRegUnip (B.map f) := by
  obtain ⟨h1, h2⟩ := h
  have e : ∀ k, (B.map f - 1) ^ k = ((B - 1) ^ k).map f := by
    intro k
    have : B.map f - 1 = (B - 1).map f := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.sub_apply, Matrix.one_apply, hij]
    rw [this]
    exact ((f.toRingHom.mapMatrix).map_pow (B - 1) k).symm
  refine ⟨?_, ?_⟩
  · rw [e]
    intro h
    apply h1
    ext i j
    have := congrFun (congrFun h i) j
    simpa using this
  · rw [e, h2]; ext i j; simp

theorem rfact_map (f : R ≃+* S) {A : Matrix (Fin n) (Fin n) R} {c0 r0 : Fin n → R}
    (h : RFact A c0 r0) : RFact (A.map f) (f ∘ c0) (f ∘ r0) := by
  obtain ⟨B, E, hB, hE, hAB, hc, hr⟩ := h
  have hsub : ∀ M : Matrix (Fin n) (Fin n) R, M.map f - 1 = (M - 1).map f := by
    intro M; ext i j; by_cases hij : i = j <;> simp [Matrix.sub_apply, Matrix.one_apply, hij]
  have hpow : ∀ (M : Matrix (Fin n) (Fin n) R) (k : ℕ), (M.map f) ^ k = (M ^ k).map f := by
    intro M k; exact ((f.toRingHom.mapMatrix).map_pow M k).symm
  refine ⟨B.map f, E.map f, isRegUnip_map f hB, isRegUnip_map f hE, ?_, ?_, ?_⟩
  · rw [hAB]; exact Matrix.map_mul (f := f.toRingHom)
  · rw [hsub, hpow]
    intro hz
    apply hc
    funext i
    have := congrFun hz i
    have h2 : ((((B - 1) ^ (n - 1)).map f) *ᵥ (f ∘ c0)) i = f ((((B - 1) ^ (n - 1)) *ᵥ c0) i) := by
      simp [mulVec, dotProduct, map_sum]
    rw [h2] at this
    simpa using this
  · rw [hsub, hpow]
    intro hz
    apply hr
    funext j
    have := congrFun hz j
    have h2 : ((f ∘ r0) ᵥ* (((E - 1) ^ (n - 1)).map f)) j = f ((r0 ᵥ* ((E - 1) ^ (n - 1))) j) := by
      simp [vecMul, dotProduct, map_sum]
    rw [h2] at this
    simpa using this

end CFSG.LeanEval.Ore.F2
