module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitVec

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

universe u

variable {K : Type u} [Field K]

/-- the conclusion of `split_vec` -/
@[expose] def SpecP {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (c0 r0 : Fin (k + 2) → K) :
    Prop :=
  ∃ u l : Fin (k + 2) → K, l ⬝ᵥ u = 1 ∧ r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ c0 = 1 ∧
      (A - 1) *ᵥ u ≠ 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ u) = 0 ∧
      (∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0) ∧
      ((∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧ dlt A u l x1 ≠ 0 ∧ dlt A u l x2 ≠ 0 ∧
        dlt A u l x1 ≠ dlt A u l x2) ∨ (k = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dlt A u l x = 0))

theorem SpecP_conj {k : ℕ} {A : Matrix (Fin (k + 2)) (Fin (k + 2)) K}
    {c0 r0 : Fin (k + 2) → K} (T Ti : Matrix (Fin (k + 2)) (Fin (k + 2)) K)
    (h1 : T * Ti = 1) (h2 : Ti * T = 1)
    (h : SpecP (T * A * Ti) (T *ᵥ c0) (r0 ᵥ* Ti)) : SpecP A c0 r0 := by
  obtain ⟨u', l', hlu, hru, hlc, hMu, hlMu, ⟨x, hx1, hx2⟩, hrank⟩ := h
  have hM : T * A * Ti - 1 = T * (A - 1) * Ti := by
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_one, h1]
  have hMv : ∀ y, (A - 1) *ᵥ (Ti *ᵥ y) = Ti *ᵥ ((T * A * Ti - 1) *ᵥ y) := by
    intro y
    have e : Ti * (T * (A - 1) * Ti) = (A - 1) * Ti := by
      calc Ti * (T * (A - 1) * Ti) = (Ti * T) * (A - 1) * Ti := by simp only [mul_assoc]
        _ = (A - 1) * Ti := by rw [h2, one_mul]
    calc (A - 1) *ᵥ (Ti *ᵥ y) = ((A - 1) * Ti) *ᵥ y := Matrix.mulVec_mulVec _ _ _
      _ = (Ti * (T * (A - 1) * Ti)) *ᵥ y := by rw [e]
      _ = Ti *ᵥ ((T * (A - 1) * Ti) *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Ti *ᵥ ((T * A * Ti - 1) *ᵥ y) := by rw [hM]
  have hTT : ∀ z, T *ᵥ (Ti *ᵥ z) = z := by
    intro z; rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have hTiT : ∀ z, Ti *ᵥ (T *ᵥ z) = z := by
    intro z; rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have hTi0 : ∀ y, Ti *ᵥ y = 0 → y = 0 := by
    intro y hy
    have := congrArg (fun z => T *ᵥ z) hy
    simpa [hTT] using this
  have hdot : ∀ (v w : Fin (k + 2) → K), (v ᵥ* T) ⬝ᵥ w = v ⬝ᵥ (T *ᵥ w) := by
    intro v w; rw [Matrix.dotProduct_mulVec]
  have hdot2 : ∀ (v w : Fin (k + 2) → K), v ⬝ᵥ (Ti *ᵥ w) = (v ᵥ* Ti) ⬝ᵥ w := by
    intro v w; rw [Matrix.dotProduct_mulVec]
  have hdlt : ∀ y, dlt A (Ti *ᵥ u') (l' ᵥ* T) (Ti *ᵥ y) = Ti *ᵥ dlt (T * A * Ti) u' l' y := by
    intro y
    simp only [dlt]
    rw [hMv y, hMv u', hdot, hTT, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add]
  have hl : ∀ y, (l' ᵥ* T) ⬝ᵥ (Ti *ᵥ y) = l' ⬝ᵥ y := by
    intro y; rw [hdot, hTT]
  refine ⟨Ti *ᵥ u', l' ᵥ* T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl]; exact hlu
  · rw [hdot2]; exact hru
  · rw [hdot]; exact hlc
  · rw [hMv]; intro h; exact hMu (hTi0 _ h)
  · rw [hMv, hl]; exact hlMu
  · refine ⟨Ti *ᵥ x, ?_, ?_⟩
    · rw [hl]; exact hx1
    · rw [hMv, hl]; exact hx2
  · rcases hrank with ⟨x1, x2, h1', h2', h3, h4, h5⟩ | ⟨hk, hall⟩
    · refine Or.inl ⟨Ti *ᵥ x1, Ti *ᵥ x2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hl]; exact h1'
      · rw [hl]; exact h2'
      · rw [hdlt]; intro h; exact h3 (hTi0 _ h)
      · rw [hdlt]; intro h; exact h4 (hTi0 _ h)
      · rw [hdlt, hdlt]; intro h
        apply h5
        have := congrArg (fun z => T *ᵥ z) h
        simpa [hTT] using this
    · refine Or.inr ⟨hk, fun x hx => ?_⟩
      have h3 : l' ⬝ᵥ (T *ᵥ x) = 0 := by rw [← hdot]; exact hx
      have := hdlt (T *ᵥ x)
      rw [hTiT] at this
      rw [this, hall _ h3, Matrix.mulVec_zero]


theorem SpecP_map {G : Type*} [Field G] (e : K ≃+* G) {k : ℕ}
    {A : Matrix (Fin (k + 2)) (Fin (k + 2)) K} {c0 r0 : Fin (k + 2) → K}
    (h : SpecP A c0 r0) : SpecP (A.map e) (e ∘ c0) (e ∘ r0) := by
  obtain ⟨u, l, hlu, hru, hlc, hMu, hlMu, ⟨x, hx1, hx2⟩, hrank⟩ := h
  have hmv : ∀ (B : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (v : Fin (k + 2) → K),
      (B.map e) *ᵥ (e ∘ v) = e ∘ (B *ᵥ v) := by
    intro B v; ext i
    exact (RingHom.map_mulVec e.toRingHom B v i).symm
  have hd : ∀ (v w : Fin (k + 2) → K), (e ∘ v) ⬝ᵥ (e ∘ w) = e (v ⬝ᵥ w) := by
    intro v w; exact (RingHom.map_dotProduct e.toRingHom v w).symm
  have hsub : (A.map e) - 1 = (A - 1).map e := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.sub_apply, Matrix.one_apply, hij]
  have hinj : ∀ v : Fin (k + 2) → K, e ∘ v = 0 → v = 0 := by
    intro v hv; ext i; exact e.injective (by simpa using congrFun hv i)
  have hinj2 : ∀ v w : Fin (k + 2) → K, e ∘ v = e ∘ w → v = w := by
    intro v w hv; ext i; exact e.injective (by simpa using congrFun hv i)
  have hdl : ∀ y, dlt (A.map e) (e ∘ u) (e ∘ l) (e ∘ y) = e ∘ dlt A u l y := by
    intro y
    simp only [dlt]
    rw [hsub, hmv, hmv, hd]
    ext i
    simp
  refine ⟨e ∘ u, e ∘ l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd, hlu, map_one]
  · rw [hd, hru, map_one]
  · rw [hd, hlc, map_one]
  · rw [hsub, hmv]; intro h0; exact hMu (hinj _ h0)
  · rw [hsub, hmv, hd, hlMu, map_zero]
  · refine ⟨e ∘ x, ?_, ?_⟩
    · rw [hd, hx1, map_zero]
    · rw [hsub, hmv, hd]; intro h0; exact hx2 (e.injective (by rw [h0, map_zero]))
  · rcases hrank with ⟨x1, x2, h1, h2, h3, h4, h5⟩ | ⟨hk, hall⟩
    · refine Or.inl ⟨e ∘ x1, e ∘ x2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hd, h1, map_zero]
      · rw [hd, h2, map_zero]
      · rw [hdl]; intro h0; exact h3 (hinj _ h0)
      · rw [hdl]; intro h0; exact h4 (hinj _ h0)
      · rw [hdl, hdl]; intro h0; exact h5 (hinj2 _ _ h0)
    · refine Or.inr ⟨hk, fun y hy => ?_⟩
      have hy' : y = e ∘ (e.symm ∘ y) := by ext i; simp
      have h3 : l ⬝ᵥ (e.symm ∘ y) = 0 := by
        apply e.injective
        rw [map_zero, ← hd]
        rw [hy'] at hy
        simpa using hy
      rw [hy', hdl, hall _ h3]
      ext i; simp

end CFSG.LeanEval.Ore.F2
