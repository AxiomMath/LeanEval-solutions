module

public import LeanEval.Ore.Lie.PSU.RankGauss.LeviDecomp

/-!
# SU_n rank induction: reindexing

The reindexing isomorphism `Φ` between the concrete and the abstract index types and its compatibility with `adj`, `Jn`, `UI`, `SUI` and `IsCommIn` (`isCommIn_of_Φ`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}

/-- `Fin (k+2) ≃ Unit ⊕ Fin k ⊕ Unit` -/
@[expose] def ixE (k : ℕ) : Fin (k + 2) ≃ Ix k where
  toFun i := if h0 : i.val = 0 then .inl () else
    if hl : i.val = k + 1 then .inr (.inr ()) else .inr (.inl ⟨i.val - 1, by omega⟩)
  invFun := Sum.elim (fun _ => 0) (Sum.elim (fun m => ⟨m.val + 1, by omega⟩) (fun _ => ⟨k + 1, by omega⟩))
  left_inv i := by
    by_cases h0 : i.val = 0
    · simp [h0]; ext; simp [h0]
    · by_cases hl : i.val = k + 1
      · simp [h0, hl]; ext; simp [hl]
      · simp [h0, hl]; ext; simp; omega
  right_inv p := by
    rcases p with ⟨⟩ | m | ⟨⟩
    · simp
    · have := m.isLt; simp; omega
    · simp

/-- reindexing matrices -/
@[expose] def rx (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) K ≃ₐ[K] Matrix (Ix k) (Ix k) K :=
  Matrix.reindexAlgEquiv K K (ixE k)

theorem rx_apply (k : ℕ) (M : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (p q : Ix k) :
    rx k M p q = M ((ixE k).symm p) ((ixE k).symm q) := rfl

/-- the group isomorphism -/
@[expose] def Φ (K : Type) [Field K] (k : ℕ) : GL (Fin (k + 2)) K ≃* GL (Ix k) K :=
  Units.mapEquiv (rx k : Matrix (Fin (k + 2)) (Fin (k + 2)) K ≃ₐ[K] Matrix (Ix k) (Ix k) K).toMulEquiv

theorem coe_Φ (k : ℕ) (A : GL (Fin (k + 2)) K) :
    ((Φ K k A : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) = rx k (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) := rfl

theorem rx_adj (k : ℕ) (M : Matrix (Fin (k + 2)) (Fin (k + 2)) K) :
    rx k (adjN σ M) = adjI σ (rx k M) := by
  ext p q; simp [rx_apply, adjN, adjI]

theorem rx_Jn (k : ℕ) : rx k (Jn (k + 2) : Matrix (Fin (k + 2)) (Fin (k + 2)) K) = JI k := by
  rw [JI_eq]
  ext p q
  rcases p with ⟨⟩ | a | ⟨⟩ <;> rcases q with ⟨⟩ | b | ⟨⟩ <;>
    simp [rx_apply, ixE, Jn, blk3] <;>
    first | omega | (split_ifs <;> first | rfl | (exfalso; omega)) | (have := b.isLt; omega) | (have := a.isLt; omega)

theorem Φ_mem_UI (k : ℕ) (A : GL (Fin (k + 2)) K) : Φ K k A ∈ UI σ k ↔ A ∈ Un σ (k + 2) := by
  show adjI σ (rx k (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K)) * JI k *
    rx k (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) = JI k ↔
    adjN σ (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) * Jn (k + 2) *
      (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) = Jn (k + 2)
  rw [← rx_adj, ← rx_Jn, ← map_mul, ← map_mul]
  exact (rx k).injective.eq_iff

theorem Φ_mem_SUI (k : ℕ) (A : GL (Fin (k + 2)) K) : Φ K k A ∈ SUI σ k ↔ A ∈ SUn σ (k + 2) := by
  have hdet : ((Φ K k A : GL (Ix k) K) : Matrix (Ix k) (Ix k) K).det =
      (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K).det := by
    rw [coe_Φ]; exact Matrix.det_reindex_self _ _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Φ_mem_UI k A).1 h1, by rw [← hdet]; exact h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Φ_mem_UI k A).2 h1, by rw [hdet]; exact h2⟩

theorem isCommIn_of_Φ (k : ℕ) {g : GL (Fin (k + 2)) K}
    (h : SU3.IsCommIn (SUI σ k) (Φ K k g)) : SU3.IsCommIn (SUn σ (k + 2)) g := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  refine ⟨(Φ K k).symm a, (Φ_mem_SUI k _).1 (by simpa using ha), (Φ K k).symm b,
    (Φ_mem_SUI k _).1 (by simpa using hb), ?_⟩
  apply (Φ K k).injective
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
  exact e

end CFSG.LeanEval.Ore.SUn
