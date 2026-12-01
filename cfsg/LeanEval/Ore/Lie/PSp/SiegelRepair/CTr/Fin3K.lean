module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Fin3

/-!
# `CTrans` at `n = 3`: the finite table over an arbitrary field with 2 or 3 elements
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

lemma eps_cases (p : ℕ) (hp : p = 2 ∨ p = 3) : ∀ e : ZMod p, e ≠ 0 → e = 1 ∨ e = -1 := by
  rcases hp with rfl | rfl <;> decide

/-- generic transfer: `H` is the table statement for `ZMod p` -/
theorem fin3_gen (p : ℕ) [Fact p.Prime] (hp : p = 2 ∨ p = 3) {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = p)
    (H : ∀ c0 c1 c2 c3 c4 c5 : ZMod p, ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c4 = 0 ∧ c5 = 0) →
      ∃ y0 y1 y2 z0 z1 z2 κ κ' ε : ZMod p, goodP p c0 c1 c2 c3 c4 c5 y0 y1 y2 z0 z1 z2 κ κ' ε = true)
    (C : Matrix (Fin 3) (Fin 3) K) (hCs : Cᵀ = C)
    (hne : ¬ (C 0 0 = 0 ∧ C 0 1 = 0 ∧ C 0 2 = 0 ∧ C 1 2 = 0 ∧ C 2 2 = 0)) :
    ∃ (B0 : Matrix (Fin 3) (Fin 3) K) (ε : K), B0ᵀ = B0 ∧ (ε = 1 ∨ ε = -1) ∧
      (ε • ((1 + B0 * C) * (1 + Eu 0 1))).det = 1 ∧
      SiegelServable 3 K (ε • ((1 + B0 * C) * (1 + Eu 0 1))) := by
  have : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card (ZMod p) = Fintype.card K := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hK]
  let f : ZMod p ≃+* K := FiniteField.ringEquivOfCardEq hcard
  let Cz : Matrix (Fin 3) (Fin 3) (ZMod p) := C.map f.symm
  have hCz : Czᵀ = Cz := by
    simp only [Cz]; rw [← Matrix.transpose_map, hCs]
  have hCf : Cz.map f = C := by
    ext i j; simp [Cz]
  have hne' : ¬ (Cz 0 0 = 0 ∧ Cz 0 1 = 0 ∧ Cz 0 2 = 0 ∧ Cz 1 2 = 0 ∧ Cz 2 2 = 0) := by
    intro ⟨h0, h1, h2, h3, h4⟩
    apply hne
    simp only [Cz, Matrix.map_apply, map_eq_zero_iff _ f.symm.injective] at h0 h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simpa [Cz] using ‹_›
  obtain ⟨y0, y1, y2, z0, z1, z2, κ, κ', ε, hg⟩ :=
    H (Cz 0 0) (Cz 0 1) (Cz 0 2) (Cz 1 1) (Cz 1 2) (Cz 2 2) hne'
  obtain ⟨hdet, hns, hm1, hm3⟩ := goodP_spec p _ _ _ _ _ _ y0 y1 y2 z0 z1 z2 κ κ' ε hg
  have hsym : symC (Cz 0 0) (Cz 0 1) (Cz 0 2) (Cz 1 1) (Cz 1 2) (Cz 2 2) = Cz := by
    have h01 : Cz 1 0 = Cz 0 1 := by simpa using congrFun₂ hCz 0 1
    have h02 : Cz 2 0 = Cz 0 2 := by simpa using congrFun₂ hCz 0 2
    have h12 : Cz 2 1 = Cz 1 2 := by simpa using congrFun₂ hCz 1 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [symC, h01, h02, h12]
  set Bz : Matrix (Fin 3) (Fin 3) (ZMod p) :=
    κ • vecMulVec ![y0, y1, y2] ![y0, y1, y2] + κ' • vecMulVec ![z0, z1, z2] ![z0, z1, z2] with hBz
  set Mz : Matrix (Fin 3) (Fin 3) (ZMod p) := (1 + Bz * Cz) * (1 + Eu 0 1) with hMz
  have hPm : Matrix.of (Pm p (Cz 0 0) (Cz 0 1) (Cz 0 2) (Cz 1 1) (Cz 1 2) (Cz 2 2) y0 y1 y2 z0 z1 z2 κ κ' ε)
      = ε • Mz := by
    unfold Pm
    rw [hsym]
    exact Pm_eq Cz hCz ![y0, y1, y2] ![z0, z1, z2] κ κ' ε
  rw [hPm] at hdet hns hm1 hm3
  have hε0 : ε ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hdet; simp at hdet
  have hεc := eps_cases p hp ε hε0
  let F := f.toRingHom.mapMatrix (m := Fin 3)
  have hB0s : (Bz.map f)ᵀ = Bz.map f := by
    rw [← Matrix.transpose_map]
    congr 1
    rw [hBz, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec]
  have hFEu : F (Eu 0 1 : Matrix (Fin 3) (Fin 3) (ZMod p)) = Eu 0 1 := by
    ext a b; simp [F, Eu_apply]
  have hKexpr : f ε • ((1 + Bz.map f * C) * (1 + Eu 0 1)) = (ε • Mz).map f := by
    have e1 : (ε • Mz).map f = f ε • Mz.map f := Matrix.map_smul' f ε Mz (map_mul f)
    have e2 : Mz.map f = F Mz := rfl
    have e3 : F Mz = (1 + F Bz * F Cz) * (1 + F (Eu 0 1)) := by
      rw [hMz]; simp only [map_mul, map_add, map_one]
    have e4 : F Cz = C := hCf
    rw [e1, e2, e3, e4, hFEu]
    rfl
  refine ⟨Bz.map f, f ε, hB0s, ?_, ?_, ?_⟩
  · rcases hεc with h | h
    · left; rw [h, map_one]
    · right; rw [h, map_neg, map_one]
  · rw [hKexpr]
    have : ((ε • Mz).map f).det = f (ε • Mz).det := (RingHom.map_det f.toRingHom (ε • Mz)).symm
    rw [this, hdet, map_one]
  · rw [hKexpr]
    have hsubm : (ε • Mz).map f - 1 = (ε • Mz - 1).map f := by
      ext a b; simp [Matrix.one_apply]
    have haddm : (ε • Mz).map f + 1 = (ε • Mz + 1).map f := by
      ext a b; simp [Matrix.one_apply]
    have hinj : Function.Injective f := f.injective
    refine servable_of_witness ?_ ?_ ?_
    · rcases hns with ⟨i, j, hij, h⟩ | ⟨i, j, h⟩
      · exact Or.inl ⟨i, j, hij, by simpa using h⟩
      · exact Or.inr ⟨i, j, fun h' => h (hinj (by simpa using h'))⟩
    · obtain ⟨i, j, k, l, h⟩ := hm1
      refine ⟨i, j, k, l, ?_⟩
      rw [hsubm]
      simp only [Matrix.map_apply]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact fun h' => h (hinj (by simpa using h'))
    · intro hc
      obtain ⟨i, j, k, l, h⟩ := hm3 (by rw [← hK]; exact hc)
      refine ⟨i, j, k, l, ?_⟩
      rw [haddm]
      simp only [Matrix.map_apply]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact fun h' => h (hinj (by simpa using h'))

theorem fin3_K {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2 ∨ Nat.card K = 3)
    (C : Matrix (Fin 3) (Fin 3) K) (hCs : Cᵀ = C)
    (hne : ¬ (C 0 0 = 0 ∧ C 0 1 = 0 ∧ C 0 2 = 0 ∧ C 1 2 = 0 ∧ C 2 2 = 0)) :
    ∃ (B0 : Matrix (Fin 3) (Fin 3) K) (ε : K), B0ᵀ = B0 ∧ (ε = 1 ∨ ε = -1) ∧
      (ε • ((1 + B0 * C) * (1 + Eu 0 1))).det = 1 ∧
      SiegelServable 3 K (ε • ((1 + B0 * C) * (1 + Eu 0 1))) := by
  rcases hK with hK | hK
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine fin3_gen 2 (Or.inl rfl) hK ?_ C hCs hne
    intro c0 c1 c2 c3 c4 c5 h
    have := dec2 c0 c1 c2 c3 c4 c5 h
    unfold goodC at this
    exact ⟨_, _, _, _, _, _, _, _, _, this⟩
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine fin3_gen 3 (Or.inr rfl) hK ?_ C hCs hne
    intro c0 c1 c2 c3 c4 c5 h
    have := dec3 c0 c1 c2 c3 c4 c5 h
    unfold goodC at this
    exact ⟨_, _, _, _, _, _, _, _, _, this⟩

end CFSG.LeanEval.Ore
