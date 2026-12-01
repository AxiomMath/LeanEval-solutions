module

public import LeanEval.Ore.Lie.PSU.Small.Cell29

/-!
# Block LDU in `SU_{m+1+m}(σ)` (odd `n`): main theorem
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem levi_data (hσ : ∀ x, σ (σ x) = x) (S D : Matrix (Fin m) (Fin m) K) (hD : IsUnit D)
    (F3 : adjM σ S * Jm K m * D = Jm K m) :
    ∃ l : GL (Fin m) K, (l : Matrix (Fin m) (Fin m) K) = S ∧
      D = Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m := by
  have j := Jm_mul_Jm (K := K) m
  have hDi := (Matrix.isUnit_iff_isUnit_det D).1 hD
  set Di := D⁻¹ with hDi_def
  have h1 : D * Di = 1 := Matrix.mul_nonsing_inv _ hDi
  have h2 : Di * D = 1 := Matrix.nonsing_inv_mul _ hDi
  have h := congrArg (adjM σ) F3
  rw [adjM_mul, adjM_mul, adjM_adjM hσ, adjM_Jm] at h
  have hSu : IsUnit S := by
    have : (Jm K m * adjM σ D * Jm K m) * S = 1 := by
      calc (Jm K m * adjM σ D * Jm K m) * S = Jm K m * (adjM σ D * Jm K m * S) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_assoc, h, j]
    exact unitOf S _ (mul_eq_one_comm.1 this) this
  set l : GL (Fin m) K := hSu.unit with hl
  have hlS : (l : Matrix (Fin m) (Fin m) K) = S := IsUnit.unit_spec hSu
  refine ⟨l, hlS, ?_⟩
  have hSinv : S * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    have := Units.mul_inv l
    rwa [hlS] at this
  have h3 : adjM σ S * Jm K m = Jm K m * Di := by
    have := congrArg (fun M => M * Di) F3
    simp only [Matrix.mul_assoc, h1, Matrix.mul_one] at this
    exact this
  have F5 : Di = Jm K m * adjM σ S * Jm K m := by
    calc Di = (Jm K m * Jm K m) * Di := by rw [j, Matrix.one_mul]
      _ = Jm K m * (Jm K m * Di) := Matrix.mul_assoc _ _ _
      _ = Jm K m * (adjM σ S * Jm K m) := by rw [h3]
      _ = Jm K m * adjM σ S * Jm K m := (Matrix.mul_assoc _ _ _).symm
  have e1 : (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Di = 1 := by
    rw [F5]
    calc _ = Jm K m * (adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * adjM σ S) *
          Jm K m := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]
      _ = 1 := by rw [← adjM_mul, hSinv, adjM_one, Matrix.mul_one, j]
  calc D = ((Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Di) * D := by
        rw [e1, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

theorem ldu_odd (hσ : ∀ x, σ (σ x) = x) (g : GL (Fin (m + 1 + m)) K) (hg : g ∈ SUn σ (m + 1 + m))
    (hD : IsUnit (toBlocks₂₂ (rrO K m g.val))) :
    ∃ x ∈ radUO σ m, ∃ z ∈ radVO σ m, ∃ (l : GL (Fin m) K) (d : Kˣ), (d : K) * σ d = 1 ∧
      g = x * levEltO σ m l d * z ∧
      (l : Matrix (Fin m) (Fin m) K).det * d = σ (l : Matrix (Fin m) (Fin m) K).det := by
  obtain ⟨A, Bp, C, D, hgb⟩ : ∃ A Bp C D, rrO K m g.val = fromBlocks A Bp C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hg' := (memO_Un_iff g).1 hg.1
  rw [hgb] at hg' hD
  simp only [toBlocks_fromBlocks₂₂] at hD
  have j := Jm_mul_Jm (K := K) m
  obtain ⟨v, Z, hC, hZ⟩ := odd_row hσ (Jm K m) (adjM_Jm m) j A Bp C D hD hg'
  set w : Matrix (Fin m) (Fin 1) K := -(Jm K m * adjM σ v) with hw
  set Y : Matrix (Fin m) (Fin m ⊕ Fin 1) K := Yo Z w with hY
  obtain ⟨hz1, hz2⟩ := z_mul_inv (Uo v) (Uo (-v)) Y (Uo_inv v).1 (Uo_inv v).2
  let z : GL (Fin (m + 1 + m)) K := glOfBlkO m (fromBlocks (Uo v) 0 Y 1)
    (fromBlocks (Uo (-v)) 0 (-(Y * Uo (-v))) 1) hz1 hz2
  have hzrr : rrO K m z.val = fromBlocks (Uo v) 0 Y 1 := rrO_glOfBlkO _ _ _ _
  have hzirr : rrO K m (z⁻¹).val = fromBlocks (Uo (-v)) 0 (-(Y * Uo (-v))) 1 :=
    rrO_inv z _ hzrr _ hz1
  have hzUn : z ∈ Un σ (m + 1 + m) := by
    rw [memO_Un_iff, hzrr]
    exact z_unitary hσ _ _ _ _ (Uo_X _ _) (Uo_Q hσ _ (adjM_Jm m) j v Z hZ)
  have hzV : z ∈ radVO σ m := ⟨hzUn, v, Z, w, by rw [hzrr]; rfl⟩
  set Ui : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K := Uo (-v) with hUi
  set A' : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K := A * Ui + Bp * (-(Y * Ui)) with hA'
  have hhrr : rrO K m (g * z⁻¹).val = fromBlocks A' Bp 0 D := by
    rw [Units.val_mul, map_mul, hgb, hzirr]
    simp only [fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.mul_one, zero_add]
    congr 1
    · rw [hC, Matrix.mul_assoc]; simp
  have hhUn : g * z⁻¹ ∈ Un σ (m + 1 + m) :=
    (Un σ _).mul_mem hg.1 ((Un σ _).inv_mem hzUn)
  have hh := (memO_Un_iff _).1 hhUn
  rw [hhrr] at hh
  obtain ⟨A11, a12, d0, hA'eq, hd0, hA11⟩ := upper_unitary hσ (Jm K m) (adjM_Jm m) A' Bp D hh
  obtain ⟨l, hlA, hDl⟩ := levi_data hσ A11 D hD hA11
  have hd0ne : d0 ≠ 0 := left_ne_zero_of_mul_eq_one hd0
  set d : Kˣ := Units.mk0 d0 hd0ne with hdd
  have hdd' : (d : K) * σ d = 1 := hd0
  set lev : GL (Fin (m + 1 + m)) K := levEltO σ m l d with hlev
  have hlevUn : lev ∈ Un σ (m + 1 + m) := levEltO_mem_Un hσ l d hdd'
  set x : GL (Fin (m + 1 + m)) K := g * z⁻¹ * lev⁻¹ with hx
  have hxUn : x ∈ Un σ (m + 1 + m) := (Un σ _).mul_mem hhUn ((Un σ _).inv_mem hlevUn)
  have hlevinv : rrO K m (lev⁻¹).val = levBlkOInv σ m l d :=
    rrO_inv lev _ (rrO_levEltO l d) _ (levBlkO_mul l d).1
  have hxrr : rrO K m x.val = fromBlocks (fromBlocks 1 (a12 * sc ((d⁻¹ : Kˣ) : K)) 0 1)
      (Bp * (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m)) 0 1 := by
    rw [hx, Units.val_mul, map_mul, hhrr, hlevinv, hA'eq, levBlkOInv, lamBlk]
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, sc_mul]
    have e1 : A11 * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
      rw [← hlA]; exact Units.mul_inv l
    have e2 : sc (d0 * ((d⁻¹ : Kˣ) : K)) = 1 := by
      have : d0 * ((d⁻¹ : Kˣ) : K) = 1 := Units.mul_inv d
      rw [this]; exact sc_one
    have e3 : D * (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m) = 1 := by
      have a1 : adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          adjM σ (l : Matrix (Fin m) (Fin m) K) = 1 := by
        rw [← adjM_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, adjM_one]
      rw [hDl]
      calc _ = Jm K m * (adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
            adjM σ (l : Matrix (Fin m) (Fin m) K)) * Jm K m := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]
        _ = 1 := by rw [a1, Matrix.mul_one, j]
    rw [e1, e2, e3]
  have hxU : x ∈ radUO σ m := ⟨hxUn, _, _, hxrr⟩
  have hgeq : g = x * lev * z := by rw [hx]; group
  have hlevSU : lev ∈ SUn σ (m + 1 + m) := by
    have : lev = x⁻¹ * g * z⁻¹ := by rw [hgeq]; group
    rw [this]
    exact (SUn σ _).mul_mem ((SUn σ _).mul_mem ((SUn σ _).inv_mem (radUO_le_SUn hxU)) hg)
      ((SUn σ _).inv_mem (radVO_le_SUn hzV))
  exact ⟨x, hxU, z, hzV, l, d, hdd', hgeq, (levEltO_mem_SUn_iff hσ l d hdd').1 hlevSU⟩

end CFSG.LeanEval.Ore.SUn.Cell
