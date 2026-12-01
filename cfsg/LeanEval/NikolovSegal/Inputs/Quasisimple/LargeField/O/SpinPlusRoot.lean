module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.SpinPlusMono
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.SpinStabPlus

/-!
# Long-root elements of `Spin⁺` under the standard automorphisms, including the plane
(node `om_lf_spinplus`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.LieType.Universal.Spin CFSG.LieType.Steinberg.SpinFrame CFSG.LieType.Steinberg.SpinPlus
open scoped MatrixGroups
open CFSG.LieType.Steinberg

variable {K : Type} [Field K]

theorem plus_col_last (m : ℕ) (a b : Fin m → Kˣ) (H : GL (Fin 2) K) (r : Fin (m + 1) ⊕ Fin (m + 1))
    (hd : (H : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    ((levGL a b H : GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K)
        (obr_ePlus m r) (obr_ePlus m (.inl (Fin.last m))) =
      if r = .inl (Fin.last m) then (H : Matrix (Fin 2) (Fin 2) K) 0 0 else 0 := by
  rcases r with i | i <;> induction i using Fin.lastCases <;>
    simp [obr_ePlus, levGL_val, Matrix.fromBlocks_apply₁₁, hd]

theorem plus_col_last' (m : ℕ) (a b : Fin m → Kˣ) (H : GL (Fin 2) K) (r : Fin (m + 1) ⊕ Fin (m + 1))
    (hd : (H : Matrix (Fin 2) (Fin 2) K) 0 1 = 0) :
    ((levGL a b H : GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K)
        (obr_ePlus m r) (obr_ePlus m (.inr (Fin.last m))) =
      if r = .inr (Fin.last m) then (H : Matrix (Fin 2) (Fin 2) K) 1 1 else 0 := by
  rcases r with i | i <;> induction i using Fin.lastCases <;>
    simp [obr_ePlus, levGL_val, Matrix.fromBlocks_apply₁₁, hd]

theorem plus_row_last (m : ℕ) (a b : Fin m → Kˣ) (H : GL (Fin 2) K) (q : Fin (m + 1) ⊕ Fin (m + 1))
    (hd : (H : Matrix (Fin 2) (Fin 2) K) 0 1 = 0) :
    ((levGL a b H : GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K)
        (obr_ePlus m (.inl (Fin.last m))) (obr_ePlus m q) =
      if q = .inl (Fin.last m) then (H : Matrix (Fin 2) (Fin 2) K) 0 0 else 0 := by
  rcases q with i | i <;> induction i using Fin.lastCases <;>
    simp [obr_ePlus, levGL_val, Matrix.fromBlocks_apply₁₁, hd]

theorem plus_row_last' (m : ℕ) (a b : Fin m → Kˣ) (H : GL (Fin 2) K) (q : Fin (m + 1) ⊕ Fin (m + 1))
    (hd : (H : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    ((levGL a b H : GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K)
        (obr_ePlus m (.inr (Fin.last m))) (obr_ePlus m q) =
      if q = .inr (Fin.last m) then (H : Matrix (Fin 2) (Fin 2) K) 1 1 else 0 := by
  rcases q with i | i <;> induction i using Fin.lastCases <;>
    simp [obr_ePlus, levGL_val, Matrix.fromBlocks_apply₁₁, hd]

theorem plus_col_last_anti (m : ℕ) (a b : Fin m → Kˣ) (H : GL (Fin 2) K)
    (r : Fin (m + 1) ⊕ Fin (m + 1)) (hd : (H : Matrix (Fin 2) (Fin 2) K) 0 0 = 0) :
    ((levGL a b H : GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K)
        (obr_ePlus m r) (obr_ePlus m (.inl (Fin.last m))) =
      if r = .inr (Fin.last m) then (H : Matrix (Fin 2) (Fin 2) K) 1 0 else 0 := by
  rcases r with i | i <;> induction i using Fin.lastCases <;>
    simp [obr_ePlus, levGL_val, Matrix.fromBlocks_apply₁₁, hd]

theorem plus_col_last_anti' (m : ℕ) (a b : Fin m → Kˣ) (H : GL (Fin 2) K)
    (r : Fin (m + 1) ⊕ Fin (m + 1)) (hd : (H : Matrix (Fin 2) (Fin 2) K) 1 1 = 0) :
    ((levGL a b H : GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K)
        (obr_ePlus m r) (obr_ePlus m (.inr (Fin.last m))) =
      if r = .inl (Fin.last m) then (H : Matrix (Fin 2) (Fin 2) K) 0 1 else 0 := by
  rcases r with i | i <;> induction i using Fin.lastCases <;>
    simp [obr_ePlus, levGL_val, Matrix.fromBlocks_apply₁₁, hd]

theorem plus_row_last_anti (m : ℕ) (a b : Fin m → Kˣ) (H : GL (Fin 2) K)
    (q : Fin (m + 1) ⊕ Fin (m + 1)) (hd : (H : Matrix (Fin 2) (Fin 2) K) 1 1 = 0) :
    ((levGL a b H : GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K)
        (obr_ePlus m (.inr (Fin.last m))) (obr_ePlus m q) =
      if q = .inl (Fin.last m) then (H : Matrix (Fin 2) (Fin 2) K) 1 0 else 0 := by
  rcases q with i | i <;> induction i using Fin.lastCases <;>
    simp [obr_ePlus, levGL_val, Matrix.fromBlocks_apply₁₁, hd]

theorem plus_row_last_anti' (m : ℕ) (a b : Fin m → Kˣ) (H : GL (Fin 2) K)
    (q : Fin (m + 1) ⊕ Fin (m + 1)) (hd : (H : Matrix (Fin 2) (Fin 2) K) 0 0 = 0) :
    ((levGL a b H : GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K)
        (obr_ePlus m (.inl (Fin.last m))) (obr_ePlus m q) =
      if q = .inr (Fin.last m) then (H : Matrix (Fin 2) (Fin 2) K) 0 1 else 0 := by
  rcases q with i | i <;> induction i using Fin.lastCases <;>
    simp [obr_ePlus, levGL_val, Matrix.fromBlocks_apply₁₁, hd]

theorem plus_H_nu (m : ℕ) (σ : K ≃+* K) (a b : Fin m → Kˣ) (H : GL (Fin 2) K) (ν : K)
    (hsim : ∀ w : OI m (Fin 2) → K, Qf (obr_M₀plus K)
      (((levGL a b H : GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K) *ᵥ
        (fun i => σ (w i))) = ν * σ (Qf (obr_M₀plus K) w)) :
    ((H : Matrix (Fin 2) (Fin 2) K) 0 0 + (H : Matrix (Fin 2) (Fin 2) K) 0 1) *
      ((H : Matrix (Fin 2) (Fin 2) K) 1 0 + (H : Matrix (Fin 2) (Fin 2) K) 1 1) = ν := by
  have h := hsim (Pi.single (.inl (.inr 0)) 1 + Pi.single (.inl (.inr 1)) 1)
  have hσ : (fun i => σ ((Pi.single (.inl (.inr 0)) (1 : K) + Pi.single (.inl (.inr 1)) (1 : K) :
      OI m (Fin 2) → K) i)) = Pi.single (.inl (.inr 0)) 1 + Pi.single (.inl (.inr 1)) 1 := by
    funext r; by_cases h0 : r = .inl (.inr 0) <;> by_cases h1 : r = .inl (.inr 1) <;>
      simp [Pi.single_apply, h0, h1]
  rw [hσ, Matrix.mulVec_add, levGL_mulVec_Z, levGL_mulVec_Z] at h
  simpa [Qf, vx, vy, vz, dotProduct, Matrix.mulVec, Fin.sum_univ_two, obr_M₀plus,
    Pi.single_apply] using h

theorem plus_hcolX (m : ℕ) (δ ν : Kˣ) (H : GL (Fin 2) K) (i : Fin (m + 1)) (hi : i.val < m)
    (s : Bool) (r : Fin (m + 1) ⊕ Fin (m + 1)) :
    ((levGL (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H : GL (OI m (Fin 2)) K) :
        Matrix (OI m (Fin 2)) (OI m (Fin 2)) K)
        (obr_ePlus m r) (obr_ePlus m (plusIdx i s)) =
      if r = plusIdx i s then plusLam m δ ν i s else 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin m, i = Fin.castSucc j := ⟨⟨i, hi⟩, rfl⟩
  have := lev_hcol (obr_ePlus m) (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H
    (plusIdx (Fin.castSucc j) true) (plusIdx (Fin.castSucc j) false) j
    (obr_ePlus_inl m j) (obr_ePlus_inr m j) r
  cases s
  · simpa [plusLam] using this.2
  · simpa [plusLam] using this.1

theorem plus_hrowX (m : ℕ) (δ ν : Kˣ) (H : GL (Fin 2) K) (i : Fin (m + 1)) (hi : i.val < m)
    (s : Bool) (q : Fin (m + 1) ⊕ Fin (m + 1)) :
    ((levGL (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H : GL (OI m (Fin 2)) K) :
        Matrix (OI m (Fin 2)) (OI m (Fin 2)) K)
        (obr_ePlus m (plusIdx i s)) (obr_ePlus m q) =
      if q = plusIdx i s then plusLam m δ ν i s else 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin m, i = Fin.castSucc j := ⟨⟨i, hi⟩, rfl⟩
  have := lev_hrow (obr_ePlus m) (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H
    (plusIdx (Fin.castSucc j) true) (plusIdx (Fin.castSucc j) false) j
    (obr_ePlus_inl m j) (obr_ePlus_inr m j) q
  cases s
  · simpa [plusLam] using this.2
  · simpa [plusLam] using this.1

/-- flag flip on the last coordinate -/
@[expose] def plusFl (m : ℕ) (ε : Bool) (i : Fin (m + 1)) (s : Bool) : Bool :=
  if ε = true ∧ i = Fin.last m then !s else s

theorem plusFl_not (m : ℕ) (ε : Bool) (i : Fin (m + 1)) (s : Bool) :
    plusFl m ε i (!s) = !(plusFl m ε i s) := by
  unfold plusFl; split_ifs <;> simp

/-- **Action of the standard automorphism on a long-root element of `Spin⁺`, including the
plane coordinate** (the plane part of the Levi element is monomial). -/
theorem plus_D_root_mono (m : ℕ) (hm : 4 ≤ m) [Finite K] {σ : K ≃+* K} {δ ν : Kˣ}
    {H : GL (Fin 2) K} (h : OHs (obr_M₀plus K) (stdLev (m := m) 1 1 δ ν H) σ)
    (hsim : ∀ w : OI m (Fin 2) → K, Qf (obr_M₀plus K)
      (((stdLev (m := m) 1 1 δ ν H : GL (OI m (Fin 2)) K) :
        Matrix (OI m (Fin 2)) (OI m (Fin 2)) K) *ᵥ (fun i => σ (w i))) =
          (ν : K) * σ (Qf (obr_M₀plus K) w)) :
    ∃ ε : Bool, ∀ (i j : Fin (m + 1)) (hij : i ≠ j) (s t : Bool) (c : K), ∃ c' : K,
      obr_tr (obr_plusUnif m K).symm (omDesc (obr_M₀plus K) h)
        (spinToStatedProj (quadPlus (m + 1) K) (range_spinMatrix_quadPlus (by omega))
          ((plusFrame (m + 1) K (by omega)).longRoot hij s t (Multiplicative.ofAdd c))) =
      spinToStatedProj (quadPlus (m + 1) K) (range_spinMatrix_quadPlus (by omega))
          ((plusFrame (m + 1) K (by omega)).longRoot hij (plusFl m ε i s) (plusFl m ε j t)
            (Multiplicative.ofAdd c')) := by
  rw [stdLev_one_eq] at hsim
  have hmono := plus_H_mono m σ (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H (ν : K) hsim
  have hnu := plus_H_nu m σ (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H (ν : K) hsim
  have hS : ∀ g, spinMatrix (quadPlus (m + 1) K) g ∈ StatedOmega (StatedQuadPlus (m + 1) K) :=
    fun g => spinMatrix_mem_of_range_eq _ (range_spinMatrix_quadPlus (by omega)) g
  have hR : ∀ i j (hij : i ≠ j) s t c, ((spinMatrix (quadPlus (m + 1) K)
      ((plusFrame (m + 1) K (by omega)).longRoot hij s t (Multiplicative.ofAdd c)) :
        GL (Fin (m + 1) ⊕ Fin (m + 1)) K) : Matrix _ _ K) = 1 + c • longMat K plusIdx i j s t :=
    fun i j hij s t c => coe_spinMatrix_longRoot (isCoordFrame_plusFrame (by omega)) hij s t c
  have hlast : ∀ i : Fin (m + 1), ¬ i.val < m → i = Fin.last m := fun i hi =>
    Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
  rcases hmono with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · refine ⟨false, fun i j hij s t c => ?_⟩
    have hν : ∀ i : Fin (m + 1), True → ∀ s : Bool,
        (if i.val < m then plusLam m δ ν i s else (if s then (H : Matrix (Fin 2) (Fin 2) K) 0 0 else
          (H : Matrix (Fin 2) (Fin 2) K) 1 1)) *
        (if i.val < m then plusLam m δ ν i (!s) else (if !s then (H : Matrix (Fin 2) (Fin 2) K) 0 0
          else (H : Matrix (Fin 2) (Fin 2) K) 1 1)) = ν := by
      intro i _ s
      by_cases hi : i.val < m
      · simp only [hi, if_true, plusLam, dif_pos hi]
        cases s
        · simp only [Bool.not_false, Bool.false_eq_true, if_false, if_true]
          exact unit_pair' _ _
        · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
          exact unit_pair _ _
      · simp only [hi, if_false]
        rw [h01, h10] at hnu
        cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false]
          <;> linear_combination hnu
    have key := D_root_mono (spinMatrix (quadPlus (m + 1) K)) (Q₁ := StatedQuadPlus (m + 1) K) hS
      (obr_ePlus m) (obr_M₀plus K) (obr_plusUnif_Q m) h plusIdx
      (fun i j hij s t c => (plusFrame (m +
          1) K (by omega)).longRoot hij s t (Multiplicative.ofAdd c))
      hR (fun i s => if i.val < m then plusLam m δ ν i s else
        (if s then (H : Matrix (Fin 2) (Fin 2) K) 0 0 else (H : Matrix (Fin 2) (Fin 2) K) 1 1))
      (fun _ s => s) (fun _ _ => rfl) (ν : K) ν.ne_zero (fun _ => True) hν
      (fun i _ s r => by
        rw [stdLev_one_eq]
        by_cases hi : i.val < m
        · simp only [hi, if_true]; exact plus_hcolX m δ ν H i hi s r
        · have := hlast i hi
          subst this
          simp only [hi, if_false]
          cases s
          · exact plus_col_last' m _ _ H r h01
          · exact plus_col_last m _ _ H r h10)
      (fun i _ s q => by
        rw [stdLev_one_eq]
        by_cases hi : i.val < m
        · simp only [hi, if_true]; exact plus_hrowX m δ ν H i hi s q
        · have := hlast i hi
          subst this
          simp only [hi, if_false]
          cases s
          · exact plus_row_last' m _ _ H q h10
          · exact plus_row_last m _ _ H q h01) i j trivial trivial hij s t c
    obtain ⟨c', hc'⟩ := key
    refine ⟨c', ?_⟩
    rw [spinToStatedProj_apply, spinToStatedProj_apply, obr_plusUnif_eq]
    simpa [plusFl] using hc'
  · refine ⟨true, fun i j hij s t c => ?_⟩
    have hν : ∀ i : Fin (m + 1), True → ∀ s : Bool,
        (if i.val < m then plusLam m δ ν i s else (if s then (H : Matrix (Fin 2) (Fin 2) K) 1 0 else
          (H : Matrix (Fin 2) (Fin 2) K) 0 1)) *
        (if i.val < m then plusLam m δ ν i (!s) else (if !s then (H : Matrix (Fin 2) (Fin 2) K) 1 0
          else (H : Matrix (Fin 2) (Fin 2) K) 0 1)) = ν := by
      intro i _ s
      by_cases hi : i.val < m
      · simp only [hi, if_true, plusLam, dif_pos hi]
        cases s
        · simp only [Bool.not_false, Bool.false_eq_true, if_false, if_true]
          exact unit_pair' _ _
        · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
          exact unit_pair _ _
      · simp only [hi, if_false]
        rw [h00, h11] at hnu
        cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false]
          <;> linear_combination hnu
    have key := D_root_mono (spinMatrix (quadPlus (m + 1) K)) (Q₁ := StatedQuadPlus (m + 1) K) hS
      (obr_ePlus m) (obr_M₀plus K) (obr_plusUnif_Q m) h plusIdx
      (fun i j hij s t c => (plusFrame (m +
          1) K (by omega)).longRoot hij s t (Multiplicative.ofAdd c))
      hR (fun i s => if i.val < m then plusLam m δ ν i s else
        (if s then (H : Matrix (Fin 2) (Fin 2) K) 1 0 else (H : Matrix (Fin 2) (Fin 2) K) 0 1))
      (plusFl m true) (plusFl_not m true) (ν : K) ν.ne_zero (fun _ => True) hν
      (fun i _ s r => by
        rw [stdLev_one_eq]
        by_cases hi : i.val < m
        · have hne : i ≠ Fin.last m := fun e => by rw [e] at hi; simp at hi
          simp only [hi, if_true, plusFl, hne, and_false, if_false]
          exact plus_hcolX m δ ν H i hi s r
        · have := hlast i hi
          subst this
          simp only [hi, if_false, plusFl, and_self, if_true]
          cases s
          · exact plus_col_last_anti' m _ _ H r h11
          · exact plus_col_last_anti m _ _ H r h00)
      (fun i _ s q => by
        rw [stdLev_one_eq]
        by_cases hi : i.val < m
        · have hne : i ≠ Fin.last m := fun e => by rw [e] at hi; simp at hi
          simp only [hi, if_true, plusFl, hne, and_false, if_false]
          exact plus_hrowX m δ ν H i hi s q
        · have := hlast i hi
          subst this
          simp only [hi, if_false, plusFl, and_self, if_true]
          cases s
          · exact plus_row_last_anti' m _ _ H q h00
          · exact plus_row_last_anti m _ _ H q h11) i j trivial trivial hij s t c
    obtain ⟨c', hc'⟩ := key
    refine ⟨c', ?_⟩
    rw [spinToStatedProj_apply, spinToStatedProj_apply, obr_plusUnif_eq]
    exact hc'

/-- **Long-root `SL₂`'s of `Spin⁺` under all automorphisms (including the plane coordinate):**
the corrected automorphism maps the block `f_{i,j,s,t}` into the block with flags flipped at the
last coordinate iff `ε`. -/
theorem spinStab_plus_mono (m : ℕ) (hm : 4 ≤ m) [Finite K] (hK4 : 4 ≤ Nat.card K)
    (β : MulAut (spinGroup (quadPlus (m + 1) K))) :
    ∃ (c : spinGroup (quadPlus (m + 1) K)) (ε : Bool), ∀ (i j : Fin (m + 1)) (hij : i ≠ j)
      (s t : Bool), ∀ x ∈ ((plusFrame (m + 1) K (by omega)).longSL2 hij s t).range,
        (β * MulAut.conj c) x ∈
          ((plusFrame (m + 1) K (by omega)).longSL2 hij (plusFl m ε i s) (plusFl m ε j t)).range :=
              by
  classical
  obtain ⟨g, σ, δ, ν, H, h, hs, hx⟩ := spin_aut_std_plus_sim m hm β
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadPlus (K := K) (n := m + 1) (by omega)
  haveI : NeZero (m + 1) := ⟨by omega⟩
  haveI : Finite (spinGroup (quadPlus (m + 1) K)) :=
    finite_spinGroup_of_ker _ coe_ker_spinMatrix_quadPlus
  set π := spinToStatedProj (quadPlus (m + 1) K) (range_spinMatrix_quadPlus (by omega)) with hπ
  set D := obr_tr (obr_plusUnif m K).symm (omDesc (obr_M₀plus K) h) with hD
  obtain ⟨c, hc⟩ := hqs (D.symm g⁻¹)
  obtain ⟨ε, hε⟩ := plus_D_root_mono m hm h hs
  refine ⟨c, ε, fun i j hij s t => ?_⟩
  have hφ : ∀ x, π ((β * MulAut.conj c) x) = D (π x) := by
    intro x
    rw [MulAut.mul_apply, MulAut.conj_apply, hx, MulAut.mul_apply, MulAut.conj_apply]
    simp only [map_mul, map_inv, hc, MulEquiv.apply_symm_apply]
    group
  have hperf := CFSG.ClassicalInvolution.sl2_isPerfect hK4
  exact map_range_le_of_roots π hqk.le D (β * MulAut.conj c) hφ _ _ hperf
    (fun c' => by
      obtain ⟨c'', hc''⟩ := hε i j hij s t c'
      exact ⟨_, ⟨upperSL2 c'', rfl⟩, by
        rw [HypFrame.longSL2_upperSL2, HypFrame.longSL2_upperSL2]; exact hc''⟩)
    (fun c' => by
      obtain ⟨c'', hc''⟩ := hε j i hij.symm (!t) (!s) c'
      refine ⟨_, ⟨lowerSL2 c'', rfl⟩, ?_⟩
      rw [HypFrame.longSL2_lowerSL2, HypFrame.longSL2_lowerSL2, ← plusFl_not, ← plusFl_not]
      exact hc'')

end NikolovSegal.Quasisimple.LargeField.O
