module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabGen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabLev
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabOdd

/-!
# Stability of the long-root `SL₂`'s of `Spin⁺_{2n}` under all automorphisms (node `om_lf_spinstab`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.LieType.Universal.Spin CFSG.LieType.Steinberg.SpinFrame CFSG.LieType.Steinberg.SpinPlus
open scoped MatrixGroups
open CFSG.LieType.Steinberg

variable {K : Type} [Field K]

theorem obr_plusUnif_Q (m : ℕ) :
    ∀ v : OI m (Fin 2) → K,
      Qf (obr_M₀plus K) v = StatedQuadPlus (m + 1) K (fun i => v (obr_ePlus m i)) := by
  intro v
  simp only [Qf, StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, vx, vy, vz, obr_M₀plus,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_castSucc]
  simp [obr_ePlus]

theorem obr_plusUnif_eq (m : ℕ) :
    obr_plusUnif m K = uU (obr_ePlus m) (obr_M₀plus K) (obr_plusUnif_Q m) := rfl

theorem obr_ePlus_inl (m : ℕ) (j : Fin m) : obr_ePlus m (.inl (Fin.castSucc j)) = .inl (.inl j) := by
  simp [obr_ePlus]

theorem obr_ePlus_inr (m : ℕ) (j : Fin m) : obr_ePlus m (.inr (Fin.castSucc j)) = .inr j := by
  simp [obr_ePlus]

/-- the diagonal entries of `stdLev` along the frame coordinates -/
@[expose] def plusLam (m : ℕ) (δ ν : Kˣ) (i : Fin (m + 1)) (s : Bool) : K :=
  if h : i.val < m then
    (if s then (stdA δ ⟨i.val, h⟩ : K) else ((ν * (stdA δ ⟨i.val, h⟩)⁻¹ : Kˣ) : K))
  else 0

theorem plus_D_root (m : ℕ) (hm : 4 ≤ m) [Finite K] {σ : K ≃+* K} {δ ν : Kˣ} {H : GL (Fin 2) K}
    (h : OHs (obr_M₀plus K) (stdLev (m := m) 1 1 δ ν H) σ)
    (i j : Fin (m + 1)) (hi : i.val < m) (hj : j.val < m) (hij : i ≠ j) (s t : Bool) (c : K) :
    ∃ c' : K, obr_tr (obr_plusUnif m K).symm (omDesc (obr_M₀plus K) h)
        (spinToStatedProj (quadPlus (m + 1) K) (range_spinMatrix_quadPlus (by omega))
          ((plusFrame (m + 1) K (by omega)).longRoot hij s t (Multiplicative.ofAdd c))) =
      spinToStatedProj (quadPlus (m + 1) K) (range_spinMatrix_quadPlus (by omega))
          ((plusFrame (m + 1) K (by omega)).longRoot hij s t (Multiplicative.ofAdd c')) := by
  have hc : ∀ (i : Fin (m + 1)), i.val < m → ∀ (s : Bool) (r : Fin (m + 1) ⊕ Fin (m + 1)),
      ((levGL (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H : GL (OI m (Fin 2)) K) :
        Matrix (OI m (Fin 2)) (OI m (Fin 2)) K)
        (obr_ePlus m r) (obr_ePlus m (plusIdx i s)) =
        if r = plusIdx i s then plusLam m δ ν i s else 0 := by
    intro i hi s r
    obtain ⟨j, rfl⟩ : ∃ j : Fin m, i = Fin.castSucc j := ⟨⟨i, hi⟩, rfl⟩
    have := lev_hcol (obr_ePlus m) (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H (plusIdx (Fin.castSucc j) true)
      (plusIdx (Fin.castSucc j) false) j (obr_ePlus_inl m j) (obr_ePlus_inr m j) r
    cases s
    · simpa [plusLam] using this.2
    · simpa [plusLam] using this.1
  have hr : ∀ (i : Fin (m + 1)), i.val < m → ∀ (s : Bool) (q : Fin (m + 1) ⊕ Fin (m + 1)),
      ((levGL (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H : GL (OI m (Fin 2)) K) :
        Matrix (OI m (Fin 2)) (OI m (Fin 2)) K)
        (obr_ePlus m (plusIdx i s)) (obr_ePlus m q) =
        if q = plusIdx i s then plusLam m δ ν i s else 0 := by
    intro i hi s q
    obtain ⟨j, rfl⟩ : ∃ j : Fin m, i = Fin.castSucc j := ⟨⟨i, hi⟩, rfl⟩
    have := lev_hrow (obr_ePlus m) (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H (plusIdx (Fin.castSucc j) true)
      (plusIdx (Fin.castSucc j) false) j (obr_ePlus_inl m j) (obr_ePlus_inr m j) q
    cases s
    · simpa [plusLam] using this.2
    · simpa [plusLam] using this.1
  have key := D_root (spinMatrix (quadPlus (m + 1) K)) (Q₁ := StatedQuadPlus (m + 1) K)
    (fun g => spinMatrix_mem_of_range_eq _ (range_spinMatrix_quadPlus (by omega)) g)
    (obr_ePlus m) (obr_M₀plus K) (obr_plusUnif_Q m) h plusIdx
    (fun i j hij s t c => (plusFrame (m + 1) K (by omega)).longRoot hij s t (Multiplicative.ofAdd c))
    (fun i j hij s t c => coe_spinMatrix_longRoot (isCoordFrame_plusFrame (by omega)) hij s t c)
    (plusLam m δ ν) (ν : K) ν.ne_zero (fun i => i.val < m)
    (fun i hi s => by
      simp only [plusLam, hi, dif_pos]
      cases s
      · simp only [Bool.not_false, Bool.false_eq_true, if_false, if_true]
        exact unit_pair' _ _
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
        exact unit_pair _ _)
    (fun i hi s r => by rw [stdLev_one_eq]; exact hc i hi s r)
    (fun i hi s q => by rw [stdLev_one_eq]; exact hr i hi s q) i j hi hj hij s t c
  obtain ⟨c', hc'⟩ := key
  refine ⟨c', ?_⟩
  rw [spinToStatedProj_apply, spinToStatedProj_apply, obr_plusUnif_eq]
  exact hc'

theorem spinStab_plus (m : ℕ) (hm : 4 ≤ m) [Finite K] (hK4 : 4 ≤ Nat.card K)
    (β : MulAut (spinGroup (quadPlus (m + 1) K))) :
    ∃ c : spinGroup (quadPlus (m + 1) K), ∀ (i j : Fin (m + 1)), i.val < m → j.val < m →
      ∀ (hij : i ≠ j) (s t : Bool) (x : spinGroup (quadPlus (m + 1) K)),
      x ∈ ((plusFrame (m + 1) K (by omega)).longSL2 hij s t).range ↔
        (β * MulAut.conj c) x ∈ ((plusFrame (m + 1) K (by omega)).longSL2 hij s t).range := by
  classical
  obtain ⟨g, σ, δ, ν, H, h, hx⟩ := spin_aut_std_plus m hm K β
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadPlus (K := K) (n := m + 1) (by omega)
  haveI : NeZero (m + 1) := ⟨by omega⟩
  haveI : Finite (spinGroup (quadPlus (m + 1) K)) :=
    finite_spinGroup_of_ker _ coe_ker_spinMatrix_quadPlus
  set π := spinToStatedProj (quadPlus (m + 1) K) (range_spinMatrix_quadPlus (by omega)) with hπ
  set D := obr_tr (obr_plusUnif m K).symm (omDesc (obr_M₀plus K) h) with hD
  obtain ⟨c, hc⟩ := hqs (D.symm g⁻¹)
  refine ⟨c, fun i j hi hj hij s t => ?_⟩
  have hφ : ∀ x, π ((β * MulAut.conj c) x) = D (π x) := by
    intro x
    rw [MulAut.mul_apply, MulAut.conj_apply, hx, MulAut.mul_apply, MulAut.conj_apply]
    simp only [map_mul, map_inv, hc, MulEquiv.apply_symm_apply]
    group
  have hDs : ∀ i j (hi : i.val < m) (hj : j.val < m) (hij : i ≠ j) s t, ∀ c' : K, ∃ c'' : K,
      D (π ((plusFrame (m + 1) K (by omega)).longRoot hij s t (Multiplicative.ofAdd c'))) =
      π ((plusFrame (m + 1) K (by omega)).longRoot hij s t (Multiplicative.ofAdd c'')) :=
    fun i j hi hj hij s t c' => plus_D_root m hm h i j hi hj hij s t c'
  have hperf := CFSG.ClassicalInvolution.sl2_isPerfect hK4
  exact stab_range_of_roots π hqk.le D (β * MulAut.conj c) hφ _ hperf
    (fun c' => by
      obtain ⟨c'', hc''⟩ := hDs i j hi hj hij s t c'
      exact ⟨_, ⟨upperSL2 c'', rfl⟩, by
        rw [HypFrame.longSL2_upperSL2, HypFrame.longSL2_upperSL2]; exact hc''⟩)
    (fun c' => by
      obtain ⟨c'', hc''⟩ := hDs j i hj hi hij.symm (!t) (!s) c'
      exact ⟨_, ⟨lowerSL2 c'', rfl⟩, by
        rw [HypFrame.longSL2_lowerSL2, HypFrame.longSL2_lowerSL2]; exact hc''⟩)

end NikolovSegal.Quasisimple.LargeField.O
