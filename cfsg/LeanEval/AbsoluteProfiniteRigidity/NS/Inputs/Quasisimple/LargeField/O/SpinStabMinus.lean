module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabGen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabLev
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabOdd
public import CFSG.LocalAnalysis.StandardType.GGRootDetectSpinMinus

/-!
# Stability of the long-root `SL₂`'s of `Spin⁻_{2n}` under all automorphisms (node `om_lf_spinstab`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.LieType.Universal.Spin CFSG.LieType.Steinberg.SpinFrame
  CFSG.LieType.Universal.Spin.Twisted
open scoped MatrixGroups
open CFSG.LieType.Steinberg CFSG.StandardType.RootDetectSpin

variable {K : Type} [Field K]

theorem obr_minusUnif_Q (n : ℕ) (b c : K) :
    ∀ v : OI (n - 1) (Fin 2) → K, Qf (obr_M₀minus b c) v =
      StatedQuadMinus n K b c (fun i => v (obr_eXYZ (n - 1) (Fin 2) i)) := by
  intro v
  simp [Qf, StatedQuadMinus, CFSG.MatrixModel.minusQuadCore, obr_eXYZ, vx, vy, vz,
    obr_M₀minus, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem obr_minusUnif_eq (n : ℕ) (b c : K) :
    obr_minusUnif n K b c =
      uU (obr_eXYZ (n - 1) (Fin 2)) (obr_M₀minus b c) (obr_minusUnif_Q n b c) := rfl

theorem minus_D_root (n : ℕ) (hn : 4 ≤ n) [Finite K] (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) {σ : K ≃+* K} {δ ν : Kˣ} {H : GL (Fin 2) K}
    (h : OHs (obr_M₀minus b c) (stdLev (m := n - 1) 1 1 δ ν H) σ)
    (i j : Fin (n - 1)) (hij : i ≠ j) (s t : Bool) (cc : K) :
    ∃ c' : K, obr_tr (obr_minusUnif n K b c).symm (omDesc (obr_M₀minus b c) h)
        (spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr)
          ((minusFrame n b c).toHypFrame.longRoot hij s t (Multiplicative.ofAdd cc))) =
      spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr)
          ((minusFrame n b c).toHypFrame.longRoot hij s t (Multiplicative.ofAdd c')) := by
  have hT : ∀ i : Fin (n - 1), obr_eXYZ (n - 1) (Fin 2) (minusIdx (n := n) i true) = .inl (.inl i) :=
    fun i => rfl
  have hF : ∀ i : Fin (n - 1), obr_eXYZ (n - 1) (Fin 2) (minusIdx (n := n) i false) = .inr i :=
    fun i => rfl
  have key := D_root (spinMatrix (quadMinus n K b c)) (Q₁ := StatedQuadMinus n K b c)
    (fun g => spinMatrix_mem_of_range_eq _ (range_spinMatrix_quadMinus hn hirr) g)
    (obr_eXYZ (n - 1) (Fin 2)) (obr_M₀minus b c) (obr_minusUnif_Q n b c) h (minusIdx (n := n))
    (fun i j hij s t cc => (minusFrame n b c).toHypFrame.longRoot hij s t (Multiplicative.ofAdd cc))
    (fun i j hij s t cc => coe_spinMatrix_longRoot (isCoordFrame_minusFrame b c) hij s t cc)
    (fun i s => if s then (stdA δ i : K) else ((ν * (stdA δ i)⁻¹ : Kˣ) : K)) (ν : K)
    ν.ne_zero (fun _ => True) (fun i _ s => by
      cases s
      · simp only [Bool.not_false, Bool.false_eq_true, if_false, if_true]
        exact unit_pair' _ _
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
        exact unit_pair _ _)
    (fun i _ s r => by
      rw [stdLev_one_eq]
      have := (lev_hcol (obr_eXYZ (n - 1) (Fin 2)) (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H
        (minusIdx (n := n) i true) (minusIdx (n := n) i false) i (hT i) (hF i) r)
      cases s
      · simpa using this.2
      · simpa using this.1)
    (fun i _ s q => by
      rw [stdLev_one_eq]
      have := (lev_hrow (obr_eXYZ (n - 1) (Fin 2)) (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H
        (minusIdx (n := n) i true) (minusIdx (n := n) i false) i (hT i) (hF i) q)
      cases s
      · simpa using this.2
      · simpa using this.1) i j trivial trivial hij s t cc
  obtain ⟨c', hc'⟩ := key
  refine ⟨c', ?_⟩
  rw [spinToStatedProj_apply, spinToStatedProj_apply, obr_minusUnif_eq]
  exact hc'

theorem spinStab_minus (n : ℕ) (hn : 4 ≤ n) [Finite K] (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hK4 : 4 ≤ Nat.card K)
    (β : MulAut (spinGroup (quadMinus n K b c))) :
    ∃ cc : spinGroup (quadMinus n K b c), ∀ (i j : Fin (n - 1)) (hij : i ≠ j) (s t : Bool)
      (x : spinGroup (quadMinus n K b c)),
      x ∈ ((minusFrame n b c).toHypFrame.longSL2 hij s t).range ↔
        (β * MulAut.conj cc) x ∈ ((minusFrame n b c).toHypFrame.longSL2 hij s t).range := by
  classical
  obtain ⟨g, σ, δ, ν, H, h, hx⟩ := spin_aut_std_minus n hn K b c hirr β
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadMinus (n := n) (K := K) hn hirr
  haveI : Finite (spinGroup (quadMinus n K b c)) :=
    finite_spinGroup_of_ker _ (coe_ker_spinMatrix_quadMinus hirr)
  set π := spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr) with hπ
  set D := obr_tr (obr_minusUnif n K b c).symm (omDesc (obr_M₀minus b c) h) with hD
  obtain ⟨cc, hc⟩ := hqs (D.symm g⁻¹)
  refine ⟨cc, fun i j hij s t => ?_⟩
  have hφ : ∀ x, π ((β * MulAut.conj cc) x) = D (π x) := by
    intro x
    rw [MulAut.mul_apply, MulAut.conj_apply, hx, MulAut.mul_apply, MulAut.conj_apply]
    simp only [map_mul, map_inv, hc, MulEquiv.apply_symm_apply]
    group
  have hperf := CFSG.ClassicalInvolution.sl2_isPerfect hK4
  exact stab_range_of_roots π hqk.le D (β * MulAut.conj cc) hφ _ hperf
    (fun c' => by
      obtain ⟨c'', hc''⟩ := minus_D_root n hn b c hirr h i j hij s t c'
      exact ⟨_, ⟨upperSL2 c'', rfl⟩, by
        rw [HypFrame.longSL2_upperSL2, HypFrame.longSL2_upperSL2]; exact hc''⟩)
    (fun c' => by
      obtain ⟨c'', hc''⟩ := minus_D_root n hn b c hirr h j i hij.symm (!t) (!s) c'
      exact ⟨_, ⟨lowerSL2 c'', rfl⟩, by
        rw [HypFrame.longSL2_lowerSL2, HypFrame.longSL2_lowerSL2]; exact hc''⟩)

end NikolovSegal.Quasisimple.LargeField.O
