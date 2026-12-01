module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.SpinStabGen
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.SpinStabLev

/-!
# Stability of the long-root `SL₂`'s of `Spin_{2n+1}` under all automorphisms (node
`om_lf_spinstab`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.LieType.Universal.Spin CFSG.LieType.Steinberg.SpinFrame CFSG.LieType.Steinberg.SpinOdd
open scoped MatrixGroups
open CFSG.LieType.Steinberg CFSG.LieType.Steinberg.CentralExt.SpinOddClosed

variable {K : Type} [Field K]

theorem obr_oddUnif_Q (n : ℕ) :
    ∀ v : OI n Unit → K, Qf (obr_M₀odd K) v = StatedQuadOdd n K (fun i => v (obr_eXYZ n Unit i)) :=
        by
  intro v
  simp [Qf, StatedQuadOdd, obr_eXYZ, vx, vy, vz, obr_M₀odd, dotProduct, Matrix.mulVec, sq]

theorem obr_oddUnif_eq (n : ℕ) : obr_oddUnif n K =
    uU (obr_eXYZ n Unit) (obr_M₀odd K) (obr_oddUnif_Q n) :=
  rfl

theorem unit_pair (a ν : Kˣ) : (a : K) * ((ν * a⁻¹ : Kˣ) : K) = ν := by
  rw [Units.val_mul, Units.val_inv_eq_inv_val]
  have := a.ne_zero
  field_simp

theorem unit_pair' (a ν : Kˣ) : ((ν * a⁻¹ : Kˣ) : K) * (a : K) = ν := by
  rw [mul_comm]; exact unit_pair a ν

theorem odd_hcol (n : ℕ) (a b : Fin n → Kˣ) (H : GL Unit K) (i : Fin n) (s : Bool)
    (r : Fin n ⊕ Fin n ⊕ Unit) :
    (levGL a b H : Matrix (OI n Unit) (OI n Unit) K) (obr_eXYZ n Unit r)
        (obr_eXYZ n Unit (oddIdx i s)) =
      if r = oddIdx i s then (if s then (a i : K) else (b i : K)) else 0 := by
  have key : ∀ (q : Fin n ⊕ Fin n ⊕ Unit) (v : K),
      (if obr_eXYZ n Unit r = obr_eXYZ n Unit q then v else 0) = if r = q then v else 0 := by
    intro q v
    simp [(obr_eXYZ n Unit).injective.eq_iff]
  cases s
  · have : obr_eXYZ n Unit (oddIdx i false) = .inr i := rfl
    rw [this, levGL_colY]
    have h1 := key (oddIdx i false) (b i : K)
    rw [this] at h1
    simpa using h1
  · have : obr_eXYZ n Unit (oddIdx i true) = .inl (.inl i) := rfl
    rw [this, levGL_colX]
    have h1 := key (oddIdx i true) (a i : K)
    rw [this] at h1
    simpa using h1

theorem odd_hrow (n : ℕ) (a b : Fin n → Kˣ) (H : GL Unit K) (i : Fin n) (s : Bool)
    (q : Fin n ⊕ Fin n ⊕ Unit) :
    (levGL a b H : Matrix (OI n Unit) (OI n Unit) K) (obr_eXYZ n Unit (oddIdx i s))
        (obr_eXYZ n Unit q) =
      if q = oddIdx i s then (if s then (a i : K) else (b i : K)) else 0 := by
  have key : ∀ (r : Fin n ⊕ Fin n ⊕ Unit) (v : K),
      (if obr_eXYZ n Unit q = obr_eXYZ n Unit r then v else 0) = if q = r then v else 0 := by
    intro r v
    simp [(obr_eXYZ n Unit).injective.eq_iff]
  cases s
  · have : obr_eXYZ n Unit (oddIdx i false) = .inr i := rfl
    rw [this, levGL_rowY]
    have h1 := key (oddIdx i false) (b i : K)
    rw [this] at h1
    simpa using h1
  · have : obr_eXYZ n Unit (oddIdx i true) = .inl (.inl i) := rfl
    rw [this, levGL_rowX]
    have h1 := key (oddIdx i true) (a i : K)
    rw [this] at h1
    simpa using h1

theorem odd_D_root (n : ℕ) (hn : 3 ≤ n) [Finite K] (h2 : (2 : K) ≠ 0) {σ : K ≃+* K} {δ ν : Kˣ}
    {H : GL Unit K} (h : OHs (obr_M₀odd K) (stdLev (m := n) 1 1 δ ν H) σ)
    (i j : Fin n) (hij : i ≠ j) (s t : Bool) (c : K) :
    ∃ c' : K, obr_tr (obr_oddUnif n K).symm (omDesc (obr_M₀odd K) h)
        (spinToStatedProj (quadOdd n K) (range_spinMatrix_quadOdd h2 hn)
          ((oddFrame n K).toHypFrame.longRoot hij s t (Multiplicative.ofAdd c))) =
      spinToStatedProj (quadOdd n K) (range_spinMatrix_quadOdd h2 hn)
          ((oddFrame n K).toHypFrame.longRoot hij s t (Multiplicative.ofAdd c')) := by
  have key := D_root (spinMatrix (quadOdd n K)) (Q₁ := StatedQuadOdd n K)
    (fun g => spinMatrix_mem_of_range_eq _ (range_spinMatrix_quadOdd h2 hn) g)
    (obr_eXYZ n Unit) (obr_M₀odd K) (obr_oddUnif_Q n) h oddIdx
    (fun i j hij s t c => (oddFrame n K).toHypFrame.longRoot hij s t (Multiplicative.ofAdd c))
    (fun i j hij s t c => coe_spinMatrix_longRoot isCoordFrame_oddFrame hij s t c)
    (fun i s => if s then (stdA δ i : K) else ((ν * (stdA δ i)⁻¹ : Kˣ) : K)) (ν : K)
    ν.ne_zero (fun _ => True) (fun i _ s => by
      cases s
      · simp only [Bool.not_false, Bool.false_eq_true, if_false, if_true]
        exact unit_pair' _ _
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
        exact unit_pair _ _)
    (fun i _ s r => by rw [stdLev_one_eq]; exact odd_hcol n _ _ _ i s r)
    (fun i _ s q => by rw [stdLev_one_eq]; exact odd_hrow n _ _ _ i s q) i j trivial trivial hij s t
        c
  obtain ⟨c', hc'⟩ := key
  refine ⟨c', ?_⟩
  rw [spinToStatedProj_apply, spinToStatedProj_apply, obr_oddUnif_eq]
  exact hc'

/-- **All long-root `SL₂`'s of `Spin_{2n+1}(K)` are stable under `β * conj c`** for a suitable
common `c`. -/
theorem spinStab_odd (n : ℕ) (hn : 3 ≤ n) [Finite K] (h2 : (2 : K) ≠ 0) (hK4 : 4 ≤ Nat.card K)
    (β : MulAut (spinGroup (quadOdd n K))) :
    ∃ c : spinGroup (quadOdd n K), ∀ (i j : Fin n) (hij : i ≠ j) (s t : Bool)
      (x : spinGroup (quadOdd n K)),
      x ∈ ((oddFrame n K).toHypFrame.longSL2 hij s t).range ↔
        (β * MulAut.conj c) x ∈ ((oddFrame n K).toHypFrame.longSL2 hij s t).range := by
  classical
  obtain ⟨g, σ, δ, ν, H, h, hx⟩ := spin_aut_std_odd n hn K h2 β
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadOdd h2 hn
  haveI : Finite (spinGroup (quadOdd n K)) :=
    finite_spinGroup_of_ker _ (coe_ker_spinMatrix_quadOdd h2)
  set π := spinToStatedProj (quadOdd n K) (range_spinMatrix_quadOdd h2 hn) with hπ
  set D := obr_tr (obr_oddUnif n K).symm (omDesc (obr_M₀odd K) h) with hD
  obtain ⟨c, hc⟩ := hqs (D.symm g⁻¹)
  refine ⟨c, fun i j hij s t => ?_⟩
  have hφ : ∀ x, π ((β * MulAut.conj c) x) = D (π x) := by
    intro x
    rw [MulAut.mul_apply, MulAut.conj_apply, hx, MulAut.mul_apply, MulAut.conj_apply]
    simp only [map_mul, map_inv, hc, MulEquiv.apply_symm_apply]
    group
  have hDs : ∀ i j (hij : i ≠ j) s t, ∀ c' : K, ∃ c'' : K,
      D (π ((oddFrame n K).toHypFrame.longRoot hij s t
      (Multiplicative.ofAdd c'))) = π ((oddFrame n K).toHypFrame.longRoot hij s t
      (Multiplicative.ofAdd c'')) := fun i j hij s t c' => odd_D_root n hn h2 h i j hij s t c'
  have hperf := CFSG.ClassicalInvolution.sl2_isPerfect hK4
  exact stab_range_of_roots π hqk.le D (β * MulAut.conj c) hφ _ hperf
    (fun c' => by
      obtain ⟨c'', hc''⟩ := hDs i j hij s t c'
      exact ⟨_, ⟨upperSL2 c'', rfl⟩, by
          rw [HypFrame.longSL2_upperSL2, HypFrame.longSL2_upperSL2]; exact hc''⟩)
    (fun c' => by
      obtain ⟨c'', hc''⟩ := hDs j i hij.symm (!t) (!s) c'
      exact ⟨_, ⟨lowerSL2 c'', rfl⟩, by
          rw [HypFrame.longSL2_lowerSL2, HypFrame.longSL2_lowerSL2]; exact hc''⟩)

end NikolovSegal.Quasisimple.LargeField.O
