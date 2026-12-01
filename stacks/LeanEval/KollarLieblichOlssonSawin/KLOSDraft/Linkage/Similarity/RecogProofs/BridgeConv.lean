module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.Powers
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.ZeroDiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.AmpleConv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.Basic

set_option maxSynthPendingDepth 3

/-!
# Ample sections give ample `ℚ`-Cartier prime divisors (bridge, `⇐` direction)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Divisors Classical

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- A codimension-one point is not the generic point. -/
theorem codimOne_ne_genericPoint (x : CodimOne X) : x.1 ≠ genericPoint X := by
  intro h
  have h0 : Order.coheight (genericPoint X) = 0 := by
    rw [Order.coheight_eq_zero]
    intro b hb
    rw [Scheme.le_iff_specializes]
    exact (genericPoint_spec X).specializes trivial
  have h2 := x.2
  rw [h, h0] at h2
  simp at h2

/-- A codimension-one point `y ≠ x` is not in the closure of `x`. -/
theorem codimOne_notMem_closure {x y : CodimOne X} (h : y ≠ x) : y.1 ∉ closure {x.1} := by
  intro hy
  have hle : y.1 ≤ x.1 := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
  have hx : x.1 ⤳ y.1 := specializes_iff_mem_closure.mpr hy
  have hlt : y.1 < x.1 := lt_of_le_not_ge hle fun h' =>
    h (Subtype.ext ((hx.antisymm (Scheme.le_iff_specializes.mp h')).eq.symm))
  have := Order.coheight_add_one_le hlt
  rw [x.2, y.2] at this
  norm_num at this

/-- A codimension-one point is in the zero set closure of `x` only when it equals `x`, hence the
generic point is not in the closure of `x`. -/
theorem genericPoint_notMem_closure (x : CodimOne X) : genericPoint X ∉ closure {x.1} := by
  intro hy
  have h1 : x.1 ⤳ genericPoint X := specializes_iff_mem_closure.mpr hy
  have h2 : genericPoint X ⤳ x.1 := (genericPoint_spec X).specializes trivial
  exact codimOne_ne_genericPoint x (h2.antisymm h1).eq.symm

theorem isAmpleDiv_of_ample_section_aux (x : CodimOne X) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (m : ℕ) (hm : 1 ≤ m) (s : Γ(tpow X L m, ⊤))
    (hs : zeroSetOf (tpow X L m) s = closure {x.1}) : IsAmpleDiv (primeDiv x) := by
  have hs0 : genVal (tpow X L m) s ≠ 0 :=
    genVal_ne_zero_of_notMem_zeroSetOf (y := genericPoint X)
      (by rw [hs]; exact genericPoint_notMem_closure x)
  have hxz : x.1 ∈ zeroSetOf (tpow X L m) s := by rw [hs]; exact subset_closure rfl
  -- the order of `s` along `x`
  set r : ℤ := ordAt (tpow X L m) (genVal (tpow X L m) s) x.1 with hr
  have hr1 : 1 ≤ r := (ordAt_pos_iff_mem_zeroSetOf hs0 x).2 hxz
  have hsy : ∀ y : CodimOne X, y ≠ x → ordAt (tpow X L m) (genVal (tpow X L m) s) y.1 = 0 := by
    intro y hy
    have h1 := ordAt_genVal_nonneg s y.1
    have h2 : ¬ 0 < ordAt (tpow X L m) (genVal (tpow X L m) s) y.1 := by
      rw [ordAt_pos_iff_mem_zeroSetOf hs0 y, hs]
      exact codimOne_notMem_closure hy
    omega
  intro z
  obtain ⟨n₀, hn₀, t, U, hU, hzU, hUaff⟩ := exists_affine_compl_zeroSetOf_of_isAmple hL z
  have hzt : z ∉ zeroSetOf (tpow X L n₀) t := by
    have : z ∈ (U : Set X) := hzU
    rw [hU] at this
    exact this
  have ht0 : genVal (tpow X L n₀) t ≠ 0 := genVal_ne_zero_of_notMem_zeroSetOf hzt
  obtain ⟨f, hf0, hf⟩ := exists_ratio_pow n₀ m t s ht0 hs0
  lift r to ℕ using (by omega) with r' hr'
  have hD : ∀ y : CodimOne X, (divisorOf f + (n₀ * r') • primeDiv x) y =
      m * ordAt (tpow X L n₀) (genVal (tpow X L n₀) t) y.1 := by
    intro y
    have h1 := hf y.1
    have e1 : ((n₀ * r') • primeDiv x) y = (n₀ * r' : ℕ) • (primeDiv x y) := rfl
    have e2 : (divisorOf f + (n₀ * r') • primeDiv x) y = divisorOf f y + ((n₀ * r' : ℕ) • (primeDiv x y)) := by
      rw [Pi.add_apply, e1]
    rw [e2]
    by_cases hy : y = x
    · subst hy
      have : (primeDiv y) y = 1 := by simp [primeDiv]
      rw [this, nsmul_eq_mul]
      simp only [divisorOf]
      rw [← hr] at h1
      push_cast
      omega
    · have : (primeDiv x) y = 0 := by simp [primeDiv, Pi.single_eq_of_ne hy]
      rw [this, smul_zero, add_zero]
      simp only [divisorOf]
      rw [hsy y hy] at h1
      omega
  refine ⟨n₀ * r', Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), f, hf0, ?_, U,
    hUaff, hzU, ?_⟩
  · intro y
    rw [hD y]
    exact mul_nonneg (Int.natCast_nonneg m) (ordAt_genVal_nonneg t y.1)
  · rw [hU]
    have hsupp : Function.support (divisorOf f + (n₀ * r') • primeDiv x) =
        {y : CodimOne X | y.1 ∈ zeroSetOf (tpow X L n₀) t} := by
      ext y
      simp only [Function.mem_support, Set.mem_setOf_eq, hD y]
      rw [← ordAt_pos_iff_mem_zeroSetOf ht0 y]
      have h1 := ordAt_genVal_nonneg t y.1
      have hm' : (0 : ℤ) < m := by exact_mod_cast hm
      constructor
      · intro h
        by_contra h'
        have : ordAt (tpow X L n₀) (genVal (tpow X L n₀) t) y.1 = 0 := by omega
        exact h (by rw [this, mul_zero])
      · intro h
        exact (mul_pos hm' h).ne'
    have : Div.supp (divisorOf f + (n₀ * r') • primeDiv x) = zeroSetOf (tpow X L n₀) t := by
      rw [Div.supp, hsupp]
      exact (zeroSetOf_eq_iUnion ht0).symm
    rw [this]

end KLOS.Lsim

end
