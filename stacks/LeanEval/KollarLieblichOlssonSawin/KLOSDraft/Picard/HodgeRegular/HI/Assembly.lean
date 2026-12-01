module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Needs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Leaves

set_option maxSynthPendingDepth 3

/-!
# Hodge index on a regular surface: assembly (Hartshorne V.1.9)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HI

variable {k : Type u} [Field k] {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}

theorem exists_eval_gt (p : Polynomial ℚ) (hp : 0 < p.coeff 2) (hdeg : p.degree ≤ 2) (B : ℚ) :
    ∃ N : ℕ, ∀ n ≥ N, B < p.eval (n : ℚ) := by
  have h2 : p.degree = 2 :=
    le_antisymm hdeg (Polynomial.le_degree_of_ne_zero hp.ne')
  have hlc : p.leadingCoeff = p.coeff 2 := by
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some h2]
  have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p (by rw [h2]; norm_num)
    (by rw [hlc]; exact hp.le)
  exact Filter.eventually_atTop.mp
    ((ht.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop B)

/-- The first half of Hodge index: `(A·D) = 0 ⇒ (D·D) ≤ 0`. -/
theorem intersect2_self_le_zero [CharZero k] [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hreg : IsRegular Y) (hdim : topologicalKrullDim Y = 2) (A D : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D] (hA : Scheme.Modules.IsAmple Y A)
    (hAD : intersect2 g hdim.le A D = 0) : intersect2 g hdim.le D D ≤ 0 := by
  by_contra hpos
  push Not at hpos
  haveI hωinv := isInvertible_dualizingModule (g := g) hreg hdim
  set ω := Stacks.Duality.dualizingModule g with hω
  have hDA : intersect2 g hdim.le D A = 0 := by rw [intersect2_comm]; exact hAD
  obtain ⟨B, hB⟩ := bounded_h0_of_degree (g := g) hreg hdim A hA (intersect2 g hdim.le ω A)
  obtain ⟨p, hdeg, hcoeff, hev⟩ := need_rr_poly (g := g) hreg hdim D
  have hp : 0 < p.coeff 2 := by
    rw [hcoeff]; have : (0 : ℚ) < intersect2 g hdim.le D D := by exact_mod_cast hpos
    linarith
  obtain ⟨N, hN⟩ := exists_eval_gt p hp hdeg B
  set n : ℕ := max N 1 with hn
  have hnN : N ≤ n := le_max_left _ _
  have hn1 : 0 < n := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hchi : (B : ℤ) < chi g (tw D n) := by
    have := hN n hnN
    have h := hev (n : ℤ)
    rw [Int.cast_natCast] at h
    rw [h] at this
    exact_mod_cast this
  -- no sections of `D^n`
  have h0 : hh g (tw D n) 0 = 0 := by
    by_contra h0
    have hsec : 0 < hh g (tw D n) 0 := Nat.pos_of_ne_zero h0
    have hAn : intersect2 g hdim.le A (tw D n) = 0 := by
      rw [intersect2_comm, need_bil_tw_left, hDA]; simp
    have h1 : intersect2 g hdim.le (tw D n) (tw D n) = 0 :=
      intersect2_self_eq_zero_of_h0_pos hdim A (tw D n) hA hAn hsec
    rw [need_bil_tw_left, intersect2_comm g hdim.le D (tw D n), need_bil_tw_left] at h1
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn1.ne'
    have : intersect2 g hdim.le D D = 0 := by
      have : (n : ℤ) * (n * intersect2 g hdim.le D D) = 0 := h1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hn0
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hn0
        · exact h
    omega
  have hbd : hh g (tw D n) 2 ≤ B := by
    rw [h2_eq_h0_dualizing hreg hdim ω hω D n]
    apply hB
    rw [intersect2_comm, need_tensor_left, need_dual_left, need_bil_tw_left, hDA]; simp
  have hchile : chi g (tw D n) ≤ hh g (tw D n) 2 := by
    simp only [chi, Finset.sum_range_succ, Finset.sum_range_zero, h0]
    have := Nat.zero_le (hh g (tw D n) 1)
    push_cast
    omega
  omega

theorem equality_aux [CharZero k] [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hreg : IsRegular Y) (hdim : topologicalKrullDim Y = 2) (A D E' : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 E'] (hA : Scheme.Modules.IsAmple Y A)
    (hAD : intersect2 g hdim.le A D = 0) (hDD : intersect2 g hdim.le D D = 0)
    (hE'A : intersect2 g hdim.le E' A = 0) (hDE' : intersect2 g hdim.le D E' ≠ 0) : False := by
  have hDA : intersect2 g hdim.le D A = 0 := by rw [intersect2_comm]; exact hAD
  set t := intersect2 g hdim.le D E' with ht
  set e2 := intersect2 g hdim.le E' E' with he2
  have key : ∀ n : ℤ, intersect2 g hdim.le (tw2 D E' n 1) (tw2 D E' n 1) = 2 * n * t + e2 := by
    intro n
    have h1 : intersect2 g hdim.le D (tw2 D E' n 1) = t := by
      rw [intersect2_comm, need_bil_tw2_left, hDD, intersect2_comm g hdim.le E' D]; simp [ht]
    have h2 : intersect2 g hdim.le E' (tw2 D E' n 1) = n * t + e2 := by
      rw [intersect2_comm, need_bil_tw2_left]; simp [ht, he2]
    rw [need_bil_tw2_left, h1, h2]; ring
  have hle : ∀ n : ℤ, 2 * n * t + e2 ≤ 0 := by
    intro n
    rw [← key]
    refine intersect2_self_le_zero hreg hdim A (tw2 D E' n 1) hA ?_
    rw [intersect2_comm, need_bil_tw2_left, hDA, hE'A]; simp
  clear_value t e2
  clear key
  rcases lt_or_gt_of_ne hDE' with h | h
  · have := hle (-(|e2| + 1))
    have h1 : t ≤ -1 := by omega
    nlinarith [abs_nonneg e2, neg_abs_le e2, mul_nonneg (by positivity : (0 : ℤ) ≤ |e2| + 1)
      (by omega : (0 : ℤ) ≤ -t - 1)]
  · have := hle (|e2| + 1)
    have h1 : 1 ≤ t := by omega
    nlinarith [abs_nonneg e2, neg_abs_le e2, mul_nonneg (by positivity : (0 : ℤ) ≤ |e2| + 1)
      (by omega : (0 : ℤ) ≤ t - 1)]

/-- The Hodge index theorem on a regular proper surface (Hartshorne V.1.9, with the equality case),
in the form of `KLOS.hodge_index_regular_surface`. -/
theorem hodge_index_regular_surface_aux [CharZero k] [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hreg : IsRegular Y) (hdim : topologicalKrullDim Y = 2) (A D : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D] (hA : Scheme.Modules.IsAmple Y A)
    (hAD : intersect2 g hdim.le A D = 0) :
    intersect2 g hdim.le D D ≤ 0 ∧ (intersect2 g hdim.le D D = 0 → IsNumTrivial g D) := by
  refine ⟨intersect2_self_le_zero hreg hdim A D hA hAD, fun hDD => ?_⟩
  by_contra hnt
  obtain ⟨E, hEinv, hDE⟩ := need_exists_curve (g := g) hreg hdim D hnt
  have hDA : intersect2 g hdim.le D A = 0 := by rw [intersect2_comm]; exact hAD
  have ha := need_pos_of_ample (g := g) hdim A hA
  -- `E' = E^a ⊗ A^{-c}` has `(E'·A) = 0` and `(D·E') = a (D·E) ≠ 0`.
  refine equality_aux hreg hdim A D
    (tw2 E A (intersect2 g hdim.le A A) (-(intersect2 g hdim.le E A))) hA hAD hDD ?_ ?_
  · rw [need_bil_tw2_left, intersect2_comm g hdim.le A A]; ring
  · rw [intersect2_comm, need_bil_tw2_left, hAD, intersect2_comm g hdim.le E D]
    simpa using ⟨ha.ne', hDE⟩

end KLOS.HI

end
