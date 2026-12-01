module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue

set_option maxSynthPendingDepth 3

/-!
# `ℚ`-Cartier from linear similarity to a divisor avoiding a point (helpers for `Recog.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Classical

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem ord_inv_eq {g : X.functionField} (hg : g ≠ 0) (y : X) : X.ord g⁻¹ y = - X.ord g y := by
  have h := Scheme.ord_mul (x := y) hg (inv_ne_zero hg)
  have h1 := Scheme.ord_mul (x := y) (f := (1 : X.functionField)) (g := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h1
  rw [mul_inv_cancel₀ hg] at h
  omega

/-- If `D'` is a finite effective divisor with `m₁ D' ~ m₂ H` and `p ∉ Supp D'`, then some positive
multiple of `H` is Cartier at `p`. -/
theorem exists_cartierAt_of_linSimilar {D' H : Div X} (hD' : 0 ≤ D') (p : X) (hp : p ∉ Div.supp D')
    (h : LinSimilar D' H) : ∃ m : ℕ, 0 < m ∧ IsCartierAt (m • H) p := by
  obtain ⟨m₁, m₂, h1, h2, g, hg0, hg⟩ := h
  have hD0 : ∀ y : CodimOne X, p ∈ closure {y.1} → D' y = 0 := by
    intro y hy
    by_contra hne
    apply hp
    simp only [Div.supp, Set.mem_iUnion]
    exact ⟨y, hne, hy⟩
  rcases lt_or_gt_of_ne h2 with hneg | hpos
  · refine ⟨m₂.natAbs, by omega, g, hg0, fun y hy => ?_⟩
    have := hg y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hD0 y hy, mul_zero, zero_sub] at this
    simp only [Pi.smul_apply, nsmul_eq_mul]
    have hn : (m₂.natAbs : ℤ) = -m₂ := by omega
    rw [this, hn]; ring
  · refine ⟨m₂.natAbs, by omega, g⁻¹, inv_ne_zero hg0, fun y hy => ?_⟩
    have := hg y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hD0 y hy, mul_zero, zero_sub] at this
    simp only [Pi.smul_apply, nsmul_eq_mul]
    have hn : (m₂.natAbs : ℤ) = m₂ := by omega
    rw [ord_inv_eq hg0, this, hn]; ring

theorem ord_pow_eq {g : X.functionField} (hg : g ≠ 0) (n : ℕ) (y : X) :
    X.ord (g ^ n) y = n * X.ord g y := by
  induction n with
  | zero =>
    have h1 := Scheme.ord_mul (x := y) (f := (1 : X.functionField)) (g := 1) one_ne_zero one_ne_zero
    rw [one_mul] at h1
    simp only [pow_zero, Nat.cast_zero, zero_mul]; omega
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero n hg) hg, ih]; push_cast; ring

theorem IsCartierAt.nsmul {D : Div X} {x : X} (h : IsCartierAt D x) (n : ℕ) :
    IsCartierAt (n • D) x := by
  obtain ⟨g, hg0, hg⟩ := h
  refine ⟨g ^ n, pow_ne_zero n hg0, fun y hy => ?_⟩
  rw [ord_pow_eq hg0, hg y hy]; simp

theorem IsCartierAt.of_specializes {D : Div X} {x z : X} (h : IsCartierAt D x)
    (hz : x ∈ closure ({z} : Set X)) : IsCartierAt D z := by
  obtain ⟨g, hg0, hg⟩ := h
  refine ⟨g, hg0, fun y hy => hg y ?_⟩
  exact closure_minimal (Set.singleton_subset_iff.2 hy) isClosed_closure hz

/-- Uniformization: `ℚ`-Cartier-ness can be checked at closed points. -/
theorem isQCartier_of_closed [CompactSpace X] [JacobsonSpace X] {H : Div X} (hH : H.IsFin)
    (h : ∀ p : X, IsClosed ({p} : Set X) → ∃ m : ℕ, 0 < m ∧ IsCartierAt (m • H) p) :
    IsQCartier H := by
  choose! m hm hc using h
  -- open neighbourhood of a closed point on which `m p • H` is Cartier
  have hnbhd : ∀ p : X, IsClosed ({p} : Set X) → ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, IsCartierAt (m p • H) z := by
    intro p hp
    obtain ⟨g, hg0, hg⟩ := hc p hp
    set B : Set (CodimOne X) := {y | X.ord g y.1 ≠ ((m p • H) y)} with hB
    have hBfin : B.Finite := by
      have h1 : {y : CodimOne X | X.ord g y.1 ≠ 0}.Finite :=
        IsPrincipal.finite_support (X := X) (D := fun y => X.ord g y.1) ⟨g, hg0, fun _ => rfl⟩
      have h2 : {y : CodimOne X | ((m p • H) y) ≠ 0}.Finite :=
        hH.subset fun y hy => by
          simp only [Function.mem_support]
          intro h0; apply hy; simp [h0]
      refine (h1.union h2).subset fun y hy => ?_
      by_contra hn
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
      exact hy (by rw [hn.1, hn.2])
    set C : Set X := ⋃ y ∈ B, closure {y.1} with hC
    have hCc : IsClosed C := hBfin.isClosed_biUnion fun _ _ => isClosed_closure
    refine ⟨Cᶜ, hCc.isOpen_compl, ?_, fun z hz => ?_⟩
    · intro hpC
      simp only [hC, Set.mem_iUnion] at hpC
      obtain ⟨y, hyB, hpy⟩ := hpC
      exact hyB (hg y hpy)
    · refine ⟨g, hg0, fun y hy => ?_⟩
      by_contra hne
      exact hz (by simp only [hC, Set.mem_iUnion]; exact ⟨y, hne, hy⟩)
  choose! U hUo hpU hUc using hnbhd
  set P : Set X := {p | IsClosed ({p} : Set X)} with hP
  have hcover : (Set.univ : Set X) ⊆ ⋃ p ∈ P, U p := by
    by_contra hnot
    have hK : (Set.univ \ ⋃ p ∈ P, U p).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro he
      exact hnot (Set.diff_eq_empty.1 he)
    have hKc : IsClosed (Set.univ \ ⋃ p ∈ P, U p) := by
      rw [← Set.compl_eq_univ_diff]
      exact isClosed_compl_iff.2 (isOpen_biUnion fun p hp => hUo p hp)
    obtain ⟨c, hcK, hcc⟩ := nonempty_inter_closedPoints hK hKc.isLocallyClosed
    exact hcK.2 (Set.mem_biUnion (show c ∈ P from hcc) (hpU c hcc))
  obtain ⟨b', hb'P, hb'fin, hb'cov⟩ :=
    isCompact_univ.elim_finite_subcover_image (fun p hp => hUo p hp) hcover
  haveI := hb'fin.fintype
  refine ⟨∏ p ∈ hb'fin.toFinset, m p, ?_, fun z => ?_⟩
  · exact Finset.prod_pos fun p hp => hm p (hb'P (hb'fin.mem_toFinset.1 hp))
  · obtain ⟨p0, hp0, hz⟩ := Set.mem_iUnion₂.1 (hb'cov (Set.mem_univ z))
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (hb'fin.mem_toFinset.2 hp0)
    rw [hc, mul_comm, mul_smul]
    exact IsCartierAt.nsmul (hUc p0 (hb'P hp0) z hz) c

end KLOS.Lsim

end
