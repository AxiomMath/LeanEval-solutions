
import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.PencilData
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MilnorFibre
import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.HcOne
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldCohomology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The main cohomological estimate over an algebraically closed field (node N1-geom)

For `k` algebraically closed of characteristic `≠ 2`, `ℓ ≠ 2` invertible in `k`, `αs` the distinct
roots of `g` (`m = #αs`), `f ∈ k[T]` and `t ≤ m`, the compactly supported cohomology of
`U_{f,t} = {h ∈ 𝔸^t : ∏_α (f(α) + h(α)) ≠ 0}` with coefficients in the quadratic Kummer sheaf is
concentrated in degrees `t, t+1`, of dimension `≤ 2 binom(m-1, t)` there.

Proof (`BLUEPRINT-SS21.md`, node N1 assembly): the specialization sequence of the pencil
(`exists_longExactAb_pencil`), the monic fibre (`hc_rootsNorm_one`: degree `t`, dimension
`≤ binom(m-1,t)`), the Milnor fibres at the bad points (`milnorFibre_bounds`: degrees `t-1, t`,
dimensions `≤ binom(d-2,t-1)` and `≤ binom(d-1,t) + binom(d-2,t-1)`), and the bad point count
(`sum_choose_badSet_le`: `∑_{h₀ bad} binom(d_{h₀}-1, t) ≤ binom(m-1, t)`, paper Lemma 2.6 / C1).
-/

section

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **The specialization long exact sequence of the pencil at `c = 0`**:
`… → H^i_c(U_{f,t}) → H^i_c(U_{0,t}^{monic}) → ∏_{h₀ bad} H^i(F_{h₀}) → H^{i+1}_c(U_{f,t}) → …`. -/
theorem exists_longExactAb_pencil [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) (hℓK : IsUnit (ℓ : k))
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ}
    (htd : t ≤ Multiset.card αs)
    (mc : ∀ h₀ : BadSet αs f t, Kummer.MilnorChoice t (badPoint h₀.1)) :
    Nonempty (VanishingCycles.LongExactAb
      (fun i => Kummer.Hc k ℓ (fibrePoly (pencilNorm αs f t) 0) hk i)
      (fun i => Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i)
      (fun i => ∀ h₀ : BadSet αs f t, Kummer.Hmil ℓ hk (pencilNorm αs f t) (mc h₀) i)) := by
  obtain ⟨X, S, T, Z, f', η, ι, hp, hsetup, B, hX, hS, K, hK, m₁, hKm, C, hC, hloc, hzero, mm, hA,
    hB, hD⟩ := exists_pencilData (ℓ := ℓ) hℓ2 hk hℓK hnd f htd mc
  obtain ⟨L⟩ := VanishingCycles.exists_longExactAb_specialization f' η ι hsetup B hX hS K ℓ
    (Fact.out : ℓ.Prime).pos hK m₁ hKm C hC hloc hzero mm
  exact ⟨(L.congrD fun i => (hD i).some).congr (fun i => (hA i).some) (fun i => (hB i).some)⟩


/-- **Bad point count (C1)** in the coordinates of the local model: the multiplicities
`d_{h₀} = #badRoots αs f h₀` of the bad points satisfy `∑ binom(d_{h₀} - 1, t) ≤ binom(m - 1, t)`.
From `ChowlaAndTwinPrimeOverFqT.sum_choose_gcd_le_choose` (ShortInterval/BadPointCount.lean) applied
to `g = ∏_{α ∈ αs} (T - α)`, via `h₀ ↦ ∑ h₀_j T^j` and `deg gcd(f + h, g) = #{α : f(α) + h(α) = 0}`. -/
theorem sum_choose_badSet_le [IsAlgClosed k] {αs : Multiset k} (hnd : αs.Nodup)
    (f : Polynomial k) (t : ℕ) (s : Finset (BadSet αs f t)) :
    ∑ h₀ ∈ s, (Multiset.card (badRoots αs f h₀.1) - 1).choose t ≤
      (Multiset.card αs - 1).choose t := by
  classical
  rcases Multiset.empty_or_exists_mem αs with h0 | ⟨α, hα⟩
  · subst h0
    have : s = ∅ := Finset.eq_empty_of_forall_notMem fun x _ => by
      have := x.2; simp [badRoots] at this
    simp [this]
  · have key := ChowlaAndTwinPrimeOverFqT.sum_choose_gcd_le_choose (rootPoly_squarefree hnd) rfl
      (by rw [rootPoly_roots, rootPoly_natDegree]) (α := α)
      ((Polynomial.mem_roots (rootPoly_monic αs).ne_zero).1 (by rw [rootPoly_roots]; exact hα))
      f t (s.image fun x => coeffPoly x.1)
      (by
        intro h hh
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hh
        exact ⟨coeffPoly_degree_lt _, by rw [natDegree_gcd_eq_card_badRoots hnd]; exact x.2⟩)
    rw [rootPoly_natDegree] at key
    refine (Finset.sum_congr rfl fun x _ => ?_).trans_le
      ((Finset.sum_image (fun x _ y _ h => Subtype.ext (coeffPoly_injective h))).ge.trans key)
    show _ = _
    rw [natDegree_gcd_eq_card_badRoots hnd]

/-- `H^i_c(Spec k, L_1)` for `k` algebraically closed: `U_1 = Spec k`, `L_1 ≅ Λ` (lisse sheaf with
trivial `π₁`), compactification = identity (see `Kummer.finrank_Hc_one_le`). -/
theorem finrank_Hc_one [IsAlgClosed k] (hk : ringChar k ≠ 2) (i : ℤ) :
    Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (1 : MvPolynomial (Fin 0) k) hk i) ≤
      if i = 0 then 1 else 0 :=
  Kummer.finrank_Hc_one_le ℓ hk i

/-- **The case `t = 0`**: `U_{f,0}` is `Spec k` (if `f` vanishes at no root) or empty, so
`H^i_c` vanishes for `i ≠ 0` and has dimension `≤ 1` for `i = 0`. -/
theorem hc_pencilNorm_bounds_zero [IsAlgClosed k] (hk : ringChar k ≠ 2)
    (αs : Multiset k) (f : Polynomial k) (i : ℤ) :
    Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (fibrePoly (pencilNorm αs f 0) 0) hk i) ≤
      if i = 0 then 1 else 0 := by
  set G := fibrePoly (pencilNorm αs f 0) 0 with hG
  have hGc : G = MvPolynomial.C (MvPolynomial.constantCoeff G) :=
    MvPolynomial.eq_C_of_isEmpty G
  by_cases hc : MvPolynomial.constantCoeff G = 0
  · have h0 : G = 0 := by rw [hGc, hc, map_zero]
    rw [h0]
    haveI := subsingleton_Hc_zero ℓ hk (n := 0) i
    simp [Module.finrank_zero_of_subsingleton]
  · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (MvPolynomial.constantCoeff G) (n := 2)
      (by norm_num)
    obtain ⟨e⟩ := Kummer.Hc_nonempty_iso_smul ℓ (1 : MvPolynomial (Fin 0) k) hk
      (MvPolynomial.constantCoeff G) ⟨d, by rw [← hd]; ring⟩ hc i
    have h1 : (MvPolynomial.constantCoeff G) • (1 : MvPolynomial (Fin 0) k) = G := by
      rw [MvPolynomial.smul_eq_C_mul, mul_one, ← hGc]
    rw [h1] at e
    rw [← LinearEquiv.finrank_eq e.toLinearEquiv]
    exact finrank_Hc_one hk i

/-- Pascal: `binom(d-2, t-1) ≤ binom(d-1, t)` for `1 ≤ t < d`. -/
theorem choose_sub_two_le {d t : ℕ} (ht : 1 ≤ t) (hd : t < d) :
    (d - 2).choose (t - 1) ≤ (d - 1).choose t := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 2 := ⟨d - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
  have : a + 2 - 1 = a + 1 := by omega
  rw [this, Nat.choose_succ_succ]
  simp

/-- Dimension bounds for the product of Milnor fibre cohomologies at the bad points
(`t ≥ 1`): vanishing outside `{t-1, t}`, dimension `≤ r` in degree `t-1` and `≤ 2r` in degree `t`,
where `r = binom(m-1, t)`. -/
theorem finrank_pencil_D_le [IsAlgClosed k] (F₀ : Type*) [Field F₀] [Finite F₀] [Algebra F₀ k] [Algebra.IsAlgebraic F₀ k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ}
    (ht : 1 ≤ t) (mc : ∀ h₀ : BadSet αs f t, Kummer.MilnorChoice t (badPoint h₀.1)) (i : ℤ) :
    (i ≠ (t : ℤ) - 1 → i ≠ t →
      Module.finrank (ZMod ℓ) (∀ h₀ : BadSet αs f t, Kummer.Hmil ℓ hk (pencilNorm αs f t) (mc h₀) i) = 0) ∧
    (i = (t : ℤ) - 1 →
      Module.finrank (ZMod ℓ) (∀ h₀ : BadSet αs f t, Kummer.Hmil ℓ hk (pencilNorm αs f t) (mc h₀) i) ≤
        (Multiset.card αs - 1).choose t) ∧
    (i = t →
      Module.finrank (ZMod ℓ) (∀ h₀ : BadSet αs f t, Kummer.Hmil ℓ hk (pencilNorm αs f t) (mc h₀) i) ≤
        2 * (Multiset.card αs - 1).choose t) := by
  haveI : NeZero (ℓ : k) := ⟨hℓK.ne_zero⟩
  haveI := finite_badSet hnd f t
  haveI : ∀ h₀ : BadSet αs f t, Module.Finite (ZMod ℓ)
      (Kummer.Hmil ℓ hk (pencilNorm αs f t) (mc h₀) i) := fun h₀ =>
    finite_hmil_bad (ℓ := ℓ) hℓ2 hℓK hk hnd f h₀.1 h₀.2 (mc h₀) i
  letI : Fintype (BadSet αs f t) := Fintype.ofFinite _
  simp only [Module.finrank_pi_fintype]
  have hsum := sum_choose_badSet_le hnd f t Finset.univ
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · apply Finset.sum_eq_zero
    intro h₀ _
    haveI := (milnorFibre_bounds (ℓ := ℓ) F₀ hℓ2 hℓK hk hnd f ht h₀.1 h₀.2 (mc h₀) i).1 h1 h2
    exact Module.finrank_zero_of_subsingleton
  · calc _ ≤ ∑ h₀ : BadSet αs f t, (Multiset.card (badRoots αs f h₀.1) - 1).choose t := by
          apply Finset.sum_le_sum
          intro h₀ _
          exact ((milnorFibre_bounds (ℓ := ℓ) F₀ hℓ2 hℓK hk hnd f ht h₀.1 h₀.2 (mc h₀) i).2.1 h1).trans
            (choose_sub_two_le ht h₀.2)
      _ ≤ _ := hsum
  · calc _ ≤ ∑ h₀ : BadSet αs f t, 2 * (Multiset.card (badRoots αs f h₀.1) - 1).choose t := by
          apply Finset.sum_le_sum
          intro h₀ _
          have := (milnorFibre_bounds (ℓ := ℓ) F₀ hℓ2 hℓK hk hnd f ht h₀.1 h₀.2 (mc h₀) i).2.2 h1
          have := choose_sub_two_le ht h₀.2
          omega
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hsum

/-- **N1-geom: the main cohomological estimate** (Sawin–Shusterman, proof of Theorem 2.1, in the
form `h^i_c(U_{f,t}, L) = 0` for `i ∉ {t, t+1}` and `≤ 2 binom(m-1, t)` for `i ∈ {t, t+1}`). -/
theorem hc_pencilNorm_bounds [IsAlgClosed k] (F₀ : Type*) [Field F₀] [Finite F₀] [Algebra F₀ k] [Algebra.IsAlgebraic F₀ k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ}
    (htd : t ≤ Multiset.card αs) (i : ℤ) :
    Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (fibrePoly (pencilNorm αs f t) 0) hk i) ≤
      if i = t then 2 * (Multiset.card αs - 1).choose t
        else if i = (t : ℤ) + 1 then 2 * (Multiset.card αs - 1).choose t else 0 := by
  haveI : NeZero (ℓ : k) := ⟨hℓK.ne_zero⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have := hc_pencilNorm_bounds_zero (ℓ := ℓ) hk αs f i
    by_cases h0 : i = 0
    · subst h0; simpa using this.trans (by simp)
    · have : i ≠ ((0 : ℕ) : ℤ) + 1 ∨ i = 1 := by omega
      by_cases h1 : i = ((0 : ℕ) : ℤ) + 1
      · simp only [Nat.cast_zero, zero_add] at h1 ⊢
        rw [if_neg (by omega), if_pos h1]
        have := hc_pencilNorm_bounds_zero (ℓ := ℓ) hk αs f i
        rw [if_neg (by omega)] at this
        omega
      · have := hc_pencilNorm_bounds_zero (ℓ := ℓ) hk αs f i
        rw [if_neg (by omega)] at this
        rw [if_neg (by simpa using h0), if_neg h1]
        exact this
  · let mc : ∀ h₀ : BadSet αs f t, Kummer.MilnorChoice t (badPoint h₀.1) :=
      fun h₀ => (Kummer.nonempty_milnorChoice t _).some
    obtain ⟨L⟩ := exists_longExactAb_pencil (ℓ := ℓ) hℓ2 hk hℓK hnd f htd mc
    haveI := finite_badSet hnd f t
    letI : Fintype (BadSet αs f t) := Fintype.ofFinite _
    have hB := hc_rootsNorm_one (ℓ := ℓ) F₀ hℓ2 hℓK hk hnd htd
    haveI := (L.finrank_D_le (ℓ := ℓ) (i - 1)).1
    have key := L.finrank_A_succ_le (ℓ := ℓ) (i - 1)
    have hD := finrank_pencil_D_le (ℓ := ℓ) F₀ hℓ2 hℓK hk hnd f ht mc (i - 1)
    have hB' := hB (i - 1 + 1)
    have e : i - 1 + 1 = i := by omega
    rw [e] at key hB'
    have hBf : i ≠ t → Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i) = 0 := by
      intro h; haveI := hB'.1 h; exact Module.finrank_zero_of_subsingleton
    have hr := key.2
    split_ifs with h1 h2
    · have := hB'.2 h1
      have := hD.2.1 (by omega)
      omega
    · have := hD.2.2 (by omega)
      have := hBf (by omega)
      omega
    · have := hD.1 (by omega) (by omega)
      have := hBf (by omega)
      omega

end LocalModel
end ChowlaDraft
