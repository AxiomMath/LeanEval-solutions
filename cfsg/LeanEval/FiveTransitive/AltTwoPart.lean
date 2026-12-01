module

public import LeanEval.FiveTransitive.AltDC
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Group.Pointwise.Set.Card

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction Set
open scoped Pointwise

variable {m : ℕ}

private lemma ncard_inter_smul_left (u : Perm (Fin m)) (t A : Set (Fin m)) :
    (t ∩ u • A).ncard = (u⁻¹ • t ∩ A).ncard := by
  have : t ∩ u • A = u • (u⁻¹ • t ∩ A) := by
    rw [Set.smul_set_inter, smul_inv_smul]
  rw [this, Set.ncard_smul_set]

/-- the invariant: `(m |t ∩ g t| - |t|²)²`. -/
private noncomputable def psi (t : Set (Fin m)) (g : Perm (Fin m)) : ℤ :=
  ((m : ℤ) * (t ∩ g • t).ncard - (t.ncard : ℤ) * t.ncard) ^ 2

private lemma ncard_compl_inter (t A : Set (Fin m)) (hA : A.ncard = t.ncard) :
    (tᶜ ∩ A).ncard = t.ncard - (t ∩ A).ncard := by
  have h1 : tᶜ ∩ A = A \ (t ∩ A) := by
    ext x; simp only [mem_inter_iff, mem_compl_iff, mem_diff]; tauto
  rw [h1, Set.ncard_diff (by intro x hx; exact hx.2) (Set.toFinite _), hA]

private lemma ncard_inter_le (t A : Set (Fin m)) : (t ∩ A).ncard ≤ A.ncard :=
  Set.ncard_le_ncard inter_subset_right (Set.toFinite _)

private lemma psi_mul_left {K : Subgroup (Perm (Fin m))} {t : Set (Fin m)}
    (hK : ∀ g ∈ K, g • t = t ∨ (g • t = tᶜ ∧ m = 2 * t.ncard)) {u : Perm (Fin m)} (hu : u ∈ K)
    (g : Perm (Fin m)) : psi t (u * g) = psi t g := by
  unfold psi
  rw [mul_smul, ncard_inter_smul_left]
  rcases hK u⁻¹ (K.inv_mem hu) with h | ⟨h, hm⟩
  · rw [h]
  · rw [h, ncard_compl_inter t (g • t) (by rw [Set.ncard_smul_set])]
    have hle := ncard_inter_le t (g • t)
    rw [Set.ncard_smul_set] at hle
    rw [Nat.cast_sub hle]
    have hm' : (m : ℤ) = 2 * t.ncard := by exact_mod_cast hm
    rw [hm']
    ring

private lemma psi_mul_right {K : Subgroup (Perm (Fin m))} {t : Set (Fin m)}
    (hK : ∀ g ∈ K, g • t = t ∨ (g • t = tᶜ ∧ m = 2 * t.ncard)) {u : Perm (Fin m)} (hu : u ∈ K)
    (g : Perm (Fin m)) : psi t (g * u) = psi t g := by
  unfold psi
  rw [mul_smul]
  rcases hK u hu with h | ⟨h, hm⟩
  · rw [h]
  · rw [h]
    have : t ∩ g • tᶜ = t \ (t ∩ g • t) := by
      ext x
      simp only [mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, mem_compl_iff, mem_diff]
      tauto
    rw [this, Set.ncard_diff (by intro x hx; exact hx.1) (Set.toFinite _)]
    have hle : (t ∩ g • t).ncard ≤ t.ncard := Set.ncard_le_ncard inter_subset_left (Set.toFinite _)
    rw [Nat.cast_sub hle]
    have hm' : (m : ℤ) = 2 * t.ncard := by exact_mod_cast hm
    rw [hm']
    ring

private lemma psi_dc {K : Subgroup (Perm (Fin m))} {t : Set (Fin m)}
    (hK : ∀ g ∈ K, g • t = t ∨ (g • t = tᶜ ∧ m = 2 * t.ncard)) {g₁ g₂ : Perm (Fin m)}
    {k₁ k₂ : Perm (Fin m)} (h₁ : k₁ ∈ K) (h₂ : k₂ ∈ K) (e : g₂ = k₁ * g₁ * k₂) :
    psi t g₂ = psi t g₁ := by
  rw [e, psi_mul_right hK h₂, psi_mul_left hK h₁]

private lemma core {K : Subgroup (Perm (Fin m))} (hm : 12 ≤ m)
    (hKA : K ≤ alternatingGroup (Fin m)) (hDC : AltDC K) (t : Set (Fin m))
    (h2 : 2 ≤ t.ncard) (hkm : 2 * t.ncard ≤ m)
    (hK : ∀ g ∈ K, g • t = t ∨ (g • t = tᶜ ∧ m = 2 * t.ncard)) : False := by
  classical
  have hcompl : t.ncard + tᶜ.ncard = m := by
    have := Set.ncard_add_ncard_compl t
    simpa using this
  obtain ⟨u, u', hu, hu', huu'⟩ := (Set.one_lt_ncard_iff (Set.toFinite t)).mp (by omega)
  obtain ⟨v, v', hv, hv', hvv'⟩ := (Set.one_lt_ncard_iff (Set.toFinite tᶜ)).mp (by omega)
  have hvt : v ∉ t := hv
  have hv't : v' ∉ t := hv'
  have huv : u ≠ v := fun h => hvt (h ▸ hu)
  have hu'v : u' ≠ v := fun h => hvt (h ▸ hu')
  have hu'v' : u' ≠ v' := fun h => hv't (h ▸ hu')
  have huv' : u ≠ v' := fun h => hv't (h ▸ hu)
  -- the two permutations
  let g₁ : Perm (Fin m) := swap u v * swap v v'
  let g₂ : Perm (Fin m) := swap u v * swap u' v'
  have hg₁A : g₁ ∈ alternatingGroup (Fin m) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp only [g₁, Perm.sign_mul, Perm.sign_swap huv, Perm.sign_swap hvv']
    decide
  have hg₂A : g₂ ∈ alternatingGroup (Fin m) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp only [g₂, Perm.sign_mul, Perm.sign_swap huv, Perm.sign_swap hu'v']
    decide
  have hinv₁ : ∀ x, g₁⁻¹ • x = swap v v' (swap u v x) := by
    intro x; simp [g₁, mul_inv_rev, Perm.smul_def]
  have hinv₂ : ∀ x, g₂⁻¹ • x = swap u' v' (swap u v x) := by
    intro x; simp [g₂, mul_inv_rev, Perm.smul_def]
  have h1 : t ∩ g₁ • t = t \ {u} := by
    ext x
    simp only [mem_inter_iff, mem_diff, mem_singleton_iff, Set.mem_smul_set_iff_inv_smul_mem,
      hinv₁]
    constructor
    · rintro ⟨hx, hx'⟩
      refine ⟨hx, ?_⟩
      rintro rfl
      simp [swap_apply_left, swap_apply_left] at hx'
      exact hv't hx'
    · rintro ⟨hx, hxu⟩
      have hxv : x ≠ v := fun h => hvt (h ▸ hx)
      have hxv' : x ≠ v' := fun h => hv't (h ▸ hx)
      rw [swap_apply_of_ne_of_ne hxu hxv, swap_apply_of_ne_of_ne hxv hxv']
      exact ⟨hx, hx⟩
  have h2' : t ∩ g₂ • t = t \ {u, u'} := by
    ext x
    simp only [mem_inter_iff, mem_diff, mem_insert_iff, mem_singleton_iff,
      Set.mem_smul_set_iff_inv_smul_mem, hinv₂]
    constructor
    · rintro ⟨hx, hx'⟩
      refine ⟨hx, ?_⟩
      rintro (rfl | rfl)
      · rw [swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hu'v) hvv'] at hx'
        exact hvt hx'
      · rw [swap_apply_of_ne_of_ne (Ne.symm huu') hu'v, swap_apply_left] at hx'
        exact hv't hx'
    · rintro ⟨hx, hxu⟩
      push Not at hxu
      have hxv : x ≠ v := fun h => hvt (h ▸ hx)
      have hxv' : x ≠ v' := fun h => hv't (h ▸ hx)
      rw [swap_apply_of_ne_of_ne hxu.1 hxv, swap_apply_of_ne_of_ne hxu.2 hxv']
      exact ⟨hx, hx⟩
  have hj₁ : (t ∩ g₁ • t).ncard + 1 = t.ncard := by
    rw [h1, Set.ncard_diff_singleton_of_mem hu]
    omega
  have hj₂ : (t ∩ g₂ • t).ncard + 2 = t.ncard := by
    rw [h2', Set.ncard_diff (by intro x hx; rcases hx with rfl | rfl <;> assumption)
      (Set.toFinite _), Set.ncard_pair huu']
    omega
  have hn₁ : g₁ ∉ K := by
    intro hg
    rcases hK g₁ hg with h | ⟨h, -⟩
    · rw [h, Set.inter_self] at hj₁; omega
    · rw [h, Set.inter_compl_self, Set.ncard_empty] at hj₁; omega
  have hn₂ : g₂ ∉ K := by
    intro hg
    rcases hK g₂ hg with h | ⟨h, hm2⟩
    · rw [h, Set.inter_self] at hj₂; omega
    · rw [h, Set.inter_compl_self, Set.ncard_empty] at hj₂; omega
  obtain ⟨k₁, hk₁, k₂, hk₂, e⟩ := hDC g₁ hg₁A g₂ hg₂A hn₁ hn₂
  have hpsi := psi_dc hK hk₁ hk₂ e
  unfold psi at hpsi
  have a1 : ((t ∩ g₁ • t).ncard : ℤ) = t.ncard - 1 := by omega
  have a2 : ((t ∩ g₂ • t).ncard : ℤ) = t.ncard - 2 := by omega
  rw [a1, a2] at hpsi
  have hmZ : (12 : ℤ) ≤ m := by exact_mod_cast hm
  have hkZ : (2 : ℤ) ≤ t.ncard := by exact_mod_cast h2
  have hkm' : 2 * (t.ncard : ℤ) ≤ m := by exact_mod_cast hkm
  have hfac : (m : ℤ) * ((m : ℤ) * (2 * t.ncard - 3) - 2 * t.ncard ^ 2) = 0 := by
    nlinarith [hpsi]
  have hfac2 : (m : ℤ) * (2 * t.ncard - 3) - 2 * t.ncard ^ 2 = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · omega
    · exact h
  generalize (t.ncard : ℤ) = k at *
  rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | h4
  · nlinarith
  · nlinarith
  · nlinarith

/-- A subgroup of `A_m` stabilising `t` (or swapping `t` and `tᶜ` when `m = 2|t|`) and
satisfying `AltDC` cannot exist when `2 ≤ |t| ≤ m - 2`. -/
theorem AltDC.twoPart (hm : 12 ≤ m) {K : Subgroup (Perm (Fin m))}
    (hKA : K ≤ alternatingGroup (Fin m)) (hDC : AltDC K) (t : Set (Fin m))
    (h2 : 2 ≤ t.ncard) (hm2 : t.ncard + 2 ≤ m)
    (hK : ∀ g ∈ K, g • t = t ∨ (g • t = tᶜ ∧ m = 2 * t.ncard)) : False := by
  have hc : t.ncard + tᶜ.ncard = m := by
    have := Set.ncard_add_ncard_compl t
    simpa using this
  by_cases h : 2 * t.ncard ≤ m
  · exact core hm hKA hDC t h2 h hK
  · refine core hm hKA hDC tᶜ (by omega) (by omega) ?_
    intro g hg
    have hcomp : g • tᶜ = (g • t)ᶜ := by
      ext x
      simp [Set.mem_smul_set_iff_inv_smul_mem]
    rw [hcomp]
    rcases hK g hg with h' | ⟨h', hm'⟩
    · left; rw [h']
    · right; refine ⟨by rw [h', compl_compl], by omega⟩

end CFSG.Applications.LeanEval.FiveTransitive
