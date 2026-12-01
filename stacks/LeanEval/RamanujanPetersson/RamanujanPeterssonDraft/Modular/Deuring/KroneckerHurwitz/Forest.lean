module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.KroneckerHurwitz.Weights

set_option maxSynthPendingDepth 3

/-!
# Kronecker–Hurwitz: the Calkin–Wilf forest

The set `S N = {x : k, j > 0, kq - jp + j² = N}` is partitioned into the roots (`k = j`) and the
images of `S N` under the two injective maps `c1`, `c2`.  Together with the local identity this
gives `∑ G = ∑_{roots} kap` without any tree induction.
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Function

structure Pt where
  p : ℤ
  q : ℤ
  k : ℤ
  j : ℤ
  deriving DecidableEq

@[ext] theorem Pt.ext' {x y : Pt} (h1 : x.p = y.p) (h2 : x.q = y.q) (h3 : x.k = y.k)
    (h4 : x.j = y.j) : x = y := by
  cases x; cases y; simp_all

/-- The determinant `kq - jp + j²`. -/
def Pt.det (x : Pt) : ℤ := x.k * x.q - x.j * x.p + x.j ^ 2

def S (N : ℤ) : Set Pt := {x | 0 < x.k ∧ 0 < x.j ∧ x.det = N}

def R (N : ℤ) : Set Pt := {x | x ∈ S N ∧ x.k = x.j}

def c1 (x : Pt) : Pt := ⟨x.p + x.k, x.p - x.j + x.q, x.k, x.k + x.j⟩

def c2 (x : Pt) : Pt := ⟨x.p + x.q, x.q, x.k + x.j, x.j⟩

theorem c1_injective : Injective c1 := by
  intro x y h
  simp only [c1, Pt.mk.injEq] at h
  apply Pt.ext' <;> omega

theorem c2_injective : Injective c2 := by
  intro x y h
  simp only [c2, Pt.mk.injEq] at h
  apply Pt.ext' <;> omega

theorem c1_mem {N : ℤ} {x : Pt} (hx : x ∈ S N) : c1 x ∈ S N := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨by simpa [c1] using h1, by simp [c1]; omega, ?_⟩
  simp only [Pt.det, c1] at h3 ⊢
  linear_combination h3

theorem c2_mem {N : ℤ} {x : Pt} (hx : x ∈ S N) : c2 x ∈ S N := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨by simp [c2]; omega, by simpa [c2] using h2, ?_⟩
  simp only [Pt.det, c2] at h3 ⊢
  linear_combination h3

theorem S_eq (N : ℤ) : S N = R N ∪ (c1 '' S N ∪ c2 '' S N) := by
  ext x
  simp only [Set.mem_union, Set.mem_image, R, Set.mem_setOf_eq]
  constructor
  · intro hx
    obtain ⟨h1, h2, h3⟩ := hx
    rcases lt_trichotomy x.k x.j with h | h | h
    · right; left
      refine ⟨⟨x.p - x.k, x.q - x.p + x.j, x.k, x.j - x.k⟩, ⟨h1, by simp; omega, ?_⟩, ?_⟩
      · simp only [Pt.det] at h3 ⊢; linear_combination h3
      · apply Pt.ext' <;> simp [c1] <;> omega
    · left; exact ⟨⟨h1, h2, h3⟩, h⟩
    · right; right
      refine ⟨⟨x.p - x.q, x.q, x.k - x.j, x.j⟩, ⟨by simp; omega, h2, ?_⟩, ?_⟩
      · simp only [Pt.det] at h3 ⊢; linear_combination h3
      · apply Pt.ext' <;> simp [c2]
  · rintro (⟨hx, _⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact hx
    · exact c1_mem hy
    · exact c2_mem hy

theorem disj_R (N : ℤ) : Disjoint (R N) (c1 '' S N ∪ c2 '' S N) := by
  rw [Set.disjoint_left]
  rintro x ⟨⟨h1, h2, h3⟩, hkj⟩ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · simp [c1] at hkj; have := hy.2.1; omega
  · simp [c2] at hkj; have := hy.1; omega

theorem disj_c (N : ℤ) : Disjoint (c1 '' S N) (c2 '' S N) := by
  rw [Set.disjoint_left]
  rintro x ⟨y, hy, rfl⟩ ⟨z, hz, h⟩
  simp only [c1, c2, Pt.mk.injEq] at h
  have := hy.1; have := hy.2.1; have := hz.1; have := hz.2.1
  omega

/-- Restricting a finsum to a smaller set containing all the support. -/
theorem finsum_mem_subset' {α M : Type*} [AddCommMonoid M] {f : α → M} {s t : Set α}
    (hts : t ⊆ s) (h : s ∩ support f ⊆ t) : ∑ᶠ x ∈ t, f x = ∑ᶠ x ∈ s, f x := by
  rw [← finsum_mem_inter_support f s, ← finsum_mem_inter_support f t]
  have : t ∩ support f = s ∩ support f := by
    ext x
    exact ⟨fun hx => ⟨hts hx.1, hx.2⟩, fun hx => ⟨h hx, hx.2⟩⟩
  rw [this]

theorem finsum_mem_add_distrib' {α M : Type*} [AddCommMonoid M] {f g : α → M} {s : Set α}
    (hf : (s ∩ support f).Finite) (hg : (s ∩ support g).Finite) :
    ∑ᶠ x ∈ s, (f x + g x) = ∑ᶠ x ∈ s, f x + ∑ᶠ x ∈ s, g x := by
  set t : Set α := s ∩ support f ∪ s ∩ support g with ht
  have hts : t ⊆ s := Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have htf : t.Finite := hf.union hg
  rw [← finsum_mem_subset' (f := fun x => f x + g x) hts, ← finsum_mem_subset' (f := f) hts,
    ← finsum_mem_subset' (f := g) hts]
  · exact finsum_mem_add_distrib htf
  · intro x hx; exact Or.inr ⟨hx.1, hx.2⟩
  · intro x hx; exact Or.inl ⟨hx.1, hx.2⟩
  · intro x hx
    by_cases h : f x = 0
    · right; refine ⟨hx.1, fun hg0 => hx.2 ?_⟩; simp [h, hg0]
    · left; exact ⟨hx.1, h⟩

/-- **Calkin–Wilf summation.** -/
theorem cw_sum (N : ℤ) (φ : Pt → ℚ) (hφ : (S N ∩ support φ).Finite) :
    ∑ᶠ x ∈ S N, φ x = ∑ᶠ x ∈ R N, φ x + (∑ᶠ x ∈ S N, φ (c1 x) + ∑ᶠ x ∈ S N, φ (c2 x)) := by
  have hR : (R N ∩ support φ).Finite :=
    hφ.subset (fun x hx => ⟨hx.1.1, hx.2⟩)
  have h1 : (c1 '' S N ∩ support φ).Finite :=
    hφ.subset (fun x hx => by obtain ⟨⟨y, hy, rfl⟩, h⟩ := hx; exact ⟨c1_mem hy, h⟩)
  have h2 : (c2 '' S N ∩ support φ).Finite :=
    hφ.subset (fun x hx => by obtain ⟨⟨y, hy, rfl⟩, h⟩ := hx; exact ⟨c2_mem hy, h⟩)
  have hU : ((c1 '' S N ∪ c2 '' S N) ∩ support φ).Finite := by
    rw [Set.union_inter_distrib_right]; exact h1.union h2
  conv_lhs => rw [S_eq N]
  rw [finsum_mem_union' (disj_R N) hR hU, finsum_mem_union' (disj_c N) h1 h2,
    finsum_mem_image (c1_injective.injOn), finsum_mem_image (c2_injective.injOn)]

end RamanujanPetersson.KH
