module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.KroneckerHurwitz.Forest

set_option maxSynthPendingDepth 3

/-!
# Kronecker–Hurwitz: the forest sum identity
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Function

theorem wt_ne_zero {a b c : ℤ} (h : wt a b c ≠ 0) : 0 ≤ a ∧ a ≤ b ∧ b ≤ c := by
  unfold wt at h
  by_contra hc
  exact h (if_neg hc)

theorem kap_ne_zero {a b c : ℤ} (h : kap a c b ≠ 0) : a ≤ b ∧ b ≤ c := by
  unfold kap at h
  by_contra hc
  exact h (if_neg hc)

/-- The weights of the node and its reflected companion. -/
def Gf (x : Pt) : ℚ := wt x.p x.k x.q + wt (x.q - x.k) x.j (x.j - x.p)

/-- The cone weight. -/
def kf (x : Pt) : ℚ := kap x.p x.q x.k

theorem box_finite {N : ℤ} (hN : 1 ≤ N) : (S N ∩ {x | x.p ≤ x.k ∧ x.k ≤ x.q}).Finite := by
  have hfin : ((fun t : ℤ × ℤ × ℤ × ℤ => Pt.mk t.1 t.2.1 t.2.2.1 t.2.2.2) ''
      (Set.Icc (-N) (2 * N) ×ˢ Set.Icc 1 (5 * N ^ 2) ×ˢ Set.Icc 1 (2 * N) ×ˢ
        Set.Icc 1 (2 * N))).Finite :=
    (((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod
      (Set.finite_Icc _ _)))).image _)
  refine hfin.subset ?_
  rintro x ⟨⟨hk, hj, hd⟩, hpk, hkq⟩
  refine ⟨(x.p, x.q, x.k, x.j), ?_, rfl⟩
  simp only [Pt.det] at hd
  have hkk : x.k * x.k ≤ x.k * x.q := by nlinarith
  have hjp : x.j * x.p ≤ x.j * x.k := by nlinarith
  have h1 : x.k ^ 2 + x.j ^ 2 ≤ 2 * N := by nlinarith [sq_nonneg (x.k - x.j)]
  have hk2 : x.k ≤ 2 * N := by nlinarith
  have hj2 : x.j ≤ 2 * N := by nlinarith
  have hp : -N ≤ x.p := by
    by_contra hneg
    rw [not_le] at hneg
    have : x.j * x.p ≤ x.p := by nlinarith
    nlinarith
  have hq : x.q ≤ 5 * N ^ 2 := by
    have : x.k * x.q ≤ N + x.j * x.k := by nlinarith
    nlinarith
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨hp, by omega⟩, ⟨by omega, hq⟩, ⟨by omega, hk2⟩, ⟨by omega, hj2⟩⟩

theorem supp_kf_finite {N : ℤ} (hN : 1 ≤ N) : (S N ∩ support kf).Finite :=
  (box_finite hN).subset (fun x hx => ⟨hx.1, kap_ne_zero hx.2⟩)

theorem supp_Gf_finite {N : ℤ} (hN : 1 ≤ N) : (S N ∩ support Gf).Finite := by
  refine (box_finite hN).subset (fun x hx => ⟨hx.1, ?_⟩)
  obtain ⟨⟨hk, hj, _⟩, hne⟩ := hx
  by_contra hc
  simp only [Set.mem_setOf_eq] at hc
  apply hne
  have h1 : wt x.p x.k x.q = 0 := by
    by_contra h; have := wt_ne_zero h; apply hc; omega
  have h2 : wt (x.q - x.k) x.j (x.j - x.p) = 0 := by
    by_contra h; have := wt_ne_zero h; apply hc; omega
  simp [Gf, h1, h2]

theorem forest_sum {N : ℤ} (hN : 1 ≤ N) : ∑ᶠ x ∈ S N, Gf x = ∑ᶠ x ∈ R N, kf x := by
  have hK := supp_kf_finite hN
  have hG := supp_Gf_finite hN
  have hK1 : (S N ∩ support (fun x => kf (c1 x))).Finite := by
    have hm : Set.MapsTo c1 (S N ∩ support (fun x => kf (c1 x))) (S N ∩ support kf) :=
      fun x hx => ⟨c1_mem hx.1, hx.2⟩
    exact Set.Finite.of_injOn hm c1_injective.injOn hK
  have hK2 : (S N ∩ support (fun x => kf (c2 x))).Finite := by
    have hm : Set.MapsTo c2 (S N ∩ support (fun x => kf (c2 x))) (S N ∩ support kf) :=
      fun x hx => ⟨c2_mem hx.1, hx.2⟩
    exact Set.Finite.of_injOn hm c2_injective.injOn hK
  have hloc : ∑ᶠ x ∈ S N, kf x = ∑ᶠ x ∈ S N, (Gf x + (kf (c1 x) + kf (c2 x))) := by
    refine finsum_mem_congr rfl (fun x hx => ?_)
    obtain ⟨hk, hj, _⟩ := hx
    have := local_id x.p x.q x.k x.j hk hj
    simp only [kf, Gf, c1, c2]
    linarith
  have hsum12 : (S N ∩ support (fun x => kf (c1 x) + kf (c2 x))).Finite :=
    (hK1.union hK2).subset (fun x hx => by
      obtain ⟨hxS, hne⟩ := hx
      by_cases h : kf (c1 x) = 0
      · right; exact ⟨hxS, fun h2 => hne (by simp [h, h2])⟩
      · left; exact ⟨hxS, h⟩)
  rw [finsum_mem_add_distrib' hG hsum12, finsum_mem_add_distrib' hK1 hK2] at hloc
  have hcw := cw_sum N kf hK
  linarith

end RamanujanPetersson.KH
