module

public import LeanEval.Ore.Sporadic.MLoc.G27.Sylow

/-!
# H_27b: Sylow argument in `N = ρ⁻¹⟨ρ h'⟩`

Pure group theory.  `ρ : G →* H`, `Q ⊴ G` a normal Sylow `p`-subgroup of `ker ρ` (`p = 3`),
`h' ∈ G` with `ρ h'` of order 9 and `h'⁹ ∈ Q`.  Every 3-element `g''` with `ρ g'' = ρ h'` is
conjugate in `G` to an element of `h' Q`.
-/

public section

open scoped Pointwise

namespace CFSG.LeanEval.Ore.M.G27

variable {G H : Type*} [Group G] [Finite G] [Group H]

theorem card_comap_zpowers (ρ : G →* H) (h' : G) :
    Nat.card ((Subgroup.zpowers (ρ h')).comap ρ) = Nat.card ρ.ker * orderOf (ρ h') := by
  set N := (Subgroup.zpowers (ρ h')).comap ρ with hN
  let f : N →* H := ρ.comp N.subtype
  have hrange : f.range = Subgroup.zpowers (ρ h') := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      refine ⟨⟨h' ^ i, ?_⟩, by simp [f]⟩
      rw [hN, Subgroup.mem_comap, map_zpow]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  have hker : f.ker = ρ.ker.subgroupOf N := by
    ext x; simp [f, MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  have hle : ρ.ker ≤ N := fun x hx => by
    rw [hN, Subgroup.mem_comap, MonoidHom.mem_ker.1 hx]; exact one_mem _
  have h1 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker, hrange, Nat.card_zpowers, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at h1
  exact h1.symm

theorem card_sup_zpowers (ρ : G →* H) (Q : Subgroup G) [Q.Normal] (hQ : Q ≤ ρ.ker) (h' : G)
    (hu : orderOf (ρ h') = 9) (hh9 : h' ^ 9 ∈ Q) :
    Nat.card (Q ⊔ Subgroup.zpowers h' : Subgroup G) = Nat.card Q * 9 := by
  set K : Subgroup G := Q ⊔ Subgroup.zpowers h' with hK
  let f : K →* H := ρ.comp K.subtype
  have hmem : ∀ y ∈ K, ∃ q ∈ Q, ∃ i : ℤ, y = q * h' ^ i := by
    intro y hy
    obtain ⟨q, hq, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hy
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    exact ⟨q, hq, i, rfl⟩
  have hrange : f.range = Subgroup.zpowers (ρ h') := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨q, hq, i, hy⟩ := hmem y y.2
      have : f y = (ρ h') ^ i := by
        show ρ (y : G) = _
        rw [hy, map_mul, map_zpow, MonoidHom.mem_ker.1 (hQ hq), one_mul]
      rw [this]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
    · intro hx
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      exact ⟨⟨h' ^ i, Subgroup.mem_sup_right (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)⟩,
        by simp [f]⟩
  have hker : f.ker = Q.subgroupOf K := by
    ext y
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro hy
      obtain ⟨q, hq, i, hyi⟩ := hmem y y.2
      have h1 : (ρ h') ^ i = 1 := by
        have : ρ (y : G) = 1 := hy
        rwa [hyi, map_mul, map_zpow, MonoidHom.mem_ker.1 (hQ hq), one_mul] at this
      have h2 : ((9 : ℕ) : ℤ) ∣ i := by
        have := orderOf_dvd_iff_zpow_eq_one.2 h1
        rwa [hu] at this
      obtain ⟨m, rfl⟩ := h2
      have : h' ^ ((9 : ℕ) * m : ℤ) ∈ Q := by
        rw [zpow_mul, zpow_natCast]
        exact Subgroup.zpow_mem _ hh9 _
      rw [hyi]
      exact Subgroup.mul_mem _ hq this
    · intro hy
      exact MonoidHom.mem_ker.1 (hQ hy)
  have h1 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker, hrange, Nat.card_zpowers, hu, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : Q ≤ K)).toEquiv] at h1
  exact h1.symm

theorem conj_into_coset (ρ : G →* H) (Q : Subgroup G) [Q.Normal] (hQ : Q ≤ ρ.ker) {a : ℕ}
    (hQcard : Nat.card Q = 3 ^ a) (hker : (Nat.card ρ.ker).factorization 3 = a) (h' g'' : G)
    (hg'' : IsPGroup 3 (Subgroup.zpowers g'')) (hρ : ρ g'' = ρ h')
    (hu9 : (ρ h') ^ 9 = 1) (hu3 : (ρ h') ^ 3 ≠ 1) (hh9 : h' ^ 9 ∈ Q) :
    ∃ n : G, ∃ q ∈ Q, n * g'' * n⁻¹ = h' * q := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hu : orderOf (ρ h') = 9 := by
    have := orderOf_eq_prime_pow (p := 3) (n := 1) (x := ρ h') (by simpa using hu3) (by simpa using hu9)
    simpa using this
  set N : Subgroup G := (Subgroup.zpowers (ρ h')).comap ρ with hN
  set K : Subgroup G := Q ⊔ Subgroup.zpowers h' with hK
  have hcardN : Nat.card N = Nat.card ρ.ker * 9 := by
    rw [hN, card_comap_zpowers, hu]
  have hKN : K ≤ N := by
    refine sup_le ?_ ?_
    · intro x hx
      rw [hN, Subgroup.mem_comap, MonoidHom.mem_ker.1 (hQ hx)]; exact one_mem _
    · rw [Subgroup.zpowers_le]
      rw [hN, Subgroup.mem_comap]; exact Subgroup.mem_zpowers _
  have hcardK : Nat.card K = 3 ^ (a + 2) := by
    rw [hK, card_sup_zpowers ρ Q hQ h' hu hh9, hQcard, pow_add]; norm_num
  have hfacN : (Nat.card N).factorization 3 = a + 2 := by
    have hne : Nat.card ρ.ker ≠ 0 := Nat.card_pos.ne'
    rw [hcardN, Nat.factorization_mul hne (by norm_num), Finsupp.add_apply, hker]
    have : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [this, Nat.prime_three.factorization_pow]
    simp
  haveI : Finite N := inferInstance
  let P : Sylow 3 N := Sylow.ofCard (K.subgroupOf N) (by
    rw [hfacN, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKN).toEquiv, hcardK])
  have hgN : g'' ∈ N := by
    rw [hN, Subgroup.mem_comap, hρ]; exact Subgroup.mem_zpowers _
  obtain ⟨k, hk⟩ : ∃ k, g'' ^ (3 ^ k) = 1 := by
    obtain ⟨k, hk⟩ := hg'' ⟨g'', Subgroup.mem_zpowers g''⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hs : IsPGroup 3 (Subgroup.zpowers (⟨g'', hgN⟩ : N)) :=
    isPGroup_zpowers_of_pow (k := k) (Subtype.ext (by simpa using hk))
  obtain ⟨n, hn⟩ := exists_conj_mem_sylow_pgroup P hs
  have hnK : ((n : G) * g'' * (n : G)⁻¹) ∈ K := by
    have : (n * ⟨g'', hgN⟩ * n⁻¹ : N) ∈ K.subgroupOf N := hn
    exact this
  have hnρ : ρ (n : G) ∈ Subgroup.zpowers (ρ h') := n.2
  have hz : ρ ((n : G) * g'' * (n : G)⁻¹) = ρ h' := by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hnρ
    rw [map_mul, map_mul, map_inv, hρ, ← hj]
    group
  obtain ⟨q, hq, w, hw, hzq⟩ := Subgroup.mem_sup_of_normal_left.mp hnK
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
  have h1 : (ρ h') ^ (i - 1) = 1 := by
    have : ρ (q * h' ^ i) = ρ h' := by rw [hzq]; exact hz
    rw [map_mul, map_zpow, MonoidHom.mem_ker.1 (hQ hq), one_mul] at this
    rw [zpow_sub_one, this]; group
  have h2 : ((9 : ℕ) : ℤ) ∣ i - 1 := by
    have := orderOf_dvd_iff_zpow_eq_one.2 h1
    rwa [hu] at this
  obtain ⟨m, hm⟩ := h2
  have hi : i = 1 + 9 * m := by push_cast at hm; omega
  refine ⟨(n : G), (h'⁻¹ * q * h') * (h' ^ 9) ^ m, ?_, ?_⟩
  · refine Subgroup.mul_mem _ ?_ (Subgroup.zpow_mem _ hh9 _)
    exact (Subgroup.Normal.conj_mem inferInstance q hq h'⁻¹) |> fun h => by simpa using h
  · rw [← hzq, hi, zpow_add, zpow_one, ← zpow_natCast, ← zpow_mul]
    group

end CFSG.LeanEval.Ore.M.G27
