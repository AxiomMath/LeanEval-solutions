module

public import LeanEval.Ore.Sporadic.MLoc.Split
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms

/-!
# H-split with a normaliser element instead of a centraliser element

`C(t) = ⟨t⟩ × K`, and some `c` with `c t c⁻¹ = t ^ k` (so `c` normalises `C(t)` and `K = [C(t), C(t)]`).
If `|Out K| ≤ 2`, then `c²` acts on `K` as an inner automorphism, so `c² = n s` with `s ∈ K` and
`n ∈ C(K)` scaling `t` by `k²`; L1 then applies.  No explicit element of `C(K)` is needed.
-/

public section

namespace CFSG.LeanEval.Ore.MSplit

attribute [local instance] commutatorElement

open Subgroup CFSG.ComponentClassification.OuterAutomorphisms

theorem exists_inner_sq {X : Type*} [Group X] [Finite X] (hOut : Nat.card (Outer X) ≤ 2)
    (σ : MulAut X) : ∃ s : X, ∀ x, σ (σ x) = s * x * s⁻¹ := by
  let q : Outer X := (QuotientGroup.mk σ : Outer X)
  have hq : q ^ 2 = 1 := by
    have hpos : 0 < Nat.card (Outer X) := Nat.card_pos
    have hpow := pow_card_eq_one' (G := Outer X) (x := q)
    rcases (by omega : Nat.card (Outer X) = 1 ∨ Nat.card (Outer X) = 2) with h | h
    · rw [h, pow_one] at hpow; rw [pow_two, hpow, one_mul]
    · rw [h] at hpow; exact hpow
  have hmem : σ ^ 2 ∈ CFSG.ComponentClassification.OuterAutomorphisms.inner X := by
    have : ((σ ^ 2 : MulAut X) : Outer X) = 1 := by
      rw [QuotientGroup.mk_pow]; exact hq
    exact (QuotientGroup.eq_one_iff _).1 this
  obtain ⟨s, hs⟩ := hmem
  refine ⟨s, fun x => ?_⟩
  have := congrArg (fun f : MulAut X => f x) hs
  simpa [pow_two, MulAut.conj_apply] using this.symm

variable {G : Type*} [Group G]

theorem centralizer_subset_commutatorSet_of_normalizer [Finite G] {t : G} {p : ℕ} (hp : p.Prime)
    (ht : orderOf t = p) (K : Subgroup G) (htK : ∀ k ∈ K, t * k = k * t)
    (hZ : ∀ k ∈ K, (∀ x ∈ K, k * x = x * k) → k = 1)
    (hcard : Nat.card (centralizer ({t} : Set G)) ≤ p * Nat.card K)
    (hOre : ∀ k ∈ K, ∃ a ∈ K, ∃ b ∈ K, ⁅a, b⁆ = k)
    {X : Type*} [Group X] (φ : K ≃* X) (hOut : Nat.card (Outer X) ≤ 2)
    (c : G) (k : ℕ) (hk1 : 1 ≤ k) (hk : Nat.Coprime k p) (hk2 : Nat.Coprime (k * k - 1) p)
    (hc : c * t * c⁻¹ = t ^ k) :
    ∀ g ∈ centralizer ({t} : Set G), g ∈ commutatorSet G := by
  haveI : Finite X := Finite.of_equiv K φ.toEquiv
  have hdecomp := centralizer_eq_pow_mul hp ht K htK hZ hcard
  -- Step A: c normalises C(t)
  obtain ⟨k', hk'⟩ : ∃ k', k * k' % p = 1 := by
    obtain ⟨k', -, hk'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hk hp.one_lt
    exact ⟨k', hk'⟩
  have htk' : (t ^ k) ^ k' = t := by
    rw [← pow_mul, pow_eq_pow_mod _ (show t ^ p = 1 by rw [← ht]; exact pow_orderOf_eq_one t), hk', pow_one]
  have hnorm : ∀ g ∈ centralizer ({t} : Set G), c * g * c⁻¹ ∈ centralizer ({t} : Set G) := by
    intro g hg
    have hg' : g * t = t * g := mem_centralizer_singleton_iff.1 hg
    have h1 : Commute (c * g * c⁻¹) (t ^ k) := by
      rw [← hc]
      show c * g * c⁻¹ * (c * t * c⁻¹) = c * t * c⁻¹ * (c * g * c⁻¹)
      calc c * g * c⁻¹ * (c * t * c⁻¹) = c * (g * t) * c⁻¹ := by group
        _ = c * (t * g) * c⁻¹ := by rw [hg']
        _ = c * t * c⁻¹ * (c * g * c⁻¹) := by group
    have h2 : Commute (c * g * c⁻¹) ((t ^ k) ^ k') := h1.pow_right k'
    rw [htk'] at h2
    exact mem_centralizer_singleton_iff.2 h2.eq
  -- Step B: c normalises K
  have hK : ∀ h ∈ K, c * h * c⁻¹ ∈ K := by
    intro h hh
    obtain ⟨a, ha, b, hb, rfl⟩ := hOre h hh
    have haC : a ∈ centralizer ({t} : Set G) := mem_centralizer_singleton_iff.2 (htK a ha).symm
    have hbC : b ∈ centralizer ({t} : Set G) := mem_centralizer_singleton_iff.2 (htK b hb).symm
    obtain ⟨i, k1, hk1', hx⟩ := hdecomp _ (hnorm a haC)
    obtain ⟨j, k2, hk2', hy⟩ := hdecomp _ (hnorm b hbC)
    have e : c * ⁅a, b⁆ * c⁻¹ = ⁅c * a * c⁻¹, c * b * c⁻¹⁆ := by
      simp only [commutatorElement_def]; group
    rw [e, hx, hy]
    have hti : ∀ x ∈ K, t ^ i * x = x * t ^ i := fun x hx =>
      ((Commute.pow_left (show Commute t x from htK x hx) _)).eq
    have htj : ∀ x ∈ K, t ^ j * x = x * t ^ j := fun x hx =>
      ((Commute.pow_left (show Commute t x from htK x hx) _)).eq
    rw [CFSG.LeanEval.Ore.commutatorElement_mul_mul_of_commute (t ^ i) (t ^ j) k1 k2
      (hti k1 hk1') (hti k2 hk2') (htj k1 hk1') (htj k2 hk2')]
    have h0 : ⁅t ^ i, t ^ j⁆ = 1 := by
      rw [commutatorElement_def]
      have := ((Commute.pow_pow_self t i j)).eq
      rw [this]; group
    rw [h0, one_mul]
    -- ⁅k1, k2⁆ ∈ K
    exact K.mul_mem (K.mul_mem (K.mul_mem hk1' hk2') (K.inv_mem hk1')) (K.inv_mem hk2')
  -- Step C: conjugation by c on K
  let f : K →* K :=
    { toFun := fun h => ⟨c * h * c⁻¹, hK h h.2⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp only [Subgroup.coe_mul]; group }
  have hfi : Function.Injective f := by
    intro x y h
    have := congrArg Subtype.val h
    have h2 : c * (x : G) * c⁻¹ = c * (y : G) * c⁻¹ := this
    exact Subtype.ext (by simpa using h2)
  let σK : K ≃* K := MulEquiv.ofBijective f ⟨hfi, Finite.injective_iff_surjective.1 hfi⟩
  let σX : MulAut X := (φ.symm.trans σK).trans φ
  obtain ⟨sX, hsX⟩ := exists_inner_sq hOut σX
  set s : K := φ.symm sX with hs
  have hσσ : ∀ h : K, σK (σK h) = s * h * s⁻¹ := by
    intro h
    have := hsX (φ h)
    have e1 : σX (φ h) = φ (σK h) := by simp [σX]
    have e2 : σX (φ (σK h)) = φ (σK (σK h)) := by simp [σX]
    rw [e1, e2] at this
    apply φ.injective
    rw [this, map_mul, map_mul, map_inv, hs, MulEquiv.apply_symm_apply]
  have hσσ' : ∀ h ∈ K, c * (c * h * c⁻¹) * c⁻¹ = (s : G) * h * (s : G)⁻¹ := by
    intro h hh
    have hσK : ∀ y : K, ((σK y : K) : G) = c * y * c⁻¹ := fun y => rfl
    have := congrArg Subtype.val (hσσ ⟨h, hh⟩)
    rw [hσK, hσK] at this
    simpa using this
  -- Step D: n = s⁻¹ c²
  set n : G := (s : G)⁻¹ * c * c with hn
  have hnK : ∀ h ∈ K, n * h = h * n := by
    intro h hh
    have h1 := hσσ' h hh
    have h2 : (s : G)⁻¹ * (c * c * h * c⁻¹ * c⁻¹) * (s : G) = h := by
      have : c * c * h * c⁻¹ * c⁻¹ = (s : G) * h * (s : G)⁻¹ := by
        rw [← h1]; group
      rw [this]; group
    calc n * h = (s : G)⁻¹ * c * c * h := rfl
      _ = ((s : G)⁻¹ * (c * c * h * c⁻¹ * c⁻¹) * (s : G)) * ((s : G)⁻¹ * c * c) := by group
      _ = h * n := by rw [h2]
  have hsC : t * (s : G) = (s : G) * t := htK s s.2
  have hconj : n * t * n⁻¹ = t ^ (k * k - 1 + 1) := by
    have e : k * k - 1 + 1 = k * k := by
      have : 1 ≤ k * k := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    rw [e]
    have h1 : c * c * t * c⁻¹ * c⁻¹ = t ^ (k * k) := by
      have : c * c * t * c⁻¹ * c⁻¹ = c * (c * t * c⁻¹) * c⁻¹ := by group
      rw [this, hc, ← conj_pow, hc, ← pow_mul]
    calc n * t * n⁻¹ = (s : G)⁻¹ * (c * c * t * c⁻¹ * c⁻¹) * (s : G) := by rw [hn]; group
      _ = (s : G)⁻¹ * t ^ (k * k) * (s : G) := by rw [h1]
      _ = t ^ (k * k) := by
        have hc' : Commute (s : G) (t ^ (k * k)) := (Commute.pow_right (show Commute (s : G) t from hsC.symm) _)
        have := hc'.eq
        calc (s : G)⁻¹ * t ^ (k * k) * (s : G) = (s : G)⁻¹ * ((s : G) * t ^ (k * k)) := by rw [this]; group
          _ = t ^ (k * k) := by group
  exact centralizer_subset_commutatorSet hp ht K htK hZ hcard n (k * k - 1) hk2 hconj hnK hOre

end CFSG.LeanEval.Ore.MSplit
