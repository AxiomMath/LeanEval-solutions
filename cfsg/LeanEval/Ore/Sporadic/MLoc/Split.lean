module

public import LeanEval.Ore.Sporadic.Local.Absorb
public import LeanEval.Ore.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# H-split: `C(t) = ⟨t⟩ × K` consists of commutators

Generic lemma used for 3C (`3 × Th`), 5A (`5 × HN`), 7A (`7 × He`).  Let `t` have prime order `p`,
`K ≤ C(t)` a centreless subgroup with `|C(t)| ≤ p |K|`, every element of `K` a commutator of `K`, and
`n ∈ C(K)` with `n t n⁻¹ = t ^ (m+1)`, `m` prime to `p`.  Then every element of `C(t)` is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.MSplit

attribute [local instance] commutatorElement

open Subgroup

variable {G : Type*} [Group G]

/-- `C(t)` is `⟨t⟩ K`. -/
theorem centralizer_eq_pow_mul [Finite G] {t : G} {p : ℕ} (hp : p.Prime) (ht : orderOf t = p)
    (K : Subgroup G) (htK : ∀ k ∈ K, t * k = k * t)
    (hZ : ∀ k ∈ K, (∀ x ∈ K, k * x = x * k) → k = 1)
    (hcard : Nat.card (centralizer ({t} : Set G)) ≤ p * Nat.card K) :
    ∀ g ∈ centralizer ({t} : Set G), ∃ i : ℕ, ∃ k ∈ K, g = t ^ i * k := by
  have hmem : ∀ (i : Fin p) (k : K), t ^ (i : ℕ) * (k : G) ∈ centralizer ({t} : Set G) := by
    intro i k
    rw [mem_centralizer_singleton_iff]
    have h1 : t * t ^ (i : ℕ) = t ^ (i : ℕ) * t := (Commute.self_pow t _).eq
    calc t ^ (i : ℕ) * (k : G) * t = t ^ (i : ℕ) * ((k : G) * t) := by rw [mul_assoc]
      _ = t ^ (i : ℕ) * (t * (k : G)) := by rw [← htK k k.2]
      _ = t * (t ^ (i : ℕ) * (k : G)) := by rw [← mul_assoc, ← h1, mul_assoc]
  let f : Fin p × K → centralizer ({t} : Set G) := fun x => ⟨t ^ (x.1 : ℕ) * (x.2 : G), hmem x.1 x.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    have h' : t ^ (i : ℕ) * (k : G) = t ^ (j : ℕ) * (l : G) := congrArg Subtype.val h
    -- t^(i-j) ∈ K
    have hij : ∀ (a b : Fin p) (k l : K), t ^ (a : ℕ) * (k : G) = t ^ (b : ℕ) * (l : G) →
        (a : ℕ) ≤ b → a = b := by
      intro a b k l h hab
      have hd : t ^ ((b : ℕ) - a) = (k : G) * (l : G)⁻¹ := by
        have : t ^ (b : ℕ) = t ^ (a : ℕ) * t ^ ((b : ℕ) - a) := by
          rw [← pow_add]; congr 1; omega
        have h2 : t ^ (a : ℕ) * (k : G) = t ^ (a : ℕ) * (t ^ ((b : ℕ) - a) * (l : G)) := by
          rw [h, this, mul_assoc]
        have h3 := mul_left_cancel h2
        rw [eq_mul_inv_iff_mul_eq]
        exact h3.symm
      have hmemK : t ^ ((b : ℕ) - a) ∈ K := by rw [hd]; exact K.mul_mem k.2 (K.inv_mem l.2)
      have hc : ∀ x ∈ K, t ^ ((b : ℕ) - a) * x = x * t ^ ((b : ℕ) - a) :=
        fun x hx => ((Commute.pow_left (show Commute t x from htK x hx) _)).eq
      have h1 := hZ _ hmemK (fun x hx => hc x hx)
      by_contra hne
      have hlt : 0 < (b : ℕ) - a := by
        have : (a : ℕ) ≠ b := fun e => hne (Fin.ext e)
        omega
      have hlt' : (b : ℕ) - a < orderOf t := by rw [ht]; have := b.2; omega
      exact (pow_ne_one_of_lt_orderOf hlt.ne' hlt') h1
    have hij' : i = j := by
      rcases le_total (i : ℕ) j with hle | hle
      · exact hij i j k l h' hle
      · exact (hij j i l k h'.symm hle).symm
    subst hij'
    have : (k : G) = l := mul_left_cancel h'
    exact Prod.ext rfl (Subtype.ext this)
  haveI : Finite (centralizer ({t} : Set G)) := inferInstance
  have hbij : Function.Bijective f := by
    refine hinj.bijective_of_nat_card_le ?_
    rw [Nat.card_prod, Nat.card_fin]
    exact (hcard.trans (le_of_eq rfl))
  intro g hg
  obtain ⟨⟨i, k⟩, hk⟩ := hbij.2 ⟨g, hg⟩
  exact ⟨i, k, k.2, (congrArg Subtype.val hk).symm⟩

/-- Every element of `C(t)` is a commutator. -/
theorem centralizer_subset_commutatorSet [Finite G] {t : G} {p : ℕ} (hp : p.Prime)
    (ht : orderOf t = p) (K : Subgroup G) (htK : ∀ k ∈ K, t * k = k * t)
    (hZ : ∀ k ∈ K, (∀ x ∈ K, k * x = x * k) → k = 1)
    (hcard : Nat.card (centralizer ({t} : Set G)) ≤ p * Nat.card K)
    (n : G) (m : ℕ) (hcop : Nat.Coprime m p) (hconj : n * t * n⁻¹ = t ^ (m + 1))
    (hnK : ∀ k ∈ K, n * k = k * n)
    (hOre : ∀ k ∈ K, ∃ a ∈ K, ∃ b ∈ K, ⁅a, b⁆ = k) :
    ∀ g ∈ centralizer ({t} : Set G), g ∈ commutatorSet G := by
  intro g hg
  obtain ⟨i, k, hk, rfl⟩ := centralizer_eq_pow_mul hp ht K htK hZ hcard g hg
  exact CFSG.LeanEval.Ore.pow_mul_mem_commutatorSet K t n p m hp ht hconj hcop htK hnK hOre i k hk

/-- The inverting case: `α` inverts `t` and centralises `K`. -/
theorem centralizer_subset_commutatorSet_inv [Finite G] {t : G} {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (ht : orderOf t = p) (K : Subgroup G) (htK : ∀ k ∈ K, t * k = k * t)
    (hZ : ∀ k ∈ K, (∀ x ∈ K, k * x = x * k) → k = 1)
    (hcard : Nat.card (centralizer ({t} : Set G)) ≤ p * Nat.card K)
    (α : G) (hα : α * t * α⁻¹ = t⁻¹) (hαK : ∀ k ∈ K, α * k = k * α)
    (hOre : ∀ k ∈ K, ∃ a ∈ K, ∃ b ∈ K, ⁅a, b⁆ = k) :
    ∀ g ∈ centralizer ({t} : Set G), g ∈ commutatorSet G := by
  have hp1 := hp.two_le
  refine centralizer_subset_commutatorSet hp ht K htK hZ hcard α (p - 2) ?_ ?_ hαK hOre
  · have hp3 : 3 ≤ p := by omega
    refine (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => ?_))
    have := Nat.le_of_dvd (by omega) hd
    omega
  · rw [hα]
    have : p - 2 + 1 = p - 1 := by omega
    rw [this]
    have h1 : t ^ (p - 1) * t = 1 := by
      rw [← pow_succ, show p - 1 + 1 = p by omega, ← ht, pow_orderOf_eq_one]
    exact (inv_eq_of_mul_eq_one_left h1)

/-- A simple group of non-prime order is centreless. -/
theorem eq_one_of_central_of_simple {H : Type*} [Group H] [IsSimpleGroup H]
    (hnp : ¬ (Nat.card H).Prime) (h : H) (hc : ∀ x : H, h * x = x * h) : h = 1 := by
  have hmem : h ∈ center H := Subgroup.mem_center_iff.2 fun x => (hc x).symm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center H) with hb | ht
  · rw [hb, Subgroup.mem_bot] at hmem; exact hmem
  · exfalso
    letI : CommGroup H := { (inferInstance : Group H) with
      mul_comm := fun a b => (Subgroup.mem_center_iff.1 (ht ▸ Subgroup.mem_top a) b).symm }
    exact hnp (IsSimpleGroup.prime_card (α := H))

/-- The wrapper used for 3C and 5A: `K = C(α) ⊓ C(t) ≃* S` with `S` simple of non-prime order,
`α` inverting `t`, `|C(t)| ≤ p |S|` and Ore for `S`. -/
theorem centralizer_subset_commutatorSet_of_inverted [Finite G] {t α : G} {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (ht : orderOf t = p) (hα : α * t * α⁻¹ = t⁻¹) {S : Type*} [Group S]
    (e : ↥(centralizer ({α} : Set G) ⊓ centralizer ({t} : Set G)) ≃* S) [IsSimpleGroup S]
    (hnp : ¬ (Nat.card S).Prime) (hOreS : commutatorSet S = Set.univ)
    (hcard : Nat.card (centralizer ({t} : Set G)) ≤ p * Nat.card S) :
    ∀ g ∈ centralizer ({t} : Set G), g ∈ commutatorSet G := by
  set K : Subgroup G := centralizer ({α} : Set G) ⊓ centralizer ({t} : Set G) with hK
  haveI : IsSimpleGroup ↥K := MulEquiv.isSimpleGroup e
  have hKc : Nat.card S = Nat.card ↥K := (Nat.card_congr e.toEquiv).symm
  refine centralizer_subset_commutatorSet_inv hp hp2 ht K ?_ ?_ ?_ α hα ?_ ?_
  · intro k hk
    exact (mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 hk).2).symm
  · intro k hk hc
    have hnp' : ¬ (Nat.card ↥K).Prime := by rw [← hKc]; exact hnp
    have := eq_one_of_central_of_simple hnp' ⟨k, hk⟩ fun x => Subtype.ext (hc x x.2)
    exact congrArg Subtype.val this
  · rw [← hKc]; exact hcard
  · intro k hk
    exact (mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 hk).1).symm
  · intro k hk
    have h1 : e ⟨k, hk⟩ ∈ commutatorSet S := by rw [hOreS]; trivial
    obtain ⟨x, y, hxy⟩ := mem_commutatorSet_iff.1 h1
    refine ⟨(e.symm x : G), (e.symm x).2, (e.symm y : G), (e.symm y).2, ?_⟩
    have h2 : e.symm ⁅x, y⁆ = ⟨k, hk⟩ := by rw [hxy]; simp
    have h3 := congrArg Subtype.val h2
    rw [map_commutatorElement] at h3
    exact h3

end CFSG.LeanEval.Ore.MSplit
