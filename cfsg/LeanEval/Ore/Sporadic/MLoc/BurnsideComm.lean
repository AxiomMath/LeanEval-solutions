module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import LeanEval.Ore.Basic

/-!
# Elements of a cyclic Sylow `p`-subgroup of order `p` are commutators (Burnside)

If `P` is a Sylow `p`-subgroup of order `p` that is not centralised by its normaliser, every
element of `P` is a commutator `[n, y]` with `n ∈ N(P)`, `y ∈ P`.  By Burnside's transfer theorem
`N(P) ≤ C(P)` gives a normal `p`-complement, which a perfect group cannot have.
-/

public section

namespace CFSG.LeanEval.Ore.M

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Core step: `n` normalises `P` (of prime order) without centralising it, then every element of
`P` is `⁅n, y⁆` for some `y ∈ P`. -/
theorem exists_commutator_of_normalizer {P : Subgroup G} {p : ℕ} [Finite P] (hp : p.Prime)
    (hP : Nat.card P = p) {n : G} (hn : n ∈ normalizer (P : Set G))
    (hnc : n ∉ centralizer (P : Set G)) {x : G} (hx : x ∈ P) :
    ∃ y ∈ P, ⁅n, y⁆ = x := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclic P := isCyclic_of_prime_card hP
  letI : CommGroup P := IsCyclic.commGroup
  have hA : ∀ y : P, n * (y : G) * n⁻¹ ∈ P := by
    intro y
    have := (mem_normalizer_iff.mp hn (y : G)).mp y.2
    simpa using this
  let A : P → P := fun y => ⟨n * (y : G) * n⁻¹, hA y⟩
  let ψ : P → P := fun y => A y * y⁻¹
  have hψ : ∀ y : P, ((ψ y : P) : G) = ⁅n, (y : G)⁆ := by
    intro y; simp [ψ, A, commutatorElement_def]
  have hAmul : ∀ y y' : P, A (y * y'⁻¹) = A y * (A y')⁻¹ := by
    intro y y'
    apply Subtype.ext
    simp [A, mul_assoc]
  haveI : Fact (Nat.card P).Prime := ⟨hP ▸ hp⟩
  let Z : Subgroup P := (centralizer ({n} : Set G)).subgroupOf P
  have hZ : Z = ⊥ := by
    rcases Subgroup.eq_bot_or_eq_top_of_prime_card Z with h | h
    · exact h
    · exfalso
      apply hnc
      rw [mem_centralizer_iff]
      intro h' hh
      have hz : (⟨h', hh⟩ : P) ∈ Z := by rw [h]; trivial
      have := (mem_centralizer_iff.mp hz) n rfl
      exact this.symm
  have hinj : Function.Injective ψ := by
    intro y y' h
    have h1 : A y * (A y')⁻¹ = y * y'⁻¹ := by
      have := congrArg (fun t => t * y * (A y')⁻¹) h
      simpa [ψ, mul_comm, mul_left_comm, mul_assoc] using this
    have hz : y * y'⁻¹ ∈ Z := by
      rw [mem_subgroupOf, mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      rw [hg]
      have h2 : A (y * y'⁻¹) = y * y'⁻¹ := by rw [hAmul]; exact h1
      have h3 := congrArg (fun t : P => (t : G)) h2
      simp only [A] at h3
      exact mul_inv_eq_iff_eq_mul.mp h3
    rw [hZ, mem_bot, mul_inv_eq_one] at hz
    exact hz
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj ⟨x, hx⟩
  exact ⟨y, y.2, by rw [← hψ y, hy]⟩

/-- Burnside: in a perfect group, a Sylow `p`-subgroup of order `p` is not centralised by its
normalizer. -/
theorem not_normalizer_le_centralizer_of_perfect [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hP : Nat.card P = p) (hG : commutator G = ⊤) :
    ¬ normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  intro h
  haveI : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hP
  letI : CommGroup (P : Subgroup G) := IsCyclic.commGroup
  have hK := MonoidHom.ker_transferSylow_isComplement' P h
  have hker : (MonoidHom.transferSylow P h).ker = ⊤ :=
    top_le_iff.mp (hG ▸ Abelianization.commutator_subset_ker (MonoidHom.transferSylow P h))
  have hc := hK.card_mul
  rw [hker, card_top, hP] at hc
  have := (Fact.out : p.Prime).one_lt
  have h1 : Nat.card G * p = Nat.card G := hc
  have : 0 < Nat.card G := Nat.card_pos
  nlinarith

/-- A finite simple nonabelian group is perfect. -/
theorem commutator_eq_top_of_simple [IsSimpleGroup G] (hna : ∃ a b : G, a * b ≠ b * a) :
    commutator G = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hna
    have hc : ⁅a, b⁆ ∈ commutator G := by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
    exact hab hc
  · exact h

/-- **Burnside commutator lemma.** In a finite perfect group, every element of prime order `p`,
where `p ∥ |G|`, is a commutator. -/
theorem mem_commutatorSet_of_orderOf_perfect [Finite G] {p : ℕ} (hp : p.Prime)
    (hfac : (Nat.card G).factorization p = 1) (hG : commutator G = ⊤) {g : G}
    (hg : orderOf g = p) : g ∈ commutatorSet G := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p (zpowers g) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  obtain ⟨P, hP⟩ := hpg.exists_le_sylow
  have hcard : Nat.card P = p := by rw [Sylow.card_eq_multiplicity, hfac, pow_one]
  have hnc := not_normalizer_le_centralizer_of_perfect P hcard hG
  obtain ⟨n, hn, hnc'⟩ := Set.not_subset.mp hnc
  haveI : Finite (P : Subgroup G) := inferInstance
  obtain ⟨y, -, hy⟩ := exists_commutator_of_normalizer hp hcard hn hnc'
    (hP (mem_zpowers g))
  exact ⟨n, y, hy⟩

/-- Simple nonabelian version. -/
theorem mem_commutatorSet_of_orderOf_simple [Finite G] [IsSimpleGroup G]
    (hna : ∃ a b : G, a * b ≠ b * a) {p : ℕ} (hp : p.Prime)
    (hfac : (Nat.card G).factorization p = 1) {g : G} (hg : orderOf g = p) :
    g ∈ commutatorSet G :=
  mem_commutatorSet_of_orderOf_perfect hp hfac (commutator_eq_top_of_simple hna) hg


theorem factorization_eq_one_of_mul {n p m : ℕ} (hp : p.Prime) (h : n = p * m) (hm : ¬ p ∣ m) :
    n.factorization p = 1 := by
  have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero p)
  rw [h, Nat.factorization_mul hp.ne_zero hm0, Finsupp.add_apply, hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hm]

end CFSG.LeanEval.Ore.M
