module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Group
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# `E ⊴ C_Q(t)` (piece A′, generic part)

`t` has order 5, `E ≤ C_Q(t)` is perfect with trivial centre and `|C_Q(t)| = 10 |E|`.  Then
`K = E ⟨t⟩ ≅ E × ⟨t⟩` has index 2 in `C_Q(t)`, so is normal there, and `E`, the unique
`E`-component of `K` (the kernel of the projection `K → ⟨t⟩`), is stable under conjugation.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore

open Subgroup

variable {Q : Type*} [Group Q] [Finite Q]

theorem normalized_of_index_two (t : Q) (E : Subgroup Q) (ht : orderOf t = 5)
    (hEt : E ≤ centralizer ({t} : Set Q))
    (hZ : ∀ e ∈ E, (∀ x ∈ E, x * e = e * x) → e = 1)
    (hperf : _root_.commutator E = ⊤)
    (hC : Nat.card (centralizer ({t} : Set Q)) = 10 * Nat.card E) :
    ∀ c ∈ centralizer ({t} : Set Q), ∀ x ∈ E, c * x * c⁻¹ ∈ E := by
  classical
  set C : Subgroup Q := centralizer ({t} : Set Q) with hCdef
  have hEpos : 0 < Nat.card E := Nat.card_pos
  have htC : t ∈ C := mem_centralizer_iff.mpr fun h hh => by rw [Set.mem_singleton_iff.mp hh]
  have hzC : zpowers t ≤ C := (zpowers_le).mpr htC
  have hcomm : ∀ c ∈ C, ∀ y ∈ zpowers t, y * c = c * y := by
    intro c hc y hy
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
    have h0 : t * c = c * t := (mem_centralizer_iff.mp hc) t rfl
    exact ((show Commute t c from h0).zpow_left k)
  have hzcard : Nat.card (zpowers t) = 5 := by rw [Nat.card_zpowers, ht]
  -- the intersection of `E` and `⟨t⟩` is trivial
  have hdis : ∀ y ∈ zpowers t, y ∈ E → y = 1 := by
    have hd : Nat.card ↥(E ⊓ zpowers t) ∣ 5 := hzcard ▸ Subgroup.card_dvd_of_le inf_le_right
    rcases (Nat.dvd_prime (by norm_num)).mp hd with h1 | h5
    · intro y hy hyE
      have : (⟨y, hyE, hy⟩ : ↥(E ⊓ zpowers t)) = 1 := by
        have := Nat.card_eq_one_iff_unique.mp h1
        exact this.1.elim _ _
      exact congrArg Subtype.val this
    · exfalso
      have heq : E ⊓ zpowers t = zpowers t :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h5, hzcard])
      have htE : t ∈ E := by
        exact (heq.ge (mem_zpowers t)).1
      have := hZ t htE fun x hx => ((mem_centralizer_iff.mp (hEt hx)) t rfl).symm
      rw [this, orderOf_one] at ht
      omega
  -- the product map
  let φ : E × zpowers t →* Q := MonoidHom.mk' (fun p => (p.1 : Q) * (p.2 : Q)) (by
    intro a b
    have h := hcomm (b.1 : Q) (hEt b.1.2) (a.2 : Q) a.2.2
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
    calc (a.1 : Q) * (b.1 : Q) * ((a.2 : Q) * (b.2 : Q))
        = (a.1 : Q) * ((b.1 : Q) * (a.2 : Q)) * (b.2 : Q) := by group
      _ = (a.1 : Q) * ((a.2 : Q) * (b.1 : Q)) * (b.2 : Q) := by rw [← h]
      _ = _ := by group)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro p hp
    have hp' : (p.1 : Q) * (p.2 : Q) = 1 := hp
    have hy : (p.2 : Q) = (p.1 : Q)⁻¹ := eq_inv_of_mul_eq_one_right hp'
    have h1 : (p.2 : Q) = 1 := hdis _ p.2.2 (hy ▸ inv_mem p.1.2)
    have h2 : (p.1 : Q) = 1 := by rw [h1, mul_one] at hp'; exact hp'
    exact Prod.ext (Subtype.ext h2) (Subtype.ext h1)
  let K : Subgroup Q := φ.range
  have hKcard : Nat.card K = Nat.card E * 5 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm, Nat.card_prod, hzcard]
  have hKC : K ≤ C := by
    rintro _ ⟨p, rfl⟩
    exact mul_mem (hEt p.1.2) (hzC p.2.2)
  have hindex : (K.subgroupOf C).index = 2 := by
    have h := (K.subgroupOf C).card_mul_index
    rw [Nat.card_congr (subgroupOfEquivOfLe hKC).toEquiv, hKcard, hC] at h
    have : Nat.card E * 5 * (K.subgroupOf C).index = Nat.card E * 5 * 2 := by
      rw [h]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  haveI : (K.subgroupOf C).Normal := Subgroup.normal_of_index_eq_two hindex
  have hKn : ∀ c ∈ C, ∀ k ∈ K, c * k * c⁻¹ ∈ K := by
    intro c hc k hk
    have hk' : (⟨k, hKC hk⟩ : C) ∈ K.subgroupOf C := Subgroup.mem_subgroupOf.mpr hk
    exact Subgroup.mem_subgroupOf.mp
      ((inferInstance : (K.subgroupOf C).Normal).conj_mem _ hk' ⟨c, hc⟩)
  -- projection `K → ⟨t⟩`
  let π : K →* zpowers t := (MonoidHom.snd E (zpowers t)).comp
    (MonoidHom.ofInjective hinj).symm.toMonoidHom
  have hπ : ∀ p : E × zpowers t, π ⟨φ p, p, rfl⟩ = p.2 := by
    intro p
    show ((MonoidHom.ofInjective hinj).symm ⟨φ p, p, rfl⟩).2 = p.2
    have : (MonoidHom.ofInjective hinj).symm ⟨φ p, p, rfl⟩ = p :=
      (MonoidHom.ofInjective hinj).symm_apply_apply p
    rw [this]
  intro c hc x hx
  haveI : IsCyclic (zpowers t) := inferInstance
  letI : CommGroup (zpowers t) := IsCyclic.commGroup
  let conjK : E →* K := MonoidHom.mk' (fun x => ⟨c * x * c⁻¹, hKn c hc x
    ⟨(⟨x, 1⟩ : E × zpowers t), by simp [φ]⟩⟩) (by
    intro a b; apply Subtype.ext; simp [mul_assoc])
  let f : E →* zpowers t := π.comp conjK
  have hf : f = 1 := by
    have h1 : commutator E ≤ f.ker := Abelianization.commutator_subset_ker f
    rw [hperf] at h1
    ext y
    have := h1 (Subgroup.mem_top y)
    simpa using this
  have h1 : π (conjK ⟨x, hx⟩) = 1 := by
    have := congrArg (fun g : E →* zpowers t => g ⟨x, hx⟩) hf
    simpa [f] using this
  obtain ⟨p, hp⟩ := (conjK ⟨x, hx⟩).2
  have hpk : conjK ⟨x, hx⟩ = ⟨φ p, p, rfl⟩ := Subtype.ext hp.symm
  rw [hpk, hπ] at h1
  have h2 : (p.2 : Q) = 1 := congrArg Subtype.val h1
  have : c * x * c⁻¹ = (p.1 : Q) := by
    have h3 : φ p = (p.1 : Q) * (p.2 : Q) := rfl
    rw [← show (conjK ⟨x, hx⟩ : Q) = c * x * c⁻¹ from rfl, ← hp, h3, h2, mul_one]
  rw [this]; exact p.1.2

end CFSG.LeanEval.Ore
