module

public import LeanEval.Ore.Sporadic.B.P7K.Act
public import LeanEval.Ore.Sporadic.B.P7K.Semireg
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Tactic.NormNum.Prime

/-!
# P7K: the abstract link

Five elements `g i` of a finite group `G`, commuting with an element `x` of order `7`, such that
the group `⟨g⟩` acts (on the right) on a set `V` through an injective map `φ : Fin 80640 → V` as the
five permutations `s i` (`φ k · g i = φ ((s i)⁻¹ k)`), `x` moves `φ 0`, `⟨s⟩` has no nontrivial
central element of order dividing `7`, and `|C_G(x)| ≤ 564480`: then `⟨s⟩` embeds into `G` as a
complement of `⟨x⟩` in `C_G(x)`.
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.LeanEval.Ore.CertKitBig Equiv Subgroup

theorem RAct.act_inv {G V : Type*} [Group G] (A : RAct G V) (v : V) (a : G) :
    A.act (A.act v a) a⁻¹ = v := by
  rw [← A.mul, mul_inv_cancel, A.one]

theorem link_abstract {G V : Type*} [Group G] [Finite G] (A : RAct G V)
    (x : G) (hx7 : x ^ 7 = 1) (hx1 : x ≠ 1)
    (g : Fin 5 → G) (hgx : ∀ i, Commute (g i) x)
    (s : Fin 5 → P 80640)
    (φ : Fin 80640 → V) (hφ : Function.Injective φ)
    (hact : ∀ i k, A.act (φ k) (g i) = φ ((s i)⁻¹ k))
    (hxmove : A.act (φ 0) x ≠ φ 0)
    (hle : Nat.card (GpS s) ≤ 80640) (hge : 80640 ≤ Nat.card (GpS s))
    (central : ∀ z ∈ GpS s, (∀ i, s i * z = z * s i) → z ^ 7 = 1 → z = 1)
    (hC : Nat.card (centralizer ({x} : Set G)) ≤ 564480) :
    ∃ f : GpS s →* G, Function.Injective f ∧ (∀ h, Commute (f h) x) ∧
      (∀ h, f h ∈ zpowers x → h = 1) ∧
      (∀ k, Commute k x → ∃ (b : ℕ) (h : GpS s), k = x ^ b * f h) ∧
      ∀ i : Fin 5, f ⟨s i, Subgroup.subset_closure ⟨i, rfl⟩⟩ = g i := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set Gg : Subgroup G := Subgroup.closure (Set.range g) with hGg
  obtain ⟨ρ, hρ⟩ := action_hom A g φ hφ s hact
  have hgmem : ∀ i, g i ∈ Gg := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  -- the action of `Gg` on the vectors is the permutation action
  have hρact : ∀ h : Gg, ∀ y, A.act (φ y) h.1 = φ ((ρ h)⁻¹ y) := by
    rintro ⟨h, hh⟩
    induction hh using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      intro y
      have h5 : ρ ⟨g i, hgmem i⟩ = s i := hρ i
      rw [hact i y]
      show _ = φ ((ρ ⟨g i, hgmem i⟩)⁻¹ y)
      rw [h5]
    | one =>
      intro y
      have : ρ ⟨1, one_mem _⟩ = 1 := ρ.map_one
      show A.act (φ y) 1 = _
      rw [A.one]
      have h1 : (⟨1, one_mem _⟩ : Gg) = 1 := rfl
      rw [h1, ρ.map_one]; rfl
    | mul a b ha hb ha' hb' =>
      intro y
      have e : (⟨a * b, mul_mem ha hb⟩ : Gg) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [e, ρ.map_mul]
      show A.act (φ y) (a * b) = _
      rw [A.mul, ha' y, hb']
      simp [mul_inv_rev]
    | inv a ha ha' =>
      intro y
      have e : (⟨a⁻¹, inv_mem ha⟩ : Gg) = (⟨a, ha⟩)⁻¹ := rfl
      rw [e, ρ.map_inv]
      show A.act (φ y) a⁻¹ = _
      have h2 := ha' ((ρ ⟨a, ha⟩) y)
      have h4 : (ρ ⟨a, ha⟩)⁻¹ ((ρ ⟨a, ha⟩) y) = y := by simp
      rw [h4] at h2
      have h3 := A.act_inv (φ ((ρ ⟨a, ha⟩) y)) a
      rw [h2] at h3
      simpa using h3
  have hρmem : ∀ h : Gg, ρ h ∈ GpS s := by
    rintro ⟨h, hh⟩
    induction hh using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      have h5 : ρ ⟨g i, hgmem i⟩ = s i := hρ i
      rw [h5]; exact Subgroup.subset_closure ⟨i, rfl⟩
    | one =>
      have h1 : (⟨1, one_mem _⟩ : Gg) = 1 := rfl
      rw [h1, ρ.map_one]; exact one_mem _
    | mul a b ha hb ha' hb' =>
      have e : (⟨a * b, mul_mem ha hb⟩ : Gg) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [e, ρ.map_mul]; exact mul_mem ha' hb'
    | inv a ha ha' =>
      have e : (⟨a⁻¹, inv_mem ha⟩ : Gg) = (⟨a, ha⟩)⁻¹ := rfl
      rw [e, ρ.map_inv]; exact inv_mem ha'
  have hρonto : ∀ z ∈ GpS s, ∃ h : Gg, ρ h = z := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact ⟨⟨g i, hgmem i⟩, hρ i⟩
    | one => exact ⟨1, ρ.map_one⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      exact ⟨u * v, ρ.map_mul u v⟩
    | inv a _ ha =>
      obtain ⟨u, rfl⟩ := ha
      exact ⟨u⁻¹, ρ.map_inv u⟩
  let Φ : Gg →* GpS s := ρ.codRestrict (GpS s) hρmem
  have hΦ : ∀ h, (Φ h).1 = ρ h := fun h => rfl
  have hΦsurj : Function.Surjective Φ := by
    intro z
    obtain ⟨h, hh⟩ := hρonto z.1 z.2
    exact ⟨h, Subtype.ext (by rw [hΦ, hh])⟩
  -- elements of `Gg` commute with `x`
  have hGx : ∀ h ∈ Gg, Commute h x := by
    intro h hh
    induction hh using Subgroup.closure_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hgx i
    | one => exact Commute.one_left x
    | mul a b _ _ ha hb => exact ha.mul_left hb
    | inv a _ ha => exact ha.inv_left
  have hord : orderOf x = 7 := orderOf_eq_prime hx7 hx1
  -- `x ∉ Gg`
  have hxG : x ∉ Gg := by
    intro hx
    have hz : ρ ⟨x, hx⟩ ∈ GpS s := hρmem _
    have hc : ∀ i, s i * ρ ⟨x, hx⟩ = ρ ⟨x, hx⟩ * s i := by
      intro i
      have h5 : ρ ⟨g i, hgmem i⟩ = s i := hρ i
      rw [← h5, ← ρ.map_mul, ← ρ.map_mul]
      congr 1
      exact Subtype.ext (hgx i).eq
    have h7 : ρ ⟨x, hx⟩ ^ 7 = 1 := by
      rw [← ρ.map_pow]
      have : (⟨x, hx⟩ : Gg) ^ 7 = 1 := Subtype.ext hx7
      rw [this, ρ.map_one]
    have h1 := central _ hz hc h7
    apply hxmove
    have := hρact ⟨x, hx⟩ 0
    rw [this, h1]
    rfl
  have hdis : ∀ b : ℕ, x ^ b ∈ Gg → x ^ b = 1 := by
    intro b hb
    by_contra hne
    have h7b : ¬ 7 ∣ b := fun ⟨c, hc⟩ => hne (by rw [hc, pow_mul, hx7, one_pow])
    have hcop : Nat.Coprime b (orderOf x) := by
      rw [hord]
      exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)).2 h7b).symm
    obtain ⟨c, hc⟩ := exists_pow_eq_self_of_coprime hcop
    apply hxG
    rw [← hc]; exact pow_mem hb c
  have hdisz : ∀ a ∈ zpowers x, a ∈ Gg → a = 1 := by
    intro a ha haG
    rw [← (isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at ha
    obtain ⟨b, rfl⟩ := ha
    exact hdis b haG
  -- the product map `⟨x⟩ × Gg → G`
  let Ψ : zpowers x × Gg → G := fun p => (p.1 : G) * (p.2 : G)
  have hΨinj : Function.Injective Ψ := by
    rintro ⟨a, h⟩ ⟨a', h'⟩ hp
    have hp' : (a : G) * (h : G) = (a' : G) * (h' : G) := hp
    have e : (a' : G)⁻¹ * (a : G) = (h' : G) * (h : G)⁻¹ := by
      calc (a' : G)⁻¹ * (a : G) = (a' : G)⁻¹ * ((a : G) * (h : G)) * (h : G)⁻¹ := by group
        _ = (h' : G) * (h : G)⁻¹ := by rw [hp']; group
    have h1 : (a' : G)⁻¹ * (a : G) = 1 :=
      hdisz _ (mul_mem (inv_mem a'.2) a.2) (by rw [e]; exact mul_mem h'.2 (inv_mem h.2))
    have ha : (a : G) = (a' : G) := by
      have := congrArg (fun z => (a' : G) * z) h1
      simpa using this
    have hh : (h : G) = (h' : G) := by rw [ha] at hp'; exact mul_left_cancel hp'
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hh)
  have hΨC : ∀ p, Ψ p ∈ centralizer ({x} : Set G) := by
    intro p
    rw [mem_centralizer_singleton_iff]
    show (p.1 : G) * (p.2 : G) * x = x * ((p.1 : G) * (p.2 : G))
    obtain ⟨n, hn⟩ := p.1.2
    have h1 : Commute (p.1 : G) x := by rw [← hn]; exact (Commute.refl x).zpow_left n
    exact (h1.mul_left (hGx p.2.1 p.2.2)).eq
  let Ψ' : zpowers x × Gg → centralizer ({x} : Set G) := fun p => ⟨Ψ p, hΨC p⟩
  have hΨ'inj : Function.Injective Ψ' := fun a b hab => hΨinj (congrArg Subtype.val hab)
  have hcard1 : Nat.card (zpowers x × Gg) = 7 * Nat.card Gg := by
    rw [Nat.card_prod, Nat.card_zpowers, hord]
  have hcardC : 7 * Nat.card Gg ≤ Nat.card (centralizer ({x} : Set G)) := by
    rw [← hcard1]; exact Nat.card_le_card_of_injective _ hΨ'inj
  have hGgle : Nat.card Gg ≤ 80640 := by omega
  have hGge : 80640 ≤ Nat.card Gg :=
    hge.trans (Nat.card_le_card_of_surjective _ hΦsurj)
  have hbij : Function.Bijective Φ :=
    hΦsurj.bijective_of_nat_card_le (by omega)
  let e : Gg ≃* GpS s := MulEquiv.ofBijective Φ hbij
  refine ⟨Gg.subtype.comp e.symm.toMonoidHom, ?_, ?_, ?_, ?_, ?_⟩
  · exact Subtype.val_injective.comp e.symm.injective
  · intro h
    exact hGx _ (e.symm h).2
  · intro h hz
    have h1 : ((e.symm h : Gg) : G) = 1 := hdisz _ hz (e.symm h).2
    have h2 : e.symm h = 1 := Subtype.ext h1
    simpa using h2
  · intro k hk
    have hΨ'bij : Function.Bijective Ψ' :=
      hΨ'inj.bijective_of_nat_card_le (by rw [hcard1]; omega)
    obtain ⟨⟨a, h⟩, hp⟩ := hΨ'bij.2 ⟨k, mem_centralizer_singleton_iff.2 hk.eq⟩
    have hk' : k = (a : G) * (h : G) := (congrArg Subtype.val hp).symm
    obtain ⟨b, hb⟩ := (Submonoid.mem_powers_iff _ _).1 ((isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.2 a.2)
    refine ⟨b, Φ h, ?_⟩
    have hf : (Gg.subtype.comp e.symm.toMonoidHom) (Φ h) = (h : G) := by
      have : e.symm (Φ h) = h := e.symm_apply_apply h
      simp [this]
    rw [hf, hk', ← hb]

  · intro i
    have h5 : ρ ⟨g i, hgmem i⟩ = s i := hρ i
    have : e.symm ⟨s i, Subgroup.subset_closure ⟨i, rfl⟩⟩ = ⟨g i, hgmem i⟩ := by
      rw [MulEquiv.symm_apply_eq]
      exact Subtype.ext h5.symm
    simp [this]

end CFSG.LeanEval.Ore.P7K
