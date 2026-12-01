module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Index

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open MulAction Subgroup

section TI

variable {Γ E : Type*} [Group Γ] [Finite Γ] [MulAction Γ E] [Finite E]

/-- A subgroup `V` of order larger than `|E|` has a nontrivial stabiliser of every point. -/
theorem exists_ne_one_mem_stabilizer (V : Subgroup Γ) (e : E) (hE : Nat.card E < Nat.card V) :
    V ⊓ stabilizer Γ e ≠ ⊥ := by
  intro hbot
  have h1 : Nat.card (MulAction.orbit V e) * Nat.card (stabilizer V e) = Nat.card V := by
    have a1 : Nat.card (stabilizer V e) * (stabilizer V e).index = Nat.card V :=
      Subgroup.card_mul_index _
    have a2 : (stabilizer V e).index = Nat.card (MulAction.orbit V e) := by
      rw [MulAction.index_stabilizer, Nat.card_coe_set_eq]
    rw [← a1, a2, mul_comm]
  have horb : Nat.card (MulAction.orbit V e) ≤ Nat.card E := Nat.card_le_card_of_injective
    Subtype.val Subtype.val_injective
  have hstab : Nat.card (stabilizer V e) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨1⟩⟩
    have : ∀ x : stabilizer V e, x = 1 := by
      intro x
      have hx : (x.1 : Γ) ∈ V ⊓ stabilizer Γ e := ⟨x.1.2, x.2⟩
      rw [hbot, mem_bot] at hx
      exact Subtype.ext (Subtype.ext hx)
    rw [this a, this b]
  rw [hstab, mul_one] at h1
  omega

section Sylow

variable {Γ : Type*} [Group Γ] [Finite Γ] {p : ℕ} [Fact p.Prime]

/-- Conjugate of a subgroup. -/
abbrev cj (g : Γ) (U : Subgroup Γ) : Subgroup Γ := U.map (MulAut.conj g).toMonoidHom

theorem mem_cj {g x : Γ} {U : Subgroup Γ} : x ∈ cj g U ↔ g⁻¹ * x * g ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    show g⁻¹ * (g * y * g⁻¹) * g ∈ U
    rw [this]
    exact hy
  · intro h
    exact ⟨g⁻¹ * x * g, h, by simp [mul_assoc]⟩

theorem cj_cj (g k : Γ) (U : Subgroup Γ) : cj g (cj k U) = cj (g * k) U := by
  ext x
  simp [mem_cj, mul_assoc]

theorem cj_eq_of_mem_normalizer {g : Γ} {U : Subgroup Γ} (hg : g ∈ normalizer (U : Set Γ)) :
    cj g U = U := by
  ext x
  rw [mem_cj]
  have := (Subgroup.mem_normalizer_iff.1 hg) (g⁻¹ * x * g)
  have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
  rw [e] at this
  exact this

theorem ti_mem_normalizer {U : Subgroup Γ}
    (hTI : ∀ g : Γ, g ∉ normalizer (U : Set Γ) → U ⊓ cj g U = ⊥)
    {g1 g2 x : Γ} (h1 : x ∈ cj g1 U) (h2 : x ∈ cj g2 U) (hx : x ≠ 1) :
    g1⁻¹ * g2 ∈ normalizer (U : Set Γ) := by
  by_contra hk
  have := hTI _ hk
  have hy : g1⁻¹ * x * g1 ∈ U ⊓ cj (g1⁻¹ * g2) U := by
    refine ⟨mem_cj.1 h1, mem_cj.2 ?_⟩
    have e : (g1⁻¹ * g2)⁻¹ * (g1⁻¹ * x * g1) * (g1⁻¹ * g2) = g2⁻¹ * x * g2 := by group
    rw [e]
    exact mem_cj.1 h2
  rw [this, mem_bot] at hy
  apply hx
  have : x = g1 * (g1⁻¹ * x * g1) * g1⁻¹ := by group
  rw [this, hy]; group

theorem cj_eq_of_ti {U : Subgroup Γ}
    (hTI : ∀ g : Γ, g ∉ normalizer (U : Set Γ) → U ⊓ cj g U = ⊥)
    {g1 g2 x : Γ} (h1 : x ∈ cj g1 U) (h2 : x ∈ cj g2 U) (hx : x ≠ 1) :
    cj g1 U = cj g2 U := by
  have hk := ti_mem_normalizer hTI h1 h2 hx
  have : g2 = g1 * (g1⁻¹ * g2) := by group
  rw [this, ← cj_cj, cj_eq_of_mem_normalizer hk]

theorem exists_le_cj {U : Subgroup Γ} (hU : IsPGroup p U) (hUs : ¬ p ∣ U.index)
    {Q : Subgroup Γ} (hQ : IsPGroup p Q) : ∃ g : Γ, Q ≤ cj g U := by
  obtain ⟨Q', hQ'⟩ := hQ.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ (hU.toSylow hUs) Q'
  refine ⟨g, hQ'.trans ?_⟩
  rw [← hg]
  intro x hx
  rw [Sylow.coe_subgroup_smul, mem_pointwise_smul_iff_inv_smul_mem] at hx
  rw [mem_cj]
  simpa [MulAut.conj_inv_apply] using hx

/-- Sylow conjugacy inside a subgroup `H`, phrased for subgroups of the ambient group. -/
theorem exists_le_cj_sylow (H : Subgroup Γ) (P : Sylow p H) {Q : Subgroup Γ} (hQ : IsPGroup p Q)
    (hQH : Q ≤ H) : ∃ h ∈ H, Q ≤ cj h ((P : Subgroup H).map H.subtype) := by
  have hQ' : IsPGroup p (Q.subgroupOf H) := by
    refine (hQ.of_equiv (Subgroup.subgroupOfEquivOfLe hQH).symm)
  obtain ⟨P', hP'⟩ := hQ'.exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H P P'
  refine ⟨h, h.2, fun x hx => ?_⟩
  have hx1 : (⟨x, hQH hx⟩ : H) ∈ P' := hP' (by simpa [Subgroup.mem_subgroupOf] using hx)
  rw [← hh] at hx1
  have hx2 : (⟨x, hQH hx⟩ : H) ∈ ((h • P : Sylow p H) : Subgroup H) := hx1
  rw [Sylow.coe_subgroup_smul, mem_pointwise_smul_iff_inv_smul_mem] at hx2
  rw [mem_cj]
  refine ⟨_, hx2, ?_⟩
  simp [MulAut.conj_inv_apply]

theorem exists_mem_normalizer
    (U : Subgroup Γ) (hU : IsPGroup p U) (hUs : ¬ p ∣ U.index)
    (hTI : ∀ g : Γ, g ∉ normalizer (U : Set Γ) → U ⊓ cj g U = ⊥)
    (H : Subgroup Γ) (hH : ∀ g : Γ, H ⊓ cj g U ≠ ⊥) (g : Γ) :
    ∃ h ∈ H, h⁻¹ * g ∈ normalizer (U : Set Γ) := by
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  set S0 : Subgroup Γ := (P : Subgroup H).map H.subtype with hS0
  have hS0p : IsPGroup p S0 := P.isPGroup'.map _
  have hcjp : ∀ k : Γ, IsPGroup p (cj k U) := fun k => hU.map _
  have hcjS : ∀ k : Γ, IsPGroup p (cj k S0) := fun k => hS0p.map _
  have key : ∀ g : Γ, ∃ h ∈ H, cj h S0 ≤ cj g U ∧ ∃ y ∈ S0, y ≠ 1 := by
    intro g
    obtain ⟨x, hx⟩ := (Subgroup.ne_bot_iff_exists_ne_one.1 (hH g))
    have hxH : (x : Γ) ∈ H := (x.2).1
    have hxg : (x : Γ) ∈ cj g U := (x.2).2
    have hx1 : (x : Γ) ≠ 1 := fun h => hx (Subtype.ext h)
    have hQp : IsPGroup p (Subgroup.zpowers (x : Γ)) :=
      (hcjp g).to_le ((Subgroup.zpowers_le).2 hxg)
    obtain ⟨h, hh, hQ⟩ := exists_le_cj_sylow H P hQp ((Subgroup.zpowers_le).2 hxH)
    have hxS : (x : Γ) ∈ cj h S0 := hQ (Subgroup.mem_zpowers _)
    obtain ⟨g', hg'⟩ := exists_le_cj hU hUs (hcjS h)
    have := cj_eq_of_ti hTI (hg' hxS) hxg hx1
    refine ⟨h, hh, this ▸ hg', h⁻¹ * x * h, mem_cj.1 hxS, ?_⟩
    intro e
    apply hx1
    have : (x : Γ) = h * (h⁻¹ * x * h) * h⁻¹ := by group
    rw [this, e]; group
  obtain ⟨h1, hh1, hs1, y, hy, hy1⟩ := key 1
  obtain ⟨h2, hh2, hs2, -⟩ := key g
  refine ⟨h2 * h1⁻¹, H.mul_mem hh2 (H.inv_mem hh1), ?_⟩
  have hz2 : h2 * y * h2⁻¹ ∈ cj g U := hs2 ⟨y, hy, rfl⟩
  have hz1 : h2 * y * h2⁻¹ ∈ cj (h2 * h1⁻¹) U := by
    have h1' : h1 * y * h1⁻¹ ∈ cj 1 U := hs1 ⟨y, hy, rfl⟩
    rw [mem_cj] at h1' ⊢
    have e : (h2 * h1⁻¹)⁻¹ * (h2 * y * h2⁻¹) * (h2 * h1⁻¹) = h1 * y * h1⁻¹ := by group
    rw [e]
    simpa using h1'
  have hne : h2 * y * h2⁻¹ ≠ 1 := by
    intro e
    apply hy1
    have : y = h2⁻¹ * (h2 * y * h2⁻¹) * h2 := by group
    rw [this, e]; group
  exact ti_mem_normalizer hTI hz1 hz2 hne

end Sylow

section TI2

variable {Γ E : Type*} [Group Γ] [Finite Γ] [MulAction Γ E] [Finite E] {p : ℕ} [Fact p.Prime]

theorem ti_dvd [Nonempty E] [IsPretransitive Γ E]
    (U : Subgroup Γ) (hU : IsPGroup p U) (hUs : ¬ p ∣ U.index)
    (hTI : ∀ g : Γ, g ∉ normalizer (U : Set Γ) → U ⊓ cj g U = ⊥)
    (hE : Nat.card E < Nat.card U) :
    Nat.card E ∣ Nat.card (normalizer (U : Set Γ)) := by
  obtain ⟨e⟩ := ‹Nonempty E›
  set H := stabilizer Γ e
  have hH : ∀ g : Γ, H ⊓ cj g U ≠ ⊥ := by
    intro g
    rw [inf_comm]
    apply exists_ne_one_mem_stabilizer _ e
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
    exact hE
  set B := normalizer (U : Set Γ)
  have htrans : ∀ e' : E, ∃ b ∈ B, b • e = e' := by
    intro e'
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ e e'
    obtain ⟨h, hh, hB⟩ := exists_mem_normalizer U hU hUs hTI H hH g⁻¹
    refine ⟨g * h, ?_, ?_⟩
    · have := B.inv_mem hB
      simpa using this
    · rw [mul_smul, (mem_stabilizer_iff.1 hh)]
  have h1 : Nat.card (MulAction.orbit B e) * Nat.card (stabilizer B e) = Nat.card B := by
    have a1 : Nat.card (stabilizer B e) * (stabilizer B e).index = Nat.card B :=
      Subgroup.card_mul_index _
    have a2 : (stabilizer B e).index = Nat.card (MulAction.orbit B e) := by
      rw [MulAction.index_stabilizer, Nat.card_coe_set_eq]
    rw [← a1, a2, mul_comm]
  have hor : Nat.card (MulAction.orbit B e) = Nat.card E := by
    apply Nat.card_congr
    refine Equiv.subtypeUnivEquiv (fun e' => ?_)
    obtain ⟨b, hb, rfl⟩ := htrans e'
    exact ⟨⟨b, hb⟩, rfl⟩
  exact ⟨_, h1.symm.trans (by rw [hor])⟩

end TI2

end TI

end CFSG.Applications.LeanEval.FiveTransitive
