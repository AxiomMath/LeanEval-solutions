module

public import LeanEval.FiveTransitive.Lie2AGeomIso
public import LeanEval.FiveTransitive.Lie2AGeomConj
public import LeanEval.FiveTransitive.Lie2AHeis

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary
open scoped Pointwise

variable {K : Type} [Field K] {σ : K ≃+* K} {n : ℕ} {e : Fin n → K}

/-- `Zg` is nontrivial. -/
theorem Zg_ne_bot (hσ : IsUnitaryInvolution σ) (he : herm σ e e = 0) (he0 : e ≠ 0)
    {v0 : Fin n → K} (hv0 : herm σ e v0 = 1) : Zg σ e he ≠ ⊥ := by
  obtain ⟨τ, hτ0, hτ⟩ := hσ.exists_traceZero
  intro h
  have hmem : tv hσ.invol he hτ ∈ Zg σ e he := mem_Zg.mpr ⟨τ, hτ, fun v => tv_smul hσ.invol he hτ v⟩
  rw [h, Subgroup.mem_bot] at hmem
  have := tv_smul hσ.invol he hτ v0
  rw [hmem, one_smul, hv0, mul_one] at this
  have h2 : τ = 0 ∨ e = 0 := by simpa using this
  rcases h2 with h3 | h3
  · exact hτ0 h3
  · exact he0 h3

/-- **Core orbit bound.** If `SU(n, K)` acts on a finite set `Ω` so that no nontrivial root element
acts trivially, then `|Ω| ≥ Q^(n-1)` (`Q = |Fix σ|`). -/
theorem su_card_ge {p : ℕ} [Fact p.Prime] [CharP K p] [Finite K] (hσ : IsUnitaryInvolution σ)
    (hn : 3 ≤ n) (he : herm σ e e = 0) (he0 : e ≠ 0) {Ω : Type} [MulAction (SUid σ n) Ω]
    [Finite Ω] (hfaith : ∀ z ∈ Zg σ e he, (∀ y : Ω, z • y = y) → z = 1) :
    fixCard σ ^ (n - 1) ≤ Nat.card Ω := by
  classical
  obtain ⟨v0, -, hv0⟩ := exists_partner hσ he0 he
  obtain ⟨Y, hYp, hYe, hYd⟩ := exists_complement he he0 ⟨v0, hv0⟩
  have hEcard := card_Eg_ge hσ he he0 hv0 hYp hYe hYd
  set Z' : Subgroup (Pg σ e he0) := (Zg σ e he).subgroupOf (Pg σ e he0) with hZ'
  set E' : Subgroup (Pg σ e he0) := (Eg σ e).subgroupOf (Pg σ e he0) with hE'
  haveI hZnormal : Z'.Normal := ⟨fun x hx g =>
    Zg_conj_mem hσ.invol he he0 g.2 (Subgroup.mem_subgroupOf.mp hx)⟩
  have hZE : Z' ≤ E' := fun x hx => Zg_le_Eg he (Subgroup.mem_subgroupOf.mp hx)
  have hZne : Z' ≠ ⊥ := by
    intro h
    apply Zg_ne_bot hσ he he0 hv0
    rw [eq_bot_iff]
    intro z hz
    have hzP : z ∈ Pg σ e he0 := Eg_le_Pg he0 (Zg_le_Eg he hz)
    have : (⟨z, hzP⟩ : Pg σ e he0) ∈ Z' := Subgroup.mem_subgroupOf.mpr hz
    rw [h, Subgroup.mem_bot] at this
    rw [Subgroup.mem_bot]
    exact congrArg Subtype.val this
  have hfaith' : ∀ z ∈ Z', (∀ y : Ω, z • y = y) → z = 1 := by
    intro z hz hy
    have := hfaith (z : SUid σ n) (Subgroup.mem_subgroupOf.mp hz) (fun y => hy y)
    exact Subtype.ext this
  have hE : fixCard σ * fixCard σ ^ (n - 2) * fixCard σ ^ (n - 2) ≤ Nat.card E' := by
    have h1 : Nat.card E' = Nat.card (Eg σ e) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Eg_le_Pg he0)).toEquiv
    rw [h1]
    refine le_trans (le_of_eq ?_) hEcard
    rw [two_mul, pow_add]; ring
  have hEZ : ∀ a ∈ E', ∀ b ∈ E', a * b * a⁻¹ * b⁻¹ ∈ Z' := fun a ha b hb =>
    Subgroup.mem_subgroupOf.mpr (comm_mem_Zg hσ he he0 (Subgroup.mem_subgroupOf.mp ha)
      (Subgroup.mem_subgroupOf.mp hb))
  have hcentral : ∀ a ∈ E', ∀ z ∈ Z', a * z * a⁻¹ = z := fun a ha z hz =>
    Subtype.ext (Eg_comm_Zg he (Subgroup.mem_subgroupOf.mp ha) (Subgroup.mem_subgroupOf.mp hz))
  have hiso : ∀ Z0 : Subgroup (Pg σ e he0), Z0 ≤ Z' → Z0 ≠ Z' → ∀ A : Subgroup (Pg σ e he0), A ≤ E' →
      (∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) →
      Nat.card A ≤ fixCard σ ^ (n - 2) * Nat.card ↥(A ⊓ Z') := by
    intro Z0 hZ0Z hZ0ne A hAE hcomm
    set ι := (Pg σ e he0).subtype with hι
    have hinj : Function.Injective ι := Subtype.val_injective
    have hZ0'' : Z0.map ι ≤ Zg σ e he := by
      rintro x ⟨z, hz, rfl⟩
      exact Subgroup.mem_subgroupOf.mp (hZ0Z hz)
    have hne'' : Z0.map ι ≠ Zg σ e he := by
      intro h
      apply hZ0ne
      refine le_antisymm hZ0Z (fun z hz => ?_)
      have : ι z ∈ Z0.map ι := by rw [h]; exact Subgroup.mem_subgroupOf.mp hz
      obtain ⟨w, hw, hwz⟩ := this
      rw [← hinj hwz]; exact hw
    have hA'' : A.map ι ≤ Eg σ e := by
      rintro x ⟨a, ha, rfl⟩
      exact Subgroup.mem_subgroupOf.mp (hAE ha)
    have hcomm'' : ∀ a ∈ A.map ι, ∀ b ∈ A.map ι, a * b * a⁻¹ * b⁻¹ ∈ Z0.map ι := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a * b * a⁻¹ * b⁻¹, hcomm a ha b hb, by simp⟩
    have h1 := hiso_geom hσ he he0 hZ0'' hne'' hA'' hcomm''
    rw [Subgroup.card_map_of_injective hinj] at h1
    refine h1.trans (Nat.mul_le_mul_left _ ?_)
    refine Nat.card_le_card_of_surjective
      (fun a : ↥(A ⊓ Z') => (⟨ι a.1, Subgroup.mem_map_of_mem ι a.2.1,
        Subgroup.mem_subgroupOf.mp a.2.2⟩ : ↥(A.map ι ⊓ Zg σ e he))) ?_
    rintro ⟨x, hxA, hxZ⟩
    obtain ⟨a, ha, rfl⟩ := hxA
    exact ⟨⟨a, ha, Subgroup.mem_subgroupOf.mpr hxZ⟩, rfl⟩
  have hconj : ∀ Z0 : Subgroup (Pg σ e he0), Z0 ≤ Z' → Z0 ≠ Z' →
      Nat.card ↥Z0 ≤ Nat.card (Set.range fun k : Pg σ e he0 => Z0.map (MulAut.conj k).toMonoidHom) := by
    intro Z0 hZ0Z hZ0ne
    set ι := (Pg σ e he0).subtype with hι
    have hinj : Function.Injective ι := Subtype.val_injective
    have hZ0'' : Z0.map ι ≤ Zg σ e he := by
      rintro x ⟨z, hz, rfl⟩
      exact Subgroup.mem_subgroupOf.mp (hZ0Z hz)
    have hne'' : Z0.map ι ≠ Zg σ e he := by
      intro h
      apply hZ0ne
      refine le_antisymm hZ0Z (fun z hz => ?_)
      have : ι z ∈ Z0.map ι := by rw [h]; exact Subgroup.mem_subgroupOf.mp hz
      obtain ⟨w, hw, hwz⟩ := this
      rw [← hinj hwz]; exact hw
    have h1 := hconj_geom hσ hn he he0 hv0 hZ0'' hne''
    rw [Subgroup.card_map_of_injective hinj] at h1
    refine h1.trans ?_
    have hcomm : ∀ k : Pg σ e he0, (Z0.map (MulAut.conj k).toMonoidHom).map ι =
        (Z0.map ι).map (MulAut.conj (k : SUid σ n)).toMonoidHom := by
      intro k
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1
    refine Nat.card_le_card_of_surjective
      (fun W : Set.range fun k : Pg σ e he0 => Z0.map (MulAut.conj k).toMonoidHom =>
        (⟨W.1.map ι, ?_⟩ : Set.range fun g : Pg σ e he0 =>
          (Z0.map ι).map (MulAut.conj (g : SUid σ n)).toMonoidHom)) ?_
    · obtain ⟨k, hk⟩ := W.2
      exact ⟨k, by rw [← hk, hcomm]⟩
    · rintro ⟨_, k, rfl⟩
      exact ⟨⟨_, k, rfl⟩, Subtype.ext (hcomm k)⟩
  obtain ⟨y, hy⟩ := heis_orbit_bound (Ω := Ω) E' Z' hZE (fixCard σ) (fixCard σ ^ (n - 2)) hZne
    hfaith' hE hEZ hcentral hiso hconj
  have h2 : (MulAction.orbit (Pg σ e he0) y).ncard ≤ Nat.card Ω := by
    calc (MulAction.orbit (Pg σ e he0) y).ncard ≤ (Set.univ : Set Ω).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = Nat.card Ω := by rw [Set.ncard_univ]
  have h3 : n - 1 = (n - 2) + 1 := by omega
  rw [h3, pow_succ']
  exact hy.trans h2

end CFSG.Applications.LeanEval.FiveTransitive
