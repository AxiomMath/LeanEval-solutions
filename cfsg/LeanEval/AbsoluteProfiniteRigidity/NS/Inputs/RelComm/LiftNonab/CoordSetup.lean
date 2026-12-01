module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Setup
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Coordinates on a minimal normal subgroup `N = T₀ × ⋯ × T_{n-1}`

`N` normalises each `T j`; `G` is transitive on the factors; `N ≅ (Fin n → T i₀)` with the
`i`-th factor of `N` corresponding to the `i`-th coordinate. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G] {N : Subgroup G} {n : ℕ} {T : Fin n → Subgroup G}

theorem NonabSetup.mem_conj_T_iff (hS : NonabSetup N T) {g : G} (hg : g ∈ N) (j : Fin n) (x : G) :
    g * x * g⁻¹ ∈ T j ↔ x ∈ T j := by
  have hN : N ≤ Subgroup.normalizer (T j : Set G) := by
    rw [← hS.iSup_eq]
    refine iSup_le fun i g hg => ?_
    rw [Subgroup.mem_normalizer_iff]
    intro h
    by_cases hij : i = j
    · subst hij
      constructor
      · intro hh; exact mul_mem (mul_mem hg hh) (inv_mem hg)
      · intro hh
        have := mul_mem (mul_mem (inv_mem hg) hh) hg
        simpa [mul_assoc] using this
    · have hc : ∀ k ∈ T j, g * k * g⁻¹ = k := by
        intro k hk
        rw [mul_inv_eq_iff_eq_mul]; exact hS.comm i j hij g hg k hk
      constructor
      · intro hh; rw [hc _ hh]; exact hh
      · intro hh
        have : g⁻¹ * (g * h * g⁻¹) * g = h := by group
        have h2 : g⁻¹ * (g * h * g⁻¹) * g = g * h * g⁻¹ := by
          have := hc ((g * h * g⁻¹)) hh
          have h3 : g⁻¹ * (g * h * g⁻¹) * g = g * h * g⁻¹ := by
            have := hS.comm i j hij g⁻¹ (inv_mem hg) _ hh
            rw [this]; group
          exact h3
        rw [← this, h2]; exact hh
  have := Subgroup.mem_normalizer_iff.1 (hN hg) x
  exact this.symm

theorem NonabSetup.map_conj_T (hS : NonabSetup N T) {g : G} (hg : g ∈ N) (j : Fin n) :
    (T j).map (MulAut.conj g).toMonoidHom = T j := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact (hS.mem_conj_T_iff hg j t).2 ht
  · intro hx
    refine ⟨g⁻¹ * x * g, ?_, by group⟩
    have := (hS.mem_conj_T_iff (inv_mem hg) j x).2 hx
    simpa using this

theorem NonabSetup.exists_conj_eq (hS : NonabSetup N T) (i0 j : Fin n) :
    ∃ x : G, (T i0).map (MulAut.conj x).toMonoidHom = T j := by
  haveI := hS.normal
  by_contra hno
  push Not at hno
  have hne : T i0 ≠ ⊥ := by
    intro h
    apply hS.nonab_factor i0
    rw [h]; exact ⟨⟨fun a b => by
      have ha := (Subgroup.mem_bot.1 a.2); have hb := (Subgroup.mem_bot.1 b.2)
      exact Subtype.ext (by simp [ha, hb])⟩⟩
  have hcl : Subgroup.normalClosure (T i0 : Set G) = N := by
    have hle : Subgroup.normalClosure (T i0 : Set G) ≤ N :=
      Subgroup.normalClosure_le_normal (hS.le i0)
    rcases hS.minimal _ inferInstance hle with h | h
    · exfalso; apply hne
      rw [eq_bot_iff]
      intro x hx
      have := Subgroup.subset_normalClosure (s := (T i0 : Set G)) hx
      rw [h] at this; exact this
    · exact h
  have hTj : T j ≤ Subgroup.normalClosure (T i0 : Set G) := by rw [hcl]; exact hS.le j
  have hcent : Subgroup.normalClosure (T i0 : Set G) ≤ Subgroup.centralizer (T j : Set G) := by
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro g hg
    obtain ⟨a, ha, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 hg
    obtain ⟨c, hc⟩ := isConj_iff.1 hconj
    obtain ⟨k, hk⟩ := hS.perm c i0
    have hkj : k ≠ j := by
      rintro rfl; exact hno c hk
    have hgk : g ∈ T k := by
      rw [← hk, ← hc]; exact ⟨a, ha, by simp⟩
    intro t ht
    exact (hS.comm k j hkj g hgk t ht).symm
  apply hS.nonab_factor j
  refine ⟨⟨fun a b => ?_⟩⟩
  exact Subtype.ext ((hcent (hTj b.2)) a a.2)

/-- **Coordinates.** `N ≅ (Fin n → T i₀)`, the `i`-th factor `T i` corresponding to the `i`-th
coordinate. -/
theorem NonabSetup.exists_coord [Finite G] (hS : NonabSetup N T) (i0 : Fin n) :
    ∃ Ψ : N ≃* (Fin n → T i0), ∀ (i : Fin n) (x : N),
      (x : G) ∈ T i ↔ ∃ a, Ψ x = Pi.mulSingle i a := by
  classical
  choose x hx using hS.exists_conj_eq i0
  let e : ∀ i, T i0 ≃* T i := fun i =>
    ((T i0).equivMapOfInjective (MulAut.conj (x i)).toMonoidHom
      (MulAut.conj (x i)).injective).trans (MulEquiv.subgroupCongr (hx i))
  let f : ∀ i, T i0 →* N := fun i => (Subgroup.inclusion (hS.le i)).comp (e i).toMonoidHom
  have hfv : ∀ i a, ((f i a : N) : G) = (e i a : G) := fun i a => rfl
  have hcomm : Pairwise fun i j : Fin n => ∀ a b, Commute (f i a) (f j b) := by
    intro i j hij a b
    exact Subtype.ext (hS.comm i j hij _ (e i a).2 _ (e j b).2)
  let φ := MonoidHom.noncommPiCoprod f hcomm
  have hφs : ∀ i a, φ (Pi.mulSingle i a) = f i a := fun i a => MonoidHom.noncommPiCoprod_mulSingle f i a
  have hsurj : Function.Surjective φ := by
    have hle' : (⨆ i, T i) ≤ φ.range.map N.subtype := by
      refine iSup_le fun i t ht => ?_
      refine ⟨⟨t, hS.le i ht⟩, ⟨(e i).symm ⟨t, ht⟩ |> Pi.mulSingle i, ?_⟩, rfl⟩
      rw [hφs]; apply Subtype.ext; rw [hfv]; simp
    have hle : N ≤ φ.range.map N.subtype := hS.iSup_eq ▸ hle'
    intro y
    obtain ⟨z, ⟨w, rfl⟩, hz⟩ := hle y.2
    exact ⟨w, Subtype.ext hz⟩
  have hcard : Nat.card (Fin n → T i0) = Nat.card N := by
    rw [hS.card_eq, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
      Finset.prod_congr rfl (fun i _ => (Nat.card_congr (e i).toEquiv).symm)]
    simp
  have hbij : Function.Bijective φ := hsurj.bijective_of_nat_card_le hcard.le
  let Ψ : N ≃* (Fin n → T i0) := (MulEquiv.ofBijective φ hbij).symm
  refine ⟨Ψ, fun i y => ?_⟩
  constructor
  · intro hy
    refine ⟨(e i).symm ⟨y, hy⟩, ?_⟩
    rw [MulEquiv.symm_apply_eq]
    rw [MulEquiv.ofBijective_apply, hφs]; apply Subtype.ext; rw [hfv]; simp
  · rintro ⟨a, ha⟩
    have : y = φ (Pi.mulSingle i a) := by
      have := congrArg (MulEquiv.ofBijective φ hbij) ha
      simpa [Ψ] using this
    rw [this, hφs, hfv]
    exact (e i a).2

end NikolovSegal.RelComm
