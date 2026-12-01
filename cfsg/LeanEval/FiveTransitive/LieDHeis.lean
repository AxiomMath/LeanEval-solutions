module

public import LeanEval.FiveTransitive.LieBHeisGen

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open MulAction Pointwise

variable {K Ω : Type} [Group K] [Finite K] [MulAction K Ω]

/-- `heis2R_orbit_bound` with faithfulness replaced by the hypothesis that `Z` acts nontrivially. -/
theorem heis2R_orbit_bound_nt [Finite Ω]
    (E Z : Subgroup K) [E.Normal] [Z.Normal] (hZE : Z ≤ E) (Q M : ℕ) (hZc : Nat.card Z = Q)
    (hQ : 2 ≤ Q) (Rr : ℕ) (hR1 : 1 ≤ Rr) (hMR : Rr ≤ M) (hE : Nat.card E = Q * M * M) (hMQ : Q ≤ M)
    (hEZ : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z)
    (hcentral : ∀ e ∈ E, ∀ z ∈ Z, e * z * e⁻¹ = z)
    (hiso : ∀ Z0 : Subgroup K, Z0 ≤ Z → Z0 ≠ Z → ∀ A : Subgroup K, A ≤ E →
      (∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) → Nat.card A ≤ M * Nat.card ↥(A ⊓ Z))
    (hirr : ∀ A : Subgroup K, Z ≤ A → A ≤ E → A.Normal → A = Z ∨ A = E)
    (hL : ∀ K' : Subgroup K, E ≤ K' → K' ≠ ⊤ → Rr ≤ K'.index)
    (hfy : ∃ y0 : Ω, Z ⊓ stabilizer K y0 ≠ Z) :
    ∃ y : Ω, 2 * Rr * M ≤ (MulAction.orbit K y).ncard := by
  classical
  obtain ⟨y, hy⟩ := hfy
  refine ⟨y, ?_⟩
  set Zy := Z ⊓ stabilizer K y with hZy
  set Ey := E ⊓ stabilizer K y with hEy
  have hQpos : 0 < Q := by omega
  have hMpos : 0 < M := by omega
  have hZy2 : 2 * Nat.card Zy ≤ Q := by
    obtain ⟨c, hc⟩ : Nat.card Zy ∣ Nat.card Z := Subgroup.card_dvd_of_le (inf_le_left : Zy ≤ Z)
    rw [hZc] at hc
    have hzpos : 0 < Nat.card Zy := Nat.card_pos
    have hc1 : c ≠ 1 := by
      rintro rfl
      apply hy
      exact Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hZc, hc]; simp)
    have hc0 : c ≠ 0 := by rintro rfl; omega
    have : 2 ≤ c := by omega
    rw [hc]; nlinarith
  have hEorb := heis_E_orbit (Ω := Ω) E Z hZE Q M hE.ge hEZ hiso y hy
  have hmulE := heis2_stab_card E y
  set o := (orbit E y).ncard with ho
  have ho2 : 2 * M ≤ o := by
    have : 2 * (Q * M) ≤ Q * o := by nlinarith
    have h2 : Q * (2 * M) ≤ Q * o := by nlinarith
    exact Nat.le_of_mul_le_mul_left h2 hQpos
  have hoK : o ≤ (orbit K y).ncard :=
    Set.ncard_le_ncard (by rintro _ ⟨⟨e, he⟩, rfl⟩; exact ⟨e, rfl⟩) (Set.toFinite _)
  by_cases hT : stabilizer K y ⊔ E = ⊤
  · -- Case A
    have hEyE : Ey ≤ E := inf_le_left
    have hstabE : ∀ k ∈ stabilizer K y, ∀ x ∈ Ey, k * x * k⁻¹ ∈ Ey := by
      intro k hk x hx
      refine ⟨Subgroup.Normal.conj_mem inferInstance x hx.1 k, ?_⟩
      have h1 := mem_stabilizer_iff.mp hk
      have h2 := mem_stabilizer_iff.mp hx.2
      have h3 : k⁻¹ • y = y := by rw [inv_smul_eq_iff, h1]
      show (k * x * k⁻¹) • y = y
      simp [mul_smul, h1, h2, h3]
    set B := Ey ⊔ Z with hB
    have hBprod : ∀ b ∈ B, ∃ a ∈ Ey, ∃ z ∈ Z, b = a * z := by
      intro b hb
      have : b ∈ ((Ey : Set K) * (Z : Set K)) := by
        rw [← Subgroup.mul_normal Ey Z]; exact hb
      obtain ⟨a, ha, z, hz, rfl⟩ := Set.mem_mul.mp this
      exact ⟨a, ha, z, hz, rfl⟩
    have hEyB : Ey ≤ B := le_sup_left
    have hZB : Z ≤ B := le_sup_right
    have hK1 : ∀ k ∈ stabilizer K y, ∀ b ∈ B, k * b * k⁻¹ ∈ B := by
      intro k hk b hb
      obtain ⟨a, ha, z, hz, rfl⟩ := hBprod b hb
      have : k * (a * z) * k⁻¹ = (k * a * k⁻¹) * (k * z * k⁻¹) := by group
      rw [this]
      exact B.mul_mem (hEyB (hstabE k hk a ha)) (hZB (Subgroup.Normal.conj_mem inferInstance z hz k))
    have hK2 : ∀ e ∈ E, ∀ b ∈ B, e * b * e⁻¹ ∈ B := by
      intro e he b hb
      obtain ⟨a, ha, z, hz, rfl⟩ := hBprod b hb
      have : e * (a * z) * e⁻¹ = (e * a * e⁻¹ * a⁻¹) * a * (e * z * e⁻¹) := by group
      rw [this, hcentral e he z hz]
      exact B.mul_mem (B.mul_mem (hZB (hEZ e he a (hEyE ha))) (hEyB ha)) (hZB hz)
    have hnorm : ∀ g : K, (∀ b ∈ B, g * b * g⁻¹ ∈ B) → (∀ b ∈ B, g⁻¹ * b * g⁻¹⁻¹ ∈ B) →
        g ∈ Subgroup.normalizer (B : Set K) := by
      intro g h1 h2
      rw [Subgroup.mem_normalizer_iff]
      intro h
      refine ⟨h1 h, fun hh => ?_⟩
      have := h2 _ hh
      simpa [mul_assoc] using this
    have hNtop : Subgroup.normalizer (B : Set K) = ⊤ := by
      rw [eq_top_iff, ← hT]
      apply sup_le
      · intro k hk
        exact hnorm k (hK1 k hk) (hK1 k⁻¹ (inv_mem hk))
      · intro e he
        exact hnorm e (hK2 e he) (hK2 e⁻¹ (inv_mem he))
    haveI hBn : B.Normal := Subgroup.normalizer_eq_top_iff.mp hNtop
    have hBE : B ≤ E := sup_le hEyE hZE
    have hEyZy : Ey ⊓ Z ≤ Zy := fun x hx => ⟨hx.2, hx.1.2⟩
    rcases hirr B hZB hBE hBn with hBZ | hBE'
    · have hEyZ : Ey ≤ Zy := fun x hx => ⟨hBZ ▸ hEyB hx, hx.2⟩
      have h1 : Nat.card Ey ≤ Nat.card Zy := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hEyZ)
      have h2 : Nat.card Ey * o ≤ Nat.card Zy * o := Nat.mul_le_mul_right _ h1
      have h3 : Q * M * M ≤ Nat.card Zy * o := by rw [← hE, ← hmulE]; exact h2
      have h4 : Q * (2 * M * M) ≤ Q * o := by nlinarith
      have h5 : 2 * M * M ≤ o := Nat.le_of_mul_le_mul_left h4 hQpos
      nlinarith
    · exfalso
      have hsurj : Function.Surjective (fun p : Ey × Z => (⟨(p.1 : K) * p.2, E.mul_mem (hEyE p.1.2) (hZE p.2.2)⟩ : E)) := by
        rintro ⟨e, he⟩
        obtain ⟨a, ha, z, hz, rfl⟩ := hBprod e (hBE' ▸ he)
        exact ⟨(⟨a, ha⟩, ⟨z, hz⟩), rfl⟩
      have h1 : Nat.card E ≤ Nat.card Ey * Q := by
        have := Nat.card_le_card_of_surjective _ hsurj
        rwa [Nat.card_prod, hZc] at this
      have hcomm : ∀ a ∈ Ey, ∀ b ∈ Ey, a * b * a⁻¹ * b⁻¹ ∈ Zy := by
        intro a ha b hb
        refine ⟨hEZ a ha.1 b hb.1, ?_⟩
        have h1 := mem_stabilizer_iff.mp ha.2
        have h2 := mem_stabilizer_iff.mp hb.2
        have h3 : a⁻¹ • y = y := by rw [inv_smul_eq_iff, h1]
        have h4 : b⁻¹ • y = y := by rw [inv_smul_eq_iff, h2]
        show (a * b * a⁻¹ * b⁻¹) • y = y
        simp [mul_smul, h1, h2, h3, h4]
      have h2 := hiso Zy inf_le_left hy Ey hEyE hcomm
      have h3 : Nat.card (Ey ⊓ Z : Subgroup K) ≤ Nat.card Zy := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hEyZy)
      have h4 : Q * M * M ≤ Q * M * Nat.card Zy := by
        calc Q * M * M = Nat.card E := hE.symm
          _ ≤ Nat.card Ey * Q := h1
          _ ≤ (M * Nat.card Zy) * Q :=
              Nat.mul_le_mul_right _ (h2.trans (Nat.mul_le_mul_left _ h3))
          _ = Q * M * Nat.card Zy := by ring
      have h5 : M ≤ Nat.card Zy := Nat.le_of_mul_le_mul_left h4 (Nat.mul_pos hQpos hMpos)
      have hzpos : 0 < Nat.card Zy := Nat.card_pos
      omega
  · -- Case B
    have h1 := hL (stabilizer K y ⊔ E) le_sup_right hT
    have h2 := Subgroup.relIndex_mul_index (le_sup_left : stabilizer K y ≤ stabilizer K y ⊔ E)
    have hne : (stabilizer K y).relIndex (stabilizer K y ⊔ E) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h2
      exact Subgroup.index_ne_zero_of_finite h2.symm
    have h3 := Subgroup.relIndex_le_of_le_right (H := stabilizer K y) (le_sup_right : E ≤ stabilizer K y ⊔ E) hne
    rw [← heis2_orbit_eq_relIndex] at h3
    rw [index_stabilizer] at h2
    have h4 : o * Rr ≤ (orbit K y).ncard := by
      rw [← h2]
      exact Nat.mul_le_mul h3 h1
    nlinarith


theorem HeisData.orbit_bound_nt {G0 : Type} [Group G0] [Finite G0] {Kg E Z : Subgroup G0} {q M R : ℕ}
    (hd : HeisData Kg E Z q M R) (hq : 2 ≤ q) (hqM : q ≤ M) (hR1 : 1 ≤ R) (hRM : R ≤ M)
    {Ω : Type} [MulAction ↥Kg Ω] [Finite Ω]
    (hfy : ∃ y : Ω, Z.subgroupOf Kg ⊓ stabilizer ↥Kg y ≠ Z.subgroupOf Kg) :
    ∃ y : Ω, 2 * R * M ≤ (orbit ↥Kg y).ncard := by
  classical
  set E' : Subgroup ↥Kg := E.subgroupOf Kg with hE'
  set Z' : Subgroup ↥Kg := Z.subgroupOf Kg with hZ'
  have hZK : Z ≤ Kg := hd.ZE.trans hd.EK
  haveI hEn : E'.Normal := ⟨fun x hx g => by
    rw [hE', Subgroup.mem_subgroupOf] at hx ⊢
    exact hd.normE g g.2 x hx⟩
  haveI hZn : Z'.Normal := ⟨fun x hx g => by
    rw [hZ', Subgroup.mem_subgroupOf] at hx ⊢
    exact hd.normZ g g.2 x hx⟩
  have hcE : Nat.card E' = Nat.card E := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hd.EK).toEquiv
  have hcZ : Nat.card Z' = Nat.card Z := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZK).toEquiv
  have hisoK : ∀ Z0 : Subgroup ↥Kg, Z0 ≤ Z' → Z0 ≠ Z' → ∀ A : Subgroup ↥Kg, A ≤ E' →
      (∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) → Nat.card A ≤ M * Nat.card ↥(A ⊓ Z') := by
    intro Z0' hZ0' hZ0ne A' hA'E hcomm
    have hmapZ : Z'.map Kg.subtype = Z := Subgroup.map_subgroupOf_eq_of_le hZK
    have hmapE : E'.map Kg.subtype = E := Subgroup.map_subgroupOf_eq_of_le hd.EK
    have hinj : Function.Injective Kg.subtype := Subtype.val_injective
    have h1 := hd.iso (Z0'.map Kg.subtype) (hmapZ ▸ Subgroup.map_mono hZ0')
      (fun h => hZ0ne (by
        have := Subgroup.map_injective hinj (h.trans hmapZ.symm)
        exact this))
      (A'.map Kg.subtype) (hmapE ▸ Subgroup.map_mono hA'E)
      (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact ⟨a * b * a⁻¹ * b⁻¹, hcomm a ha b hb, by simp⟩)
    rw [Subgroup.card_map_of_injective hinj, ← hmapZ, ← Subgroup.map_inf_eq _ _ _ hinj,
      Subgroup.card_map_of_injective hinj] at h1
    exact h1
  have hirrK : ∀ A : Subgroup ↥Kg, Z' ≤ A → A ≤ E' → A.Normal → A = Z' ∨ A = E' := by
    intro A' hZA hAE hAn
    have hmapZ : Z'.map Kg.subtype = Z := Subgroup.map_subgroupOf_eq_of_le hZK
    have hmapE : E'.map Kg.subtype = E := Subgroup.map_subgroupOf_eq_of_le hd.EK
    have hinj : Function.Injective Kg.subtype := Subtype.val_injective
    have h1 := hd.irr (A'.map Kg.subtype) (hmapZ ▸ Subgroup.map_mono hZA) (hmapE ▸ Subgroup.map_mono hAE)
      (by
        rintro k hk _ ⟨a, ha, rfl⟩
        exact ⟨⟨k, hk⟩ * a * ⟨k, hk⟩⁻¹, hAn.conj_mem a ha ⟨k, hk⟩, by simp⟩)
    rcases h1 with h | h
    · left
      exact Subgroup.map_injective hinj (h.trans hmapZ.symm)
    · right
      exact Subgroup.map_injective hinj (h.trans hmapE.symm)
  have hLK : ∀ K' : Subgroup ↥Kg, E' ≤ K' → K' ≠ ⊤ → R ≤ K'.index := by
    intro K' hEK' hK'top
    have hmapE : E'.map Kg.subtype = E := Subgroup.map_subgroupOf_eq_of_le hd.EK
    have hinj : Function.Injective Kg.subtype := Subtype.val_injective
    have hsub : K'.map Kg.subtype ≤ Kg := by rintro _ ⟨k, -, rfl⟩; exact k.2
    have h1 := hd.ovr (K'.map Kg.subtype) (hmapE ▸ Subgroup.map_mono hEK') hsub
      (fun h => hK'top (by
        apply Subgroup.map_injective hinj
        rw [h, Subgroup.map_top, Subgroup.range_subtype]))
    have h2 : (K'.map Kg.subtype).subgroupOf Kg = K' := Subgroup.comap_map_eq_self_of_injective hinj K'
    rw [Subgroup.relIndex, h2] at h1
    exact h1
  obtain ⟨y, hy⟩ := heis2R_orbit_bound_nt (K := ↥Kg) (Ω := Ω) E' Z'
    (fun x hx => by rw [hZ', Subgroup.mem_subgroupOf] at hx; rw [hE', Subgroup.mem_subgroupOf]; exact hd.ZE hx)
    q M (by rw [hcZ, hd.cardZ]) hq R hR1 hRM (by rw [hcE, hd.cardE]) hqM
    (fun a ha b hb => by
      rw [hE', Subgroup.mem_subgroupOf] at ha hb
      rw [hZ', Subgroup.mem_subgroupOf]
      exact hd.comm _ ha _ hb)
    (fun e he z hz => by
      rw [hE', Subgroup.mem_subgroupOf] at he
      rw [hZ', Subgroup.mem_subgroupOf] at hz
      apply Subtype.ext
      exact hd.central _ he _ hz)
    hisoK hirrK hLK hfy
  exact ⟨y, hy⟩


end CFSG.Applications.LeanEval.FiveTransitive
