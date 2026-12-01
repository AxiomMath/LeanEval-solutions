module

public import LeanEval.FiveTransitive.Lie2AHeis
public import Mathlib.Algebra.Group.Subgroup.Pointwise

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open MulAction Pointwise

variable {K Ω : Type} [Group K] [Finite K] [MulAction K Ω]

theorem heis2_stab_card (E : Subgroup K) (y : Ω) :
    Nat.card ↥(E ⊓ stabilizer K y) * (orbit E y).ncard = Nat.card E := by
  classical
  have hAcard : Nat.card ↥(E ⊓ stabilizer K y) = Nat.card (stabilizer E y) := by
    have : E ⊓ stabilizer K y = (stabilizer E y).map E.subtype := by
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_map, mem_stabilizer_iff, Subgroup.subtype_apply]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
      · rintro ⟨⟨a, ha⟩, h2, rfl⟩; exact ⟨ha, h2⟩
    rw [this, Subgroup.card_map_of_injective E.subtype_injective]
  rw [hAcard, ← index_stabilizer, mul_comm]
  exact Subgroup.index_mul_card _

theorem heis2_orbit_eq_relIndex (E : Subgroup K) (y : Ω) :
    (orbit E y).ncard = (stabilizer K y).relIndex E := by
  rw [← index_stabilizer, Subgroup.relIndex]
  congr 1

theorem heis2_orbit_bound [FaithfulSMul K Ω] [Finite Ω]
    (E Z : Subgroup K) [E.Normal] [Z.Normal] (hZE : Z ≤ E) (Q M : ℕ) (hZc : Nat.card Z = Q)
    (hQ : 2 ≤ Q) (hE : Nat.card E = Q * M * M) (hMQ : Q ≤ M)
    (hEZ : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z)
    (hcentral : ∀ e ∈ E, ∀ z ∈ Z, e * z * e⁻¹ = z)
    (hiso : ∀ Z0 : Subgroup K, Z0 ≤ Z → Z0 ≠ Z → ∀ A : Subgroup K, A ≤ E →
      (∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) → Nat.card A ≤ M * Nat.card ↥(A ⊓ Z))
    (hirr : ∀ A : Subgroup K, Z ≤ A → A ≤ E → A.Normal → A = Z ∨ A = E)
    (hL : ∀ K' : Subgroup K, E ≤ K' → K' ≠ ⊤ → 2 * Q ≤ K'.index) :
    ∃ y : Ω, 2 * Q * M ≤ (MulAction.orbit K y).ncard := by
  classical
  have hfy : ∃ y0 : Ω, Z ⊓ stabilizer K y0 ≠ Z := by
    by_contra hcon
    push Not at hcon
    have : Z = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Subgroup.mem_bot]
      apply eq_of_smul_eq_smul (α := Ω)
      intro y
      have h1 : z ∈ Z ⊓ stabilizer K y := by rw [hcon y]; exact hz
      rw [one_smul]; exact mem_stabilizer_iff.mp h1.2
    rw [this, Subgroup.card_bot] at hZc
    omega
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
    have h4 : o * (2 * Q) ≤ (orbit K y).ncard := by
      rw [← h2]
      exact Nat.mul_le_mul h3 h1
    nlinarith

end CFSG.Applications.LeanEval.FiveTransitive
