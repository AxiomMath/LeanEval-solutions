module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Alternating group: centralisers and classes (generic)

For `σ ∈ Alt(α)`: `|C_{Alt}(σ)| · (1 or 2) = |C_{Sym}(σ)|`, according as `C_{Sym}(σ) ≤ Alt` or not;
and if `C_{Sym}(σ) ≤ Alt` and `τ` is odd then `σ` and `τστ⁻¹` are not conjugate in `Alt`.
-/

public section

namespace CFSG.LeanEval.Ore.HNA12

open Equiv Perm Subgroup

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/-- `C_{Alt}(σ)` is the kernel of `sign` on `C_{Sym}(σ)`. -/
noncomputable def centralizerAltEquiv (σ : alternatingGroup α) :
    Subgroup.centralizer ({σ} : Set (alternatingGroup α)) ≃
      ((sign : Perm α →* ℤˣ).comp (Subgroup.centralizer ({(σ : Perm α)} : Set (Perm α))).subtype).ker where
  toFun x := ⟨⟨(x.1 : Perm α), by
      rw [Subgroup.mem_centralizer_singleton_iff]
      have := Subgroup.mem_centralizer_singleton_iff.1 x.2
      exact congrArg Subtype.val this⟩, by
    have h := (mem_alternatingGroup).1 x.1.2
    simpa [MonoidHom.mem_ker] using h⟩
  invFun y := ⟨⟨(y.1.1 : Perm α), by
      have := y.2
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype] at this
      exact (mem_alternatingGroup).2 this⟩, by
    rw [Subgroup.mem_centralizer_singleton_iff]
    apply Subtype.ext
    exact Subgroup.mem_centralizer_singleton_iff.1 y.1.2⟩
  left_inv x := rfl
  right_inv y := rfl

open scoped Classical in
theorem card_ker_sign_mul (C : Subgroup (Perm α)) :
    Nat.card ((sign : Perm α →* ℤˣ).comp C.subtype).ker *
        (if C ≤ alternatingGroup α then 1 else 2) = Nat.card C := by
  set f : C →* ℤˣ := (sign : Perm α →* ℤˣ).comp C.subtype with hf
  have h1 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker] at h1
  rw [← h1]
  congr 1
  split_ifs with h
  · have : f.range = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨c, rfl⟩
      rw [Subgroup.mem_bot]
      have := (mem_alternatingGroup).1 (h c.2)
      simpa [hf] using this
    rw [this]; simp
  · have : f.range = ⊤ := by
      by_contra hne
      apply h
      intro c hc
      have hmem : f ⟨c, hc⟩ ∈ f.range := ⟨_, rfl⟩
      have hcard : Nat.card f.range ∣ Nat.card ℤˣ := Subgroup.card_subgroup_dvd_card _
      have h2 : Nat.card ℤˣ = 2 := by simp
      rw [h2] at hcard
      rcases (Nat.dvd_prime Nat.prime_two).1 hcard with h1 | h2
      · rw [Subgroup.card_eq_one] at h1
        rw [h1, Subgroup.mem_bot] at hmem
        exact (mem_alternatingGroup).2 (by simpa [hf] using hmem)
      · exfalso; apply hne
        rw [← Subgroup.card_eq_iff_eq_top]
        simpa using h2
    rw [this]
    simp

open scoped Classical in
theorem card_centralizer_alt_mul (σ : alternatingGroup α) :
    Nat.card (Subgroup.centralizer ({σ} : Set (alternatingGroup α))) *
        (if Subgroup.centralizer ({(σ : Perm α)} : Set (Perm α)) ≤ alternatingGroup α then 1 else 2) =
      Nat.card (Subgroup.centralizer ({(σ : Perm α)} : Set (Perm α))) := by
  rw [Nat.card_congr (centralizerAltEquiv σ)]
  exact card_ker_sign_mul _

/-- Conjugation of an even permutation by an arbitrary permutation, as an element of `Alt`. -/
@[expose] def conjAlt (τ : Perm α) (σ : alternatingGroup α) : alternatingGroup α :=
  ⟨τ * (σ : Perm α) * τ⁻¹, by
    rw [mem_alternatingGroup, map_mul, map_mul, map_inv, (mem_alternatingGroup).1 σ.2]
    simp⟩

theorem coe_conjAlt (τ : Perm α) (σ : alternatingGroup α) :
    ((conjAlt τ σ : alternatingGroup α) : Perm α) = τ * (σ : Perm α) * τ⁻¹ := rfl

theorem not_isConj_conjAlt (σ : alternatingGroup α)
    (hC : Subgroup.centralizer ({(σ : Perm α)} : Set (Perm α)) ≤ alternatingGroup α)
    (τ : Perm α) (hτ : sign τ = -1) : ¬ IsConj σ (conjAlt τ σ) := by
  intro h
  obtain ⟨π, hπ⟩ := isConj_iff.1 h
  have hπ' : (π : Perm α) * (σ : Perm α) * (π : Perm α)⁻¹ = τ * (σ : Perm α) * τ⁻¹ :=
    congrArg Subtype.val hπ
  have hmem : τ⁻¹ * (π : Perm α) ∈ Subgroup.centralizer ({(σ : Perm α)} : Set (Perm α)) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have : (σ : Perm α) * (τ⁻¹ * (π : Perm α)) = (τ⁻¹ * (π : Perm α)) * (σ : Perm α) := by
      calc (σ : Perm α) * (τ⁻¹ * (π : Perm α))
          = τ⁻¹ * (τ * (σ : Perm α) * τ⁻¹) * τ * (τ⁻¹ * (π : Perm α)) := by group
        _ = τ⁻¹ * ((π : Perm α) * (σ : Perm α) * (π : Perm α)⁻¹) * (π : Perm α) := by
            rw [← hπ']; group
        _ = (τ⁻¹ * (π : Perm α)) * (σ : Perm α) := by group
    exact this.symm
  have h1 := (mem_alternatingGroup).1 (hC hmem)
  have h2 := (mem_alternatingGroup).1 π.2
  rw [map_mul, h2, map_inv, hτ] at h1
  simp at h1

end CFSG.LeanEval.Ore.HNA12
