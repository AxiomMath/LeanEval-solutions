module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

set_option maxSynthPendingDepth 3

/-!
# Reduced fibre forces a uniformiser in the contracted prime
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u

namespace KLOS.Lift6410.FM1

/-- If `x ^ n ∈ pB` and the fibre `B ⊗ κ(p)` is reduced then `x` maps to `0` in every ring `W`
receiving `B` with `p ↦ 0` and `A ∖ p ↦ units`. -/
theorem map_eq_zero_of_pow_mem {A B W : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing W] (p : Ideal A) [p.IsPrime] (hred : IsReduced (B ⊗[A] p.ResidueField))
    (β : B →+* W) (hp : ∀ a ∈ p, β (algebraMap A B a) = 0)
    (hu : ∀ a ∉ p, IsUnit (β (algebraMap A B a))) (x : B) (n : ℕ)
    (hx : x ^ n ∈ p.map (algebraMap A B)) : β x = 0 := by
  letI : Algebra A W := (β.comp (algebraMap A B)).toAlgebra
  let β' : B →ₐ[A] W := { β with commutes' := fun _ => rfl }
  let κW : p.ResidueField →+* W := Ideal.ResidueField.lift p (algebraMap A W)
    (fun a ha => by
      show (algebraMap A W) a = 0
      exact hp a ha)
    (fun a ha => by
      show IsUnit ((algebraMap A W) a)
      exact hu a ha)
  have hκ : ∀ a : A, κW (algebraMap A p.ResidueField a) = algebraMap A W a := fun a => by
    simp [κW]
  let κ' : p.ResidueField →ₐ[A] W := { toRingHom := κW, commutes' := hκ }
  let Φ : B ⊗[A] p.ResidueField →ₐ[A] W := Algebra.TensorProduct.lift β' κ' (fun _ _ => Commute.all _ _)
  have h1 : IsNilpotent (Algebra.TensorProduct.includeLeftRingHom x :
      B ⊗[A] p.ResidueField) := by
    refine ⟨n, ?_⟩
    rw [← map_pow]
    have : x ^ n ∈ RingHom.ker (Algebra.TensorProduct.includeLeftRingHom :
        B →+* B ⊗[A] p.ResidueField) := by
      refine (Ideal.map_le_iff_le_comap.mpr ?_) hx
      intro a ha
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      change (algebraMap A B a) ⊗ₜ[A] (1 : p.ResidueField) = 0
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        ← Algebra.algebraMap_eq_smul_one]
      have : algebraMap A p.ResidueField a = 0 := by
        simpa using Ideal.algebraMap_residueField_eq_zero.mpr ha
      simp [this]
    exact this
  have h2 := hred.1 _ h1
  have := congrArg Φ h2
  simpa [Φ, β'] using this

/-- **Key local lemma.** `R` a DVR with uniformiser `ϖ`, `β : B → R` with `R` a localisation of
`B` at the prime `Q` (in the form of the four hypotheses below).  If the fibre of `A → B` over
`p = Q ∩ A ≠ 0` is reduced, then `p` contains an element of `R`-valuation exactly one. -/
theorem exists_mem_valuation_one {A B R : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : Irreducible ϖ)
    (hAB : Function.Injective (algebraMap A B))
    (β : B →+* R) (hinj : Function.Injective β) (Q : Ideal B) [Q.IsPrime]
    (hunit : ∀ b ∉ Q, IsUnit (β b)) (hnu : ∀ b ∈ Q, ¬ IsUnit (β b))
    (hfrac : ∀ r : R, ∃ b c : B, c ∉ Q ∧ β b = r * β c)
    (hp0 : Q.comap (algebraMap A B) ≠ ⊥)
    (hred : IsReduced (B ⊗[A] (Q.comap (algebraMap A B)).ResidueField)) :
    ∃ a ∈ Q.comap (algebraMap A B), ∃ u : Rˣ, β (algebraMap A B a) = u * ϖ := by
  set p := Q.comap (algebraMap A B) with hp
  have hex : ∃ n : ℕ, ∃ a ∈ p, ∃ u : Rˣ, β (algebraMap A B a) = u * ϖ ^ n := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
    have h0 : β (algebraMap A B a) ≠ 0 := fun h =>
      ha0 (hAB (hinj (h.trans (map_zero β).symm) |>.trans (map_zero _).symm))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
    exact ⟨n, a, ha, u, hu⟩
  classical
  obtain ⟨a, ha, u, hau⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  have hdiv : ∀ a' ∈ p, ϖ ^ n ∣ β (algebraMap A B a') := by
    intro a' ha'
    by_cases h0 : β (algebraMap A B a') = 0
    · rw [h0]; exact dvd_zero _
    obtain ⟨m, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
    have hm : n ≤ m := Nat.find_min' hex ⟨a', ha', v, hv⟩
    rw [hv]
    exact Dvd.dvd.mul_left (pow_dvd_pow ϖ hm) _
  clear_value n
  have hn1 : n ≠ 0 := by
    intro h0
    rw [h0, pow_zero, mul_one] at hau
    exact hnu _ ha (hau ▸ u.isUnit)
  have hn2 : n ≤ 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨b, c, hc, hbc⟩ := hfrac ϖ
    obtain ⟨b', c', hc', hbc'⟩ := hfrac (↑u⁻¹ : R)
    have heq : c' * b ^ n = algebraMap A B a * b' * c ^ n := by
      apply hinj
      simp only [map_mul, map_pow, hbc, hbc', hau]
      calc β c' * (ϖ * β c) ^ n = (↑u * ϖ ^ n) * (↑u⁻¹ * β c') * β c ^ n := by
            rw [mul_pow]
            have : (↑u : R) * ↑u⁻¹ = 1 := u.mul_inv
            calc β c' * (ϖ ^ n * β c ^ n) = (↑u * ↑u⁻¹ : R) * (ϖ ^ n * β c' * β c ^ n) := by
                  rw [this]; ring
              _ = _ := by ring
        _ = _ := by rfl
    have hx : (c' * b) ^ n ∈ p.map (algebraMap A B) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have : (c' * b) ^ (m + 1) = c' ^ m * (c' * b ^ (m + 1)) := by ring
      rw [this, heq]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)))
    have key := map_eq_zero_of_pow_mem (A := A) (B := B) (W := R ⧸ Ideal.span {ϖ ^ n}) p hred
      ((Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).comp β)
      (fun a' ha' => by
        simp only [RingHom.comp_apply]
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact hdiv a' ha')
      (fun a' ha' => by
        simp only [RingHom.comp_apply]
        refine (hunit _ ?_).map _
        exact ha') (c' * b) n hx
    simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at key
    rw [map_mul, hbc] at key
    have hcu : IsUnit (β c') := hunit _ hc'
    have hcu2 : IsUnit (β c) := hunit _ hc
    have h3 : ϖ ^ n ∣ ϖ := by
      have : ϖ ^ n ∣ ϖ * (β c' * β c) := by
        have e : β c' * (ϖ * β c) = ϖ * (β c' * β c) := by ring
        rwa [e] at key
      exact (IsUnit.dvd_mul_right (hcu.mul hcu2)).mp this
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h4 : ϖ * ϖ ^ m ∣ ϖ * 1 := by rwa [mul_one, ← pow_succ']
    have h5 : ϖ ^ m ∣ 1 := (mul_dvd_mul_iff_left hϖ.ne_zero).mp h4
    have h6 : IsUnit (ϖ ^ m) := isUnit_of_dvd_one h5
    have hm0 : m ≠ 0 := by omega
    exact hϖ.not_isUnit ((isUnit_pow_iff hm0).mp h6)
  have : n = 1 := by omega
  rw [this, pow_one] at hau
  exact ⟨a, ha, u, hau⟩

end KLOS.Lift6410.FM1

end
