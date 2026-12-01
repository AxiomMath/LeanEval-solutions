module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfF4
public import Mathlib.FieldTheory.Finite.Basic

/-!
# `F₄` inside a field with four elements (T2-F)

`Ctx k θ`: a ring homomorphism `phi : F4 →+* k` onto `k`, with `θ = Frob₂`.
-/

public section

namespace CFSG.LeanEval.Ore.TwoFpf

open F4

variable {k : Type} [Field k]

theorem F4.fourth (a : F4) : a * a * (a * a) = a := by revert a; decide

theorem F4.two_eq (a : F4) : a + a = 0 := by revert a; decide

/-- the value of `F4` in a field with `ω² = ω + 1`, `2 = 0` -/
@[expose] def phiFun (ω : k) : F4 → k
  | .z => 0 | .o => 1 | .w => ω | .v => ω + 1

theorem charP_two_of_card [Finite k] (hk : Nat.card k = 4) : CharP k 2 := by
  haveI : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  haveI := hp
  obtain ⟨n, hpp, hn⟩ := FiniteField.card k p
  rw [Nat.card_eq_fintype_card] at hk
  have h4 : p ∣ 2 ^ 2 := by
    have : p ∣ 4 := by rw [← hk, hn]; exact dvd_pow_self p n.pos.ne'
    simpa using this
  have hp2 : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow h4)
  rw [hp2] at hp
  exact hp

/-- the four elements `0, 1, ω, ω + 1` exhaust a field with four elements -/
theorem omega_enum [Finite k] (hk : Nat.card k = 4) {ω : k} (hω : ω * ω = ω + 1) (h0 : ω ≠ 0)
    (h1 : ω ≠ 1) : ∀ c : k, c = 0 ∨ c = 1 ∨ c = ω ∨ c = ω + 1 := fun c => by
  classical
  haveI : Fintype k := Fintype.ofFinite k
  haveI := charP_two_of_card hk
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have hk' : Fintype.card k = 4 := by rw [← Nat.card_eq_fintype_card]; exact hk
  have hv0 : ω + 1 ≠ 0 := fun h => h1 (by linear_combination h - h2)
  have hv1 : ω + 1 ≠ 1 := fun h => h0 (by linear_combination h)
  have hvw : ω + 1 ≠ ω := fun h => one_ne_zero (by linear_combination h : (1 : k) = 0)
  have hnd : [(0 : k), 1, ω, ω + 1].Nodup := by
    simp [List.nodup_cons, h0.symm, h1.symm, hv0.symm, hv1.symm, hvw.symm, Ne.symm h0, Ne.symm h1,
      zero_ne_one]
  have hfs : ([(0 : k), 1, ω, ω + 1].toFinset).card = 4 := by
    rw [List.toFinset_card_of_nodup hnd]; rfl
  have huniv : [(0 : k), 1, ω, ω + 1].toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hfs, hk'])
  have hc : c ∈ [(0 : k), 1, ω, ω + 1].toFinset := by rw [huniv]; exact Finset.mem_univ c
  simpa using hc


/-- a primitive cube root of unity `ω` (`ω² = ω + 1`) in a field with four elements -/
theorem exists_omega [Finite k] (hk : Nat.card k = 4) :
    ∃ ω : k, ω * ω = ω + 1 ∧ ω ≠ 0 ∧ ω ≠ 1 ∧ ∀ c : k, c = 0 ∨ c = 1 ∨ c = ω ∨ c = ω + 1 := by
  classical
  haveI : Fintype k := Fintype.ofFinite k
  haveI := charP_two_of_card hk
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have hadd : ∀ x : k, x + x = 0 := fun x => by rw [← two_mul, h2, zero_mul]
  have hk' : Fintype.card k = 4 := by rw [← Nat.card_eq_fintype_card]; exact hk
  have h4 : ∀ x : k, x ^ 4 = x := fun x => by
    have := FiniteField.pow_card x
    rwa [hk'] at this
  have hex : ∃ ω : k, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra hne
    push Not at hne
    have hsub : (Finset.univ : Finset k) ⊆ {0, 1} := fun x _ => by
      by_cases h0 : x = 0
      · simp [h0]
      · simp [hne x h0]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, hk'] at this
    have h2' := Finset.card_le_two (a := (0 : k)) (b := 1)
    omega
  obtain ⟨ω, h0, h1⟩ := hex
  have hneg : ∀ x : k, -x = x := fun x => by rw [neg_eq_iff_add_eq_zero]; exact hadd x
  have h3 : ω ^ 3 = 1 := by
    have : ω * (ω ^ 3 - 1) = 0 := by linear_combination h4 ω
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h0
    · exact sub_eq_zero.1 h
  have hω : ω * ω = ω + 1 := by
    have : (ω - 1) * (ω * ω + ω + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) h1
    · linear_combination h - (ω + 1) * h2
  exact ⟨ω, hω, h0, h1, omega_enum hk hω h0 h1⟩

/-- the embedding `F₄ → k` -/
@[expose] def phiHom (ω : k) (hω : ω * ω = ω + 1) (h2 : (2 : k) = 0) : F4 →+* k where
  toFun := phiFun ω
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by
    show phiFun ω (F4.add a b) = phiFun ω a + phiFun ω b
    cases a <;> cases b <;> simp only [F4.add, phiFun] <;>
      first
        | rfl
        | linear_combination h2
        | linear_combination -h2
        | linear_combination ω * h2
        | linear_combination -ω * h2
        | linear_combination (ω + 1) * h2
        | linear_combination -(ω + 1) * h2
        | (rw [add_comm]; done)
        | linear_combination (-1 : k) * h2 + 0
        | ring1
  map_mul' a b := by
    show phiFun ω (F4.mul a b) = phiFun ω a * phiFun ω b
    cases a <;> cases b <;> simp only [F4.mul, phiFun] <;>
      first
        | ring1
        | linear_combination hω
        | linear_combination -hω
        | linear_combination hω + ω * h2
        | linear_combination -hω - ω * h2
        | linear_combination -hω + ω * h2
        | linear_combination hω - ω * h2
        | linear_combination -hω + 2 * ω * h2 - h2
        | linear_combination (ω + 1) * hω + h2
        | linear_combination -hω - (ω + 1) * h2

/-- a ring map from `F₄` onto `k` -/
structure Emb (k : Type) [Field k] where
  phi : F4 →+* k
  surj : Function.Surjective phi
  inj : Function.Injective phi

theorem exists_emb [Finite k] (hk : Nat.card k = 4) : Nonempty (Emb k) := by
  obtain ⟨ω, hω, -, -, hall⟩ := exists_omega hk
  haveI := charP_two_of_card hk
  have hsurj : Function.Surjective (phiHom ω hω CharTwo.two_eq_zero) := fun c => by
    rcases hall c with h | h | h | h
    · exact ⟨.z, by change (0 : k) = c; exact h.symm⟩
    · exact ⟨.o, by change (1 : k) = c; exact h.symm⟩
    · exact ⟨.w, by change ω = c; exact h.symm⟩
    · exact ⟨.v, by change ω + 1 = c; exact h.symm⟩
  haveI : Fintype k := Fintype.ofFinite k
  have hcard : Fintype.card F4 = Fintype.card k := by
    rw [← Nat.card_eq_fintype_card (α := k), hk]; rfl
  exact ⟨⟨phiHom ω hω CharTwo.two_eq_zero, hsurj,
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, hcard⟩).1⟩⟩

theorem exists_emb_of_omega [Finite k] (hk : Nat.card k = 4) {ω : k} (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ E : Emb k, E.phi .w = ω := by
  haveI := charP_two_of_card hk
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have hω' : ω * ω = ω + 1 := by linear_combination hω - (ω + 1) * h2
  have h0 : ω ≠ 0 := fun h => by
    rw [h] at hω; simp at hω
  have h1 : ω ≠ 1 := fun h => by
    rw [h] at hω'
    exact one_ne_zero (by linear_combination -hω' : (1 : k) = 0)
  have hall := omega_enum hk hω' h0 h1
  have hsurj : Function.Surjective (phiHom ω hω' h2) := fun c => by
    rcases hall c with h | h | h | h
    · exact ⟨.z, by change (0 : k) = c; exact h.symm⟩
    · exact ⟨.o, by change (1 : k) = c; exact h.symm⟩
    · exact ⟨.w, by change ω = c; exact h.symm⟩
    · exact ⟨.v, by change ω + 1 = c; exact h.symm⟩
  haveI : Fintype k := Fintype.ofFinite k
  have hcard : Fintype.card F4 = Fintype.card k := by
    rw [← Nat.card_eq_fintype_card (α := k), hk]; rfl
  exact ⟨⟨phiHom ω hω' h2, hsurj,
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, hcard⟩).1⟩, rfl⟩

end CFSG.LeanEval.Ore.TwoFpf
