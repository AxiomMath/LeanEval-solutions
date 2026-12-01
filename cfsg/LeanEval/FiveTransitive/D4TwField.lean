module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.FieldTheory.Fixed

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.D4Tw

variable {K : Type} [Field K] [Finite K] (σ : K →+* K) {q : ℕ}

theorem sigma_cube (hK : Nat.card K = q ^ 3) (hσ : ∀ c, σ c = c ^ q) :
    ∀ c, σ (σ (σ c)) = c := by
  intro c
  have := Fintype.ofFinite K
  have h : Fintype.card K = q ^ 3 := by rw [← Nat.card_eq_fintype_card]; exact hK
  rw [hσ, hσ, hσ, ← pow_mul, ← pow_mul]
  have := FiniteField.pow_card c
  rw [h] at this
  rw [← this]; congr 1; ring

theorem root_card_le (hq : 2 ≤ q) [Fintype K] [DecidableEq K] :
    (Finset.univ.filter (fun c : K => c ^ q = c)).card ≤ q := by
  have hne := FiniteField.X_pow_card_sub_X_ne_zero K (p := q) (by omega)
  have hdeg := FiniteField.X_pow_card_sub_X_natDegree_eq K (p := q) (by omega)
  calc _ ≤ (Polynomial.X ^ q - Polynomial.X : Polynomial K).roots.toFinset.card := by
        apply Finset.card_le_card
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [Polynomial.mem_roots hne, hc]
    _ ≤ Multiset.card (Polynomial.X ^ q - Polynomial.X : Polynomial K).roots :=
        Multiset.toFinset_card_le _
    _ ≤ q := (Polynomial.card_roots' _).trans hdeg.le

theorem sigma_ne_id (hq : 2 ≤ q) (hK : Nat.card K = q ^ 3) (hσ : ∀ c, σ c = c ^ q) :
    σ ≠ RingHom.id K := by
  intro h
  classical
  have := Fintype.ofFinite K
  have h1 := root_card_le (K := K) hq
  have hc : Fintype.card K = q ^ 3 := by rw [← Nat.card_eq_fintype_card]; exact hK
  have h2 : (Finset.univ.filter (fun c : K => c ^ q = c)) = Finset.univ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [← hσ, h]; rfl
  rw [h2, Finset.card_univ, hc] at h1
  have : q * q ^ 2 ≤ q * 1 := by
    calc q * q ^ 2 = q ^ 3 := by ring
      _ ≤ q := h1
      _ = q * 1 := by ring
  have := Nat.le_of_mul_le_mul_left this (by omega)
  nlinarith

theorem card_fixedField (hq : 2 ≤ q) (hK : Nat.card K = q ^ 3) (hσ : ∀ c, σ c = c ^ q) :
    Nat.card (RingHom.eqLocusField σ (RingHom.id K)) = q := by
  classical
  have := Fintype.ofFinite K
  have hc : Fintype.card K = q ^ 3 := by rw [← Nat.card_eq_fintype_card]; exact hK
  have e : Nat.card (RingHom.eqLocusField σ (RingHom.id K)) =
      (Finset.univ.filter (fun c : K => c ^ q = c)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext c
    simp [RingHom.eqLocusField, hσ]
  rw [e]
  apply le_antisymm (root_card_le hq)
  -- lower bound via the (q-1)-th roots of unity in Kˣ
  have hker : Nat.card (rootsOfUnity (q - 1) K) = q - 1 := by
    rw [rootsOfUnity_eq_ker, IsCyclic.card_powMonoidHom_ker, Nat.card_units, hK]
    have hd : q - 1 ∣ q ^ 3 - 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      refine ⟨(k + 1) ^ 2 + (k + 1) + 1, ?_⟩
      have : (k + 1) ^ 3 = k * ((k + 1) ^ 2 + (k + 1) + 1) + 1 := by ring
      simp only [Nat.add_sub_cancel]
      omega
    rw [Nat.gcd_comm, Nat.gcd_eq_left hd]
  let f : Option (rootsOfUnity (q - 1) K) → {c : K // c ∈ Finset.univ.filter (fun c : K => c ^ q = c)} :=
    fun o => match o with
      | none => ⟨0, by simp [show q ≠ 0 by omega]⟩
      | some u => ⟨((u : Kˣ) : K), by
          have hu : (u : Kˣ) ^ (q - 1) = 1 := by
            have := u.2
            rwa [mem_rootsOfUnity] at this
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : ((u : Kˣ) : K) ^ (q - 1) = 1 := by
            have := congrArg Units.val hu
            simpa using this
          obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
          subst hk
          simp only [Nat.add_sub_cancel] at h1
          rw [pow_succ, h1, one_mul]⟩
  have hinj : Function.Injective f := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exfalso
      have : (0 : K) = ((b : Kˣ) : K) := congrArg Subtype.val hab
      exact (b : Kˣ).ne_zero this.symm
    · exfalso
      have : ((a : Kˣ) : K) = 0 := congrArg Subtype.val hab
      exact (a : Kˣ).ne_zero this
    · have : ((a : Kˣ) : K) = ((b : Kˣ) : K) := congrArg Subtype.val hab
      rw [Units.val_inj] at this
      rw [Subtype.ext this]
  have := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit _), Nat.card_sum, Nat.card_eq_fintype_card (α := PUnit.{1}), Fintype.card_punit, hker, Nat.card_eq_fintype_card, Fintype.card_coe] at this
  omega

end CFSG.Applications.LeanEval.FiveTransitive.D4Tw

namespace CFSG.Applications.LeanEval.FiveTransitive.D4Tw

theorem ded3 {K : Type} [Field K] (σ : K →+* K) (hne : σ ≠ RingHom.id K)
    (hσ3 : ∀ c, σ (σ (σ c)) = c) (α0 α1 α2 : K)
    (h : ∀ d : K, α0 * d + α1 * σ d + α2 * σ (σ d) = 0) :
    α0 = 0 ∧ α1 = 0 ∧ α2 = 0 := by
  let g : Fin 3 → (Kˣ →* K) := ![(Units.coeHom K), (σ : K →* K).comp (Units.coeHom K),
    ((σ : K →* K).comp (σ : K →* K)).comp (Units.coeHom K)]
  obtain ⟨c, hc⟩ : ∃ c, σ c ≠ c := by
    by_contra hh
    simp only [not_exists, not_not] at hh
    exact hne (RingHom.ext hh)
  have hc0 : c ≠ 0 := by rintro rfl; exact hc (map_zero σ)
  let u : Kˣ := Units.mk0 c hc0
  have hu2 : σ (σ c) ≠ c := by
    intro e
    apply hc
    have := congrArg σ e
    rw [hσ3] at this
    exact this.symm
  have hu3 : σ (σ c) ≠ σ c := fun e => hc (σ.injective e)
  have hinj : Function.Injective g := by
    intro i j hij
    have e := DFunLike.congr_fun hij u
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso; simp [g, u] at e
         first | exact hc e | exact hc e.symm | exact hu2 e | exact hu2 e.symm
               | exact hu3 e | exact hu3 e.symm)
  have hli := (linearIndependent_monoidHom Kˣ K).comp g hinj
  rw [Fintype.linearIndependent_iff] at hli
  have key := hli ![α0, α1, α2] (by
    ext x
    simp [Fin.sum_univ_three, g]
    have := h (x : K)
    simpa [mul_comm, add_assoc] using this)
  exact ⟨by simpa using key 0, by simpa using key 1, by simpa using key 2⟩

end CFSG.Applications.LeanEval.FiveTransitive.D4Tw
