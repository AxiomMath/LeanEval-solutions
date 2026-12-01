module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.GoodXLI
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
Abstract form of `exists_good_x`: maximal vectors (annihilator = minimal polynomial) avoid any two
hyperplanes when `|K| ≥ 4`.
-/

public section

namespace CFSG.LeanEval.Ore

open Polynomial

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem exists_good_x_abstract (hq : 4 ≤ Nat.card K) (T : Module.End K V)
    (hG : ∃ x, LinearIndependent K ![x, T x, T (T x)])
    (ρ : V →ₗ[K] K) (hρ : ρ ≠ 0) (κ : V) (hκ : κ ≠ 0) :
    ∃ x, LinearIndependent K ![x, T x, T (T x)] ∧ ρ x ≠ 0 ∧ ∀ a : K, κ ≠ a • T x := by
  classical
  haveI : Finite V := Module.finite_of_finite K
  haveI := Fintype.ofFinite V
  haveI := Fintype.ofFinite K
  have hqc : 4 ≤ Fintype.card K := by rwa [Nat.card_eq_fintype_card] at hq
  obtain ⟨x₀, hx₀⟩ := hG
  have hint : IsIntegral K T := Algebra.IsIntegral.isIntegral T
  set m := minpoly K T with hmdef
  have hm0 : m ≠ 0 := minpoly.ne_zero hint
  have hmT : aeval T m = 0 := minpoly.aeval K T
  have hmin : ∀ g : K[X], aeval T g = 0 → m ∣ g := fun g hg => minpoly.dvd K T hg
  -- degree of `m` is at least 3
  have hdeg : 3 ≤ m.degree := by
    by_contra hlt
    push Not at hlt
    exact hm0 (((li3_iff T x₀).1 hx₀) m hlt (by rw [hmT]; rfl))
  have hLI : ∀ x, IsExact T m x → LinearIndependent K ![x, T x, T (T x)] := by
    intro x hx
    rw [li3_iff]
    intro g hg hgx
    by_contra hg0
    have := degree_le_of_dvd (hx.2 g hgx) hg0
    exact absurd (lt_of_le_of_lt hdeg (lt_of_le_of_lt this hg)) (lt_irrefl _)
  -- the hyperplane for `κ`
  set L : Submodule K V := (Submodule.span K {κ}).comap T with hL
  have hLtop : L < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h1 : T x₀ ∈ Submodule.span K {κ} := by
      have : x₀ ∈ L := by rw [htop]; trivial
      exact this
    have h2 : T (T x₀) ∈ Submodule.span K {κ} := by
      have : T x₀ ∈ L := by rw [htop]; trivial
      exact this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
    have hpair : LinearIndependent K ![T x₀, T (T x₀)] := by
      have := hx₀.comp ![1, 2] (by decide)
      convert this using 1
      ext i; fin_cases i <;> rfl
    rw [LinearIndependent.pair_iff] at hpair
    have := hpair b (-a) (by
      rw [← hb, ← ha]; module)
    have ha0 : a = 0 := by simpa using this.2
    have hb0 : b = 0 := this.1
    have := hpair 1 0 (by rw [← ha, ha0]; simp)
    exact one_ne_zero this.1
  obtain ⟨ℓ₂, hℓ₂, hLℓ₂⟩ := Submodule.exists_le_ker_of_lt_top L hLtop
  -- counting
  have hexists : ∃ v, aeval T m v = 0 ∧ ρ v ≠ 0 := by
    obtain ⟨v, hv⟩ : ∃ v, ρ v ≠ 0 := by
      by_contra h; push Not at h; exact hρ (LinearMap.ext h)
    exact ⟨v, by rw [hmT]; rfl, hv⟩
  have hexists₂ : ∃ v, aeval T m v = 0 ∧ ℓ₂ v ≠ 0 := by
    obtain ⟨v, hv⟩ : ∃ v, ℓ₂ v ≠ 0 := by
      by_contra h; push Not at h; exact hℓ₂ (LinearMap.ext h)
    exact ⟨v, by rw [hmT]; rfl, hv⟩
  have c1 := count_all T m hm0 ρ 0 hexists
  have c2 := count_all T m hm0 ℓ₂ 0 hexists₂
  obtain ⟨x₁, hx₁⟩ := exists_isExact_of_dvd T hm0 hmT hmin m dvd_rfl
  by_contra hcon
  push Not at hcon
  have hsub : Mset T m ⊆ (Mset T m).filter (fun x => ρ x = 0) ∪
      (Mset T m).filter (fun x => ℓ₂ x = 0) := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : ρ x = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨hx, ?_⟩
      by_contra h2
      obtain ⟨a, ha⟩ := hcon x ((mem_Mset T m x).1 hx |> hLI x) h
      have hTx : T x ∈ Submodule.span K {κ} := by
        by_cases ha0 : a = 0
        · rw [ha0, zero_smul] at ha; exact absurd ha hκ
        · have : T x = a⁻¹ • κ := by rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
          rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      exact h2 (hLℓ₂ hTx)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpos : 0 < (Mset T m).card := Finset.card_pos.2 ⟨x₁, (mem_Mset T m x₁).2 hx₁⟩
  obtain ⟨r, hr, hr3⟩ : ∃ r, Fintype.card K - 1 = r ∧ 3 ≤ r := ⟨_, rfl, by omega⟩
  rw [hr] at c1 c2
  nlinarith

end CFSG.LeanEval.Ore
