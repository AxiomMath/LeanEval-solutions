module

public import LeanEval.Ore.Sporadic.B3B.H5Cube2

/-!
# H5a: `κ_real = kappa` (real cube of a lift of an element of order dividing `3`)
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

variable {G : Type*} [Group G] [Finite G]

theorem heis_cube_one (u : V) : (⟨u, 0⟩ : Heis frmA) ^ 3 = 1 := by
  have h3 : (3 : ZMod 3) = 0 := three_eq
  refine Heis.ext ?_ ?_
  · funext i
    simp only [pow_succ, pow_zero, one_mul, Heis.mul_def, Heis.one_def, Pi.add_apply]
    show 0 + u i + u i + u i = 0
    linear_combination (u i) * h3
  · simp only [pow_succ, pow_zero, one_mul, Heis.mul_def, Heis.one_def, frmA_B, Om_add_left, Om_self, Om_zero_left]
    simp

namespace Setup

variable {D : ConjData G} (hD : Setup D)

include hD

theorem lift_unique {a b : G} (ha : a ∈ D.Act) (hb : b ∈ D.Act) (h : D.psi a = D.psi b) :
    ∃ j : ℤ, b = a * D.t ^ j := by
  have hk : D.psi (a⁻¹ * b) = 1 := by
    rw [D.psi_mul (D.Act.inv_mem ha) hb, D.psi_inv ha, h]; group
  obtain ⟨j, hj⟩ := hD.pow_of_ker (D.Act.mul_mem (D.Act.inv_mem ha) hb) hk
  exact ⟨j, by rw [← hj]; group⟩

theorem pow3_eq_of_psi_eq {a b : G} (ha : a ∈ D.Act) (hb : b ∈ D.Act) (h : D.psi a = D.psi b) :
    a ^ 3 = b ^ 3 := by
  obtain ⟨j, hj⟩ := hD.lift_unique ha hb h
  have htj : Commute a (D.t ^ j) := Commute.zpow_right (hD.t_central ha) j
  rw [hj, htj.mul_pow]
  have : (D.t ^ j) ^ 3 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, D.t_cube, one_zpow]
  rw [this, mul_one]

theorem phi_mem_Act (x : Heis frmA) : D.φ x ∈ D.Act := ⟨_, D.acts_phi x⟩

/-- **`κ_real = kappa`**: the real cube of a lift of an element of order dividing `3` -/
theorem real_cube (hS : Nat.card S = 3317760) (C : CubeData D) {h : G} (hh : h ∈ D.Act)
    (hT : (D.psi h) ^ 3 = 1) : h ^ 3 = D.t ^ (kappa (D.psi h)).val := by
  obtain ⟨hNu, hA3⟩ := cube_cond (u := (D.psi h).u) (A := (D.psi h).A) hT
  have hh3 : h ^ 3 ∈ Subgroup.zpowers D.t := by
    rw [← hD.ker _ (D.Act.pow_mem hh 3), D.psi_pow hh, hT]
  by_cases hA : (D.psi h).A = 1
  · have hpsi0 : D.psi (D.φ ⟨(D.psi h).u, 0⟩) = D.psi h := by
      rw [D.psi_phi]
      cases hP : D.psi h with
      | mk u' A' => simp only [hP] at hA ⊢; rw [hA]
    have e := hD.pow3_eq_of_psi_eq hh (hD.phi_mem_Act _) hpsi0.symm
    have hk : kappa (D.psi h) = 0 := by
      have : D.psi h = ⟨(D.psi h).u, 1⟩ := by
        cases hP : D.psi h with
        | mk u' A' => simp only [hP] at hA ⊢; rw [hA]
      rw [this]; exact kappa_one _
    rw [e, ← map_pow D.φ, heis_cube_one, map_one, hk]
    simp
  · obtain ⟨i, c0, hc0⟩ := CFSG.LeanEval.Ore.B3B.syl3 hS (D.psi h).A hA hA3
    obtain ⟨c1, hc1, hpc1⟩ := hD.psi_surj (Mod.emb c0)
    set v : V := act c0 (D.psi h).u with hv
    have hT'eq : Mod.emb c0 * D.psi h * (Mod.emb c0)⁻¹ = ⟨v, repsSn i.val⟩ := by
      have := Mod.conj_emb c0 (D.psi h).u (D.psi h).A
      rw [hc0] at this
      exact this
    have hpsi'' : D.psi (c1 * h * c1⁻¹) = ⟨v, repsSn i.val⟩ := by
      rw [D.psi_conj hh hc1, hpc1, hT'eq]
    have hT'3 : (⟨v, repsSn i.val⟩ : Mod) ^ 3 = 1 := by
      rw [← hT'eq, conj_pow, hT]; group
    obtain ⟨hN', -⟩ := cube_cond hT'3
    have hscA : C.scw i ∈ D.Act := ⟨_, C.scw_acts i⟩
    have hh'A : D.φ ⟨v, 0⟩ * C.scw i ∈ D.Act := D.Act.mul_mem (hD.phi_mem_Act _) hscA
    have hpsi' : D.psi (D.φ ⟨v, 0⟩ * C.scw i) = ⟨v, repsSn i.val⟩ := by
      rw [D.psi_mul (hD.phi_mem_Act _) hscA, D.psi_phi, D.psi_eq (C.scw_acts i)]
      apply Mod.ext' <;> simp [Mod.mul_def, act_zero]
    have hcube'' : (c1 * h * c1⁻¹) ^ 3 = (D.φ ⟨v, 0⟩ * C.scw i) ^ 3 :=
      hD.pow3_eq_of_psi_eq (D.Act.mul_mem (D.Act.mul_mem hc1 hh) (D.Act.inv_mem hc1)) hh'A
        (hpsi''.trans hpsi'.symm)
    obtain ⟨k, hk⟩ := hh3
    have hc1t : Commute c1 D.t := hD.t_central hc1
    have hconj : c1 * h ^ 3 * c1⁻¹ = h ^ 3 := by
      have hk' : D.t ^ k = h ^ 3 := hk
      rw [← hk']
      exact mul_inv_eq_iff_eq_mul.2 (Commute.zpow_right hc1t k).eq
    have e1 : (c1 * h * c1⁻¹) ^ 3 = c1 * h ^ 3 * c1⁻¹ := conj_pow
    rw [← hconj, ← e1, hcube'', C.cube_lift i v hN']
    have hkk : kappa ⟨v, repsSn i.val⟩ = kappa (D.psi h) := by
      rw [← hT'eq]; exact kappa_conj _ _ hT
    rw [hkk]

end Setup

end CFSG.LeanEval.Ore.B3B
